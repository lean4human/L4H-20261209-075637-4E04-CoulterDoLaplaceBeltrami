import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/- Matching and power-sum definitions adapted from TrureTuring (Apache-2.0). -/
open scoped BigOperators

/-- Fixed-point-free involutions encode pair partitions, with labels shifted down by one. -/
abbrev CoulterDo58.Matching (k : ℕ) :=
  {p : Fin (2 * k) → Fin (2 * k) // Function.Involutive p ∧ ∀ x, p x ≠ x}

open CoulterDo58

def CoulterDo58.identityPartner (k : ℕ) (x : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    have := x.isLt
    split <;> omega⟩

def CoulterDo58.identityMatching (k : ℕ) : Matching k := ⟨identityPartner k, by
  constructor
  · intro x
    apply Fin.ext
    simp only [identityPartner]
    split <;> split <;> omega
  · intro x h
    have hh := congrArg Fin.val h
    simp only [identityPartner] at hh
    split at hh <;> omega⟩

/-- Transpose labels by conjugating the partner function. -/
def CoulterDo58.act {k : ℕ} (a c : Fin (2 * k)) (p : Matching k) : Matching k :=
  ⟨fun x => Equiv.swap a c (p.val (Equiv.swap a c x)), by
    constructor
    · intro x
      simp only [Equiv.swap_apply_self]
      rw [p.property.1, Equiv.swap_apply_self]
    · intro x h
      have hh := congrArg (Equiv.swap a c) h
      simp only [Equiv.swap_apply_self] at hh
      exact p.property.2 _ hh⟩

/-- The walk alternates identity edges and matching edges, starting with an identity edge. -/
def CoulterDo58.walk {k : ℕ} (p : Matching k) (x : Fin (2 * k)) : ℕ → Fin (2 * k)
  | 0 => x
  | n + 1 => if n % 2 = 0 then identityPartner k (walk p x n) else p.val (walk p x n)

/-- The component maximum is positive. Path parity assigns the charge of x. -/
def CoulterDo58.charge {k : ℕ} (p : Matching k) (x : Fin (2 * k)) : Bool :=
  let best := (List.range (2 * k)).foldl (fun best n =>
    let u := (walk p x n).val
    if best.1 < u then (u, n % 2 == 0) else best) (x.val, true)
  best.2

def CoulterDo58.weight {K : Type*} [One K] (b : K) {k : ℕ}
    (p : Matching k) (a c : Fin (2 * k)) : K :=
  if charge p a = charge p c then 1 else b

/-- Definition 5.1 in coefficient form. Charges are evaluated on the output matching. -/
def CoulterDo58.J {K : Type*} [CommRing K] (b : K) (k i : ℕ) :
    (Matching k → K) →ₗ[K] (Matching k → K) where
  toFun w p := if hi : 0 < i ∧ i ≤ k then
    ∑ a : Fin (2 * i - 2),
      let aa : Fin (2 * k) := ⟨a.val, by omega⟩
      let c : Fin (2 * k) := ⟨2 * i - 2, by omega⟩
      weight b p aa c * w (act aa c p)
    else 0
  map_add' u v := by
    funext p
    simp only [Pi.add_apply]
    split
    · simp [mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' r w := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · simp [Finset.mul_sum, mul_left_comm]
    · simp

/-- Connectivity under the matching edges and the identity edges. -/
def CoulterDo58.Connected {k : ℕ} (p : Matching k) (x y : Fin (2 * k)) : Prop :=
  Relation.ReflTransGen (fun u v => p.val u = v ∨ (identityMatching k).val u = v) x y

private theorem connected_symm {k : ℕ} (p : Matching k) {x y : Fin (2 * k)}
    (h : Connected p x y) : Connected p y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v h huv ih =>
    apply ih.head
    rcases huv with hp | he
    · left
      change p.val v = u
      rw [← hp]
      exact p.property.1 u
    · right
      change (identityMatching k).val v = u
      rw [← he]
      exact (identityMatching k).property.1 u

def CoulterDo58.edgeVertex {k : ℕ} (h : Fin k) : Fin (2 * k) :=
  ⟨2 * h.val, by omega⟩

def CoulterDo58.edgeSetoid {k : ℕ} (p : Matching k) : Setoid (Fin k) where
  r h i := Connected p (edgeVertex h) (edgeVertex i)
  iseqv := {
    refl := fun _ => .refl
    symm := fun h => connected_symm p h
    trans := fun hhi hij => hhi.trans hij }

noncomputable def CoulterDo58.edgeComponents {k : ℕ} (p : Matching k) :
    Finpartition (Finset.univ : Finset (Fin k)) := by
  letI : DecidableRel (edgeSetoid p).r := fun _ _ => Classical.propDecidable _
  exact Finpartition.ofSetoid (edgeSetoid p)

/-- Each component contributes its number of identity edges, including doubled edges. -/
noncomputable def CoulterDo58.cosetType {k : ℕ} (p : Matching k) : Nat.Partition k where
  parts := (edgeComponents p).parts.val.map Finset.card
  parts_pos := by
    intro r hr
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hr
    exact Finset.card_pos.mpr ((edgeComponents p).nonempty_of_mem_parts hC)
  parts_sum := by
    have hs := (edgeComponents p).sum_card_parts
    rw [← Finset.sum_eq_multiset_sum]
    simpa only [Finset.card_univ, Fintype.card_fin] using hs

noncomputable def CoulterDo58.indicator {K : Type*} [Zero K] [One K] {k : ℕ}
    (lam : Nat.Partition k) (p : Matching k) : K :=
  @ite K (cosetType p = lam) (Classical.propDecidable _) 1 0

noncomputable def CoulterDo58.S {K : Type*} [CommRing K] (b : K) (k : ℕ) :
    (Matching k → K) →ₗ[K] (Matching k → K) := ∑ i : Fin k, J b k (i.val + 1)

open MvPolynomial

abbrev CoulterDo58.CoefficientField := RatFunc ℂ
abbrev CoulterDo58.Exponent := ℕ →₀ ℕ
abbrev CoulterDo58.PowerSum (K : Type*) [CommSemiring K] := MvPolynomial ℕ K

/-- The variable at index i represents the power sum p_(i+1). -/
def CoulterDo58.variableWeight (i : ℕ) : ℕ := i + 1

noncomputable def CoulterDo58.partitionExponent {k : ℕ} (rho : Nat.Partition k) : Exponent :=
  (rho.parts.map Nat.pred).toFinsupp

noncomputable def CoulterDo58.powerSumMonomial {K : Type*} [CommSemiring K] {k : ℕ}
    (rho : Nat.Partition k) : PowerSum K := monomial (partitionExponent rho) 1

variable {K : Type*} [Field K] [CharZero K]

/-- The ordered join, cut and diagonal sums of Definition 2.14 for positive indices at most N. -/
noncomputable def CoulterDo58.boundedOperator (b : K) (N : ℕ) : PowerSum K →ₗ[K] PowerSum K :=
  (2 : K)⁻¹ •
    ((1 + b) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((i + 1 : ℕ) * (j + 1) : K) •
        ((LinearMap.mulLeft K (X (i + j + 1))).comp
          ((pderiv i).toLinearMap.comp (pderiv j).toLinearMap)) +
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ((i + j + 2 : ℕ) : K) •
        ((LinearMap.mulLeft K (X i * X j)).comp (pderiv (i + j + 1)).toLinearMap) +
    b • ∑ i ∈ Finset.range N,
      ((i + 1 : ℕ) * i : K) •
        ((LinearMap.mulLeft K (X i)).comp (pderiv i).toLinearMap))

/-- Derivatives with indices above the monomial's weighted degree vanish. -/
noncomputable def CoulterDo58.monomialOperator (b : K) (d : Exponent) : K →ₗ[K] PowerSum K :=
  (boundedOperator b (Finsupp.weight variableWeight d)).comp (monomial d)

/-- The resulting linear operator on polynomials in all the power sums. -/
noncomputable def CoulterDo58.differentialOperator (b : K) : PowerSum K →ₗ[K] PowerSum K :=
  (Finsupp.lsum K (monomialOperator b)).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

noncomputable def CoulterDo58.zPartition {k : ℕ} (rho : Nat.Partition k) : ℕ :=
  (partitionExponent rho).prod fun i m => (i + 1) ^ m * Nat.factorial m

/-- The denominator of the characteristic map on the class of shape rho. -/
noncomputable def CoulterDo58.normalization {k : ℕ} (rho : Nat.Partition k) : CoefficientField :=
  (1 + RatFunc.X) ^ rho.parts.card * (zPartition rho : CoefficientField)

/-- Conjecture 5.8, with the domain of the characteristic map made explicit. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (lam : Nat.Partition k),
    ∃ c : Nat.Partition k → CoefficientField,
      S (RatFunc.X : CoefficientField) k (indicator lam) = (fun p => c (cosetType p)) ∧
      (∑ mu : Nat.Partition k, (c mu / normalization mu) • powerSumMonomial mu) =
        differentialOperator (RatFunc.X : CoefficientField)
          ((normalization lam)⁻¹ • powerSumMonomial lam)
