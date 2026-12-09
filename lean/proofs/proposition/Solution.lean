-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyOccurrence

open D5.S0.Certificates.Combinatorics
open D5.S3.Combinatorics.PerfectMatchings

private theorem walk_eq {k : ℕ} (p : CoulterDo58.Matching k) (x : Fin (2 * k)) (n : ℕ) :
    CoulterDo58.walk p x n = DeformedJucysMurphyNoncommutation.walk p x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CoulterDo58.walk, DeformedJucysMurphyNoncommutation.walk, ih,
      CoulterDo58.identityPartner, DeformedJucysMurphyNoncommutation.ep]

private theorem charge_eq {k : ℕ} (p : CoulterDo58.Matching k) (x : Fin (2 * k)) :
    CoulterDo58.charge p x = DeformedJucysMurphyNoncommutation.charge p x := by
  simp only [CoulterDo58.charge, DeformedJucysMurphyNoncommutation.charge, walk_eq]

private theorem weight_eq {K : Type*} [One K] (b : K) {k : ℕ}
    (p : CoulterDo58.Matching k) (a c : Fin (2 * k)) :
    CoulterDo58.weight b p a c = DeformedJucysMurphyNoncommutation.weight b p a c := by
  simp only [CoulterDo58.weight, DeformedJucysMurphyNoncommutation.weight, charge_eq]

private theorem act_eq {k : ℕ} (a c : Fin (2 * k)) (p : CoulterDo58.Matching k) :
    CoulterDo58.act a c p = DeformedJucysMurphyNoncommutation.act a c p := by
  apply Subtype.ext
  rfl

private theorem generator_eq {K : Type*} [CommRing K] (b : K) (k i : ℕ) :
    CoulterDo58.J b k i = DeformedJucysMurphyNoncommutation.J b k i := by
  apply LinearMap.ext
  intro w
  funext p
  by_cases hi : 0 < i ∧ i ≤ k
  · simp only [CoulterDo58.J, DeformedJucysMurphyNoncommutation.J,
      LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hi, weight_eq, act_eq]
  · simp only [CoulterDo58.J, DeformedJucysMurphyNoncommutation.J,
      LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hi]

private theorem cosetType_eq {k : ℕ} (p : CoulterDo58.Matching k) :
    CoulterDo58.cosetType p = DeformedJucysMurphyRow.ct p := by
  apply Nat.Partition.ext
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk lam
  obtain ⟨c, hc, _⟩ := DeformedJucysMurphyOccurrence.conjecture58 k hk lam
  refine ⟨c, ?_, hc.2⟩
  have hIndicator :
      CoulterDo58.indicator (K := CoulterDo58.CoefficientField) lam =
        DeformedJucysMurphyRow.indicator lam := by
    funext p
    by_cases h : DeformedJucysMurphyRow.ct p = lam
    · have h' : CoulterDo58.cosetType p = lam := (cosetType_eq p).trans h
      simp only [CoulterDo58.indicator, DeformedJucysMurphyRow.indicator,
        ite_eq_left h, ite_eq_left h']
    · have h' : CoulterDo58.cosetType p ≠ lam := fun heq => h ((cosetType_eq p).symm.trans heq)
      simp only [CoulterDo58.indicator, DeformedJucysMurphyRow.indicator,
        ite_eq_right h, ite_eq_right h']
  simpa only [CoulterDo58.S, DeformedJucysMurphyRow.S, generator_eq, hIndicator, cosetType_eq]
    using hc.1
