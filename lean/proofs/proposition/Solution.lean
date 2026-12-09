-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.PerfectMatchings.DeformedJucysMurphyOccurrence

open D5.S3.Combinatorics.PerfectMatchings

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk lam
  obtain ⟨c, hc, _⟩ := DeformedJucysMurphyOccurrence.conjecture58 k hk lam
  refine ⟨c, ?_, hc.2⟩
  have hIndicator :
      CoulterDo58.indicator (K := CoulterDo58.CoefficientField) lam =
        DeformedJucysMurphyRow.indicator lam := by
    funext p
    by_cases h : DeformedJucysMurphyRow.ct p = lam
    · have h' : CoulterDo58.cosetType p = lam := h
      simp only [CoulterDo58.indicator, DeformedJucysMurphyRow.indicator, if_pos h, if_pos h']
    · have h' : CoulterDo58.cosetType p ≠ lam := h
      simp only [CoulterDo58.indicator, DeformedJucysMurphyRow.indicator, if_neg h, if_neg h']
  change DeformedJucysMurphyRow.S (RatFunc.X : CoulterDo58.CoefficientField) k
    (CoulterDo58.indicator lam) = (fun p => c (DeformedJucysMurphyRow.ct p))
  rw [hIndicator]
  exact hc.1
