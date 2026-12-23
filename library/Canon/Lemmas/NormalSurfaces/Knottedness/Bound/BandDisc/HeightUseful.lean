/-
Heights exist beside a band disc of a surface with useful cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.HeightExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.ParallelDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Heights beside a band disc of a useful cut

When the complex cut along the surface is useful, the parallel of a band disc bounds in the lakes,
since it is a disc with at most three crossings, or has no points when no side is kept. So there
are heights beside the disc.

## Main results

* `PatternedComplex.Pattern.IsCutBandDisc.exists_height_of_isUseful`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I : Point P.count → Prop}

/-- **Useful cuts give heights.** -/
theorem IsCutBandDisc.exists_height_of_isUseful (h : P.IsCutBandDisc s A I) (hG : C.IsGoodStage)
    (hs : P.IsCoorientation s) (hu : (C.cut P).IsUseful) :
    ∃ up low, P.IsHeight s A I up low := by
  have hr : (C.cut P).HasRegularVertices :=
    (hG.steady.cut P).hasRegularVertices (hG.capped.cut P)
  by_cases hI : ∃ p, A p ∧ I p
  · obtain ⟨col, hcol⟩ := hu _ (h.isDisc_parallel hs hI) (h.crossings_parallel_le hs)
    exact h.exists_height hG hs hr (h.isConnected_parallel hs hI) ⟨col, hcol.isColouring⟩
  · have hempty : ∀ z : Point (runPattern (h.isRunMarking hs)).count, False := fun z => by
      obtain ⟨p, hp, -⟩ := h.exists_parallelPoint hs z
      exact hI ⟨p, hp⟩
    refine h.exists_height hG hs hr (fun z => (hempty z).elim) ⟨fun _ => false, ?_⟩
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun z => (hempty z).elim, fun z => (hempty z).elim⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
