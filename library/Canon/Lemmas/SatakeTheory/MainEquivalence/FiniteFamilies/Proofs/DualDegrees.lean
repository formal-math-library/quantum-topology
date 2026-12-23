import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalStrata

/-!
# Sheaves with a dual in bounded degrees

A sheaf on a prestack may have a dual, whose cohomology may be in degrees at most `n`.

## Main definition

* `SatakeTheory.MainEquivalence.HasDualLE`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] LanglandsSpectral.RankOne.preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} {n : ℤ}
  {M N : StableHomotopy (isStableCategory_qcoh Y)}

variable (n M) in
/-- The sheaf `M` has a dual, in degrees at most `n`. -/
def HasDualLE : Prop :=
  ∃ M' : StableHomotopy (isStableCategory_qcoh Y),
    connectiveHo Y (M'⟦n⟧ : StableHomotopy (isStableCategory_qcoh Y)) ∧
      Nonempty (ExactPairing ((toColours hm Y).obj M) ((toColours hm Y).obj M'))

variable {hm}

/-- Isomorphic sheaves have the same duals. -/
theorem HasDualLE.of_iso (h : HasDualLE hm n M) (i : M ≅ N) : HasDualLE hm n N := by
  obtain ⟨M', h, ⟨_⟩⟩ := h
  exact ⟨M', h, ⟨exactPairingCongrLeft ((toColours hm Y).mapIso i.symm)⟩⟩

/-- The zero sheaf is its own dual. -/
theorem hasDualLE_of_isZero (h : IsZero M) : HasDualLE hm n M := by
  have h' : IsZero ((toColours hm Y).obj M) := (toColours hm Y).map_isZero h
  have hl := h'.of_iso (λ_ _)
  have hr := h'.of_iso (ρ_ _)
  have hn : IsZero (M⟦n⟧ : StableHomotopy (isStableCategory_qcoh Y)) :=
    (shiftFunctor _ n).map_isZero h
  exact ⟨M, connectiveHo_of_isZero hn, ⟨⟨0, 0, hl.eq_of_tgt _ _, hr.eq_of_tgt _ _⟩⟩⟩

end SatakeTheory.MainEquivalence
