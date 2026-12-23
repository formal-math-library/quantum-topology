import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints

/-!
# Sheaves on the spread prestack as objects over the labels of a module

Let a family be pulled back from the family of colours.  Over an object whose colours are one Hecke
colour with the labels of a module, its objects are the sheaves on the spread prestack.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_spreadSheaves_of_isPullback`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory

/-- **Sheaves on the spread prestack** as a family over the labels of a module. -/
theorem exists_spreadSheaves_of_isPullback {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} {D : Type (u + 1)} [Category.{0} D]
    {F : D ⥤ FactorisationOperad.{u + 1}} {C : SSet.{u + 1}} {a : C ⟶ representationFamily X B}
    {p : C ⟶ nerve D} (sq : IsPullback a p (representationFamily.proj X B) (nerveMap F)) {x : D}
    {m : ℕ} (hx : F.obj x = wholeObj.{u} m) :
    ∃ P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶ fibre p (nerveEquiv.symm x),
      IsEquivalence P ∧ P ≫ (fibre _ _).ι ≫ a = fromSpreadSheaves X B m ≫ (fibre _ _).ι := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm x)
    (v := nerveEquiv.symm (wholeObj.{u} m)) (ComposableArrows.ext₀ hx)
  have := (isCoCartesianFibration_representationFamily X B).1
  have h := isEquivalence_fromSpreadSheaves X B m
  have := h.2.1
  refine ⟨fromSpreadSheaves X B m ≫ e.inv, h.comp (isEquivalence_of_isIso e.inv), ?_⟩
  rw [Category.assoc, ← he, e.inv_hom_id_assoc]

end SatakeTheory
