import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleStrata
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Products and direct images of sheaves in the triangulated category

Sheaves on a prestack form a monoidal homotopy category and a triangulated category, which are
equivalent.  Products with a sheaf are exact and keep coproducts, and direct images go over to
direct images.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensorRight_functor`: products with a sheaf are exact.
* `SatakeTheory.MainEquivalence.exists_inverseImage_adjunction`: direct images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral MonoidalCategory
  SatakeTheory.CoarseFunctor Limits InfinityCat

open SatakeTheory.Tori (nonempty_toSheafColours_comp_tensorRight_iso)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- The monoidal and the triangulated category of sheaves are equivalent. -/
private theorem exists_equivalence (Y : Prestack k) :
    ∃ e : StableHomotopy (isStableCategory_qcoh Y) ≌ sheafColours Y,
      e.functor = toSheafColours Y ∧ e.inverse = ofSheafColours Y :=
  have := quasicategory_qcoh Y
  have := InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  have : (toSheafColours Y).IsEquivalence := this
  ⟨(toSheafColours Y).asEquivalence, rfl, rfl⟩

/-- **Products with a sheaf** are exact and keep coproducts. -/
theorem exists_tensorRight_functor (P : sheafColours Y) :
    ∃ (t : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y))
      (_ : t.CommShift ℤ), t.IsTriangulated ∧ PreservesColimitsOfShape (Discrete ℕ) t ∧
        PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) t ∧
          Nonempty (ofSheafColours Y ⋙ t ≅ tensorRight P ⋙ ofSheafColours Y) := by
  obtain ⟨t, ht, ⟨c, hc⟩, hJ⟩ := exists_isTriangulated_tensorClass (toSkeleton P)
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso P
  obtain ⟨e, he, he'⟩ := exists_equivalence Y
  have := hJ (ULift ℕ)
  have i' : e.functor ⋙ tensorRight P ≅ t ⋙ e.functor := he ▸ ht ▸ i
  exact ⟨t, c, hc, preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) t,
    this, ⟨he' ▸ Functor.isoWhiskerLeft (e.inverse ⋙ t) e.unitIso ≪≫
      Functor.isoWhiskerLeft e.inverse (Functor.isoWhiskerRight i'.symm e.inverse) ≪≫
        Functor.isoWhiskerRight e.counitIso (tensorRight P ⋙ e.inverse)⟩⟩

/-- **Direct images** in the triangulated category. -/
theorem exists_inverseImage_adjunction {p : Y ⟶ Z} {R : _} (a : colourPullback p ⊣ R) :
    ∃ R', Nonempty (inverseImage p ⊣ R') ∧
      Nonempty (ofSheafColours Y ⋙ R' ≅ R ⋙ ofSheafColours Z) := by
  obtain ⟨e, he, he'⟩ := exists_equivalence Y
  obtain ⟨f, hf, hf'⟩ := exists_equivalence Z
  have := quasicategory_dgAlgebra k
  have i : inverseImage p ⋙ e.functor ≅ f.functor ⋙ colourPullback p :=
    he ▸ hf ▸ Tori.hoToColoursSquare (isCoCartesianFamily_moduleFamilyProj k) p
  exact ⟨e.functor ⋙ R ⋙ f.inverse, ⟨((f.toAdjunction.comp a).comp
    e.symm.toAdjunction).ofNatIsoLeft (Functor.isoWhiskerRight i.symm e.inverse ≪≫
      Functor.isoWhiskerLeft (inverseImage p) e.unitIso.symm)⟩,
    ⟨he' ▸ hf' ▸ Functor.isoWhiskerRight e.counitIso (R ⋙ f.inverse)⟩⟩

end SatakeTheory.MainEquivalence

end
