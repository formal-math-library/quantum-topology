import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.LocalisedMaps
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Triangulated subcategories of a localisation

Let a triangulated subcategory contain the objects that a localisation kills. If the images of its
objects contain generators of a triangulated subcategory of the localisation, then it contains every
object with image in this subcategory.

## Main results

* `WebsterWilliamson.prop_of_triangEnvelope_trW`
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

instance {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    ObjectProperty.IsTriangulated (IsZero (C := C)) where
  isStableUnderShiftBy a := ⟨fun _ h ↦ (shiftFunctor C a).map_isZero h⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ (IsZero.iff_id_eq_zero _).2 <| by
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ T hT (𝟙 _) (h₃.eq_of_tgt _ _)
    rw [hf, h₁.eq_of_tgt f 0, zero_comp]

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Let a triangulated subcategory contain the objects that a localisation kills, and let its
objects give the generators of a triangulated subcategory of the localisation. Then it contains
every object with image in this subcategory. -/
theorem prop_of_triangEnvelope_trW {P T : ObjectProperty C} [P.IsTriangulated] [T.IsTriangulated]
    [T.IsStableUnderRetracts] (hP : P ≤ T) {G : ObjectProperty P.trW.Localization}
    (hG : G ≤ T.map P.trW.Q) {X : C} (h : G.triangEnvelope (P.trW.Q.obj X)) : T X := by
  have hi : P.trW.IsInvertedBy T.trW.Q := fun _ _ f hf ↦
    Localization.inverts _ T.trW _ (ObjectProperty.trW_monotone hP _ hf)
  let Φ : P.trW.Localization ⥤ T.trW.Localization := Localization.lift T.trW.Q hi P.trW.Q
  let e : P.trW.Q ⋙ Φ ≅ T.trW.Q := Localization.fac _ _ _
  let _ : Φ.CommShift ℤ := Functor.commShiftOfLocalization P.trW.Q P.trW ℤ T.trW.Q _
  have : Φ.IsTriangulated := by
    have := Localization.essSurj_mapArrow P.trW.Q P.trW
    exact Functor.isTriangulated_of_precomp_iso (Localization.Lifting.iso P.trW.Q P.trW T.trW.Q Φ)
  have : Φ.kernel.IsTriangulated := inferInstanceAs (ObjectProperty.inverseImage _ Φ).IsTriangulated
  have : Φ.kernel.IsStableUnderRetracts := ⟨fun r h ↦ .of_mono (r.map Φ).i h⟩
  refine (isZero_obj_iff T.trW.Q).1 (((ObjectProperty.triangEnvelope_le_iff (Q := Φ.kernel) _).2
    ?_ _ h).of_iso (e.symm.app X))
  intro Y hY
  obtain ⟨Z, hZ, ⟨i⟩⟩ := hG Y hY
  exact ((isZero_obj_iff T.trW.Q).2 hZ).of_iso (Φ.mapIso i.symm ≪≫ e.app Z)

end WebsterWilliamson
