import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.MainEquivalence.Kernels.Linearity
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters

/-!
# Functors of sheaves with kernels are linear

A functor with a kernel on a correspondence over a common base commutes with tensor products with
sheaves from the base, by the projection formula.  Pullbacks of crystals along isomorphic maps of
prestacks in groupoids are isomorphic.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_tensorLeft_iso`: linearity.
* `SatakeTheory.MainEquivalence.nonempty_colourPullback_iso`: pullbacks along isomorphic maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable sheafPullback)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Functors with kernels are linear** over a common base. -/
theorem HasKernel.nonempty_tensorLeft_iso {X Y Z H : Prestack k} {a : H ⟶ X} {b : H ⟶ Y}
    {K : sheafColours H} {Φ : sheafColours X ⥤ sheafColours Y} (h : HasKernel a b K Φ)
    (hb : IsUniversallyLeftAdjointable b) {c : X ⟶ Z} {c' : Y ⟶ Z} (w : a ≫ c = b ≫ c')
    (N : sheafColours Z) :
    Nonempty (tensorLeft ((colourPullback c).obj N) ⋙ Φ ≅
      Φ ⋙ tensorLeft ((colourPullback c').obj N)) := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨e, -, -⟩ := exists_colourPullback_square w
  exact KernelFunctor.nonempty_tensorLeft_iso (e.app N) hη fun A =>
    isUniversalArrowTo_whiskerLeft hb (hη A) _

variable {X Y Z : ClassicalPrestack k}

/-- **Pullbacks of crystals** along isomorphic maps are isomorphic. -/
theorem nonempty_colourPullback_iso {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (α : F ⟶ G) :
    Nonempty (colourPullback (deRhamMap F) ≅ colourPullback (deRhamMap G)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := Prestack.quasicategory_qcoh X.deRham
  have := Prestack.quasicategory_qcoh Y.deRham
  obtain ⟨i⟩ : Nonempty (sheafPullback (deRhamMap F) ≅ sheafPullback (deRhamMap G)) :=
    (LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  have : (toSheafColours Y.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  let E := (toSheafColours Y.deRham).asEquivalence
  let j : toSheafColours Y.deRham ⋙ colourPullback (deRhamMap F) ≅
      toSheafColours Y.deRham ⋙ colourPullback (deRhamMap G) :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _) ≪≫
      Functor.isoWhiskerRight i _ ≪≫
        (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm
  exact ⟨Functor.isoWhiskerRight E.counitIso.symm (colourPullback (deRhamMap F)) ≪≫
    Functor.isoWhiskerLeft E.inverse j ≪≫
      Functor.isoWhiskerRight E.counitIso (colourPullback (deRhamMap G))⟩

/-- Pullback of crystals along a composite. -/
theorem colourPullback_deRhamMap_comp_obj (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (A : sheafColours Z.deRham) :
    (colourPullback (deRhamMap (F.comp G))).obj A =
      (colourPullback (deRhamMap F)).obj ((colourPullback (deRhamMap G)).obj A) :=
  (colourPullback_id_obj _).symm.trans (colourPullback_obj_eq
    ((Category.id_comp _).trans (LanglandsTheory.deRhamMap_comp_eq F G).symm) A)

end SatakeTheory.MainEquivalence

end
