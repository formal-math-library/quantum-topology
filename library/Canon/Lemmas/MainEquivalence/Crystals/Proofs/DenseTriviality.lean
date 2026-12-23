import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LineModules
import Canon.Lemmas.MainEquivalence.Crystals.TrivialModules

/-!
# Invertible crystals that are trivial on a dense open set

An invertible crystal on a smooth domain is trivial if it is trivial on a principal open set that is
not empty.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.eq_one_of_pullbackClass_away`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry
open DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] DerivedGeometry.SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.Smooth k A] {g : A} (hg : g ≠ 0)
  {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} (hc : IsUnit c) {B : Type u}
  [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [IsLocalization.Away g B]
  (h : pullbackClass ((deRhamSpec k).map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)).op) c = 1)

include hg hc h

/-- An invertible crystal that is trivial on a principal open set is the module of functions. -/
private theorem sheafClass_eq_functions : c = sheafClass ((moduleCrystal k A).obj
    ((DerivedCategory.singleFunctor _ 0).obj (functionsAsOperatorModule k A))).as.as := by
  obtain ⟨i, L, hL, rfl⟩ := exists_finite_sheafClass_eq hc
  obtain ⟨f, hf, hcoord⟩ := Presentation.exists_mul_coordinates (k := k) (⊥ : Ideal A) g
  let S := Localization.Away (algebraMap A B f)
  have : IsLocalization.Away (f * g) S := mul_comm g f ▸ .mul' B S g f
  have : Algebra.Etale A S := .of_isLocalizationAway (f * g)
  have : Algebra.Smooth k S := .comp k A S
  obtain ⟨n, ⟨cS⟩⟩ := hcoord S
  let φ : A →ₐ[k] S := IsScalarTower.toAlgHom k A S
  let K := (DerivedCategory.singleFunctor (ModuleCat (differentialOperators k A)) i).obj L
  have h₁ : pullbackClass ((deRhamSpec k).map (CommAlgCat.ofHom φ).op)
      (sheafClass ((moduleCrystal k A).obj K).as.as) = 1 := by
    have e : (deRhamSpec k).map (CommAlgCat.ofHom φ).op =
        (deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B S)).op ≫
          (deRhamSpec k).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)).op := by
      rw [← Functor.map_comp, ← op_comp]
      exact congrArg (fun x => (deRhamSpec k).map (CommAlgCat.ofHom x).op)
        (AlgHom.ext fun x => IsScalarTower.algebraMap_apply A B S x)
    rw [e, ← pullbackClass_pullbackClass, h, map_one]
  obtain ⟨e₁⟩ := nonempty_affineModule_unitObject_iso cS rfl
  obtain ⟨e₂⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
    (h₁.trans (sheafClass_structureSheaf _).symm))
  obtain ⟨e₃⟩ := nonempty_inverseImage_iso_moduleAlong k A S
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k A)) 0
  have e₄ : (inverseImage k A S).obj (H.obj K) ≅ functionsAsOperatorModule k S :=
    (inverseImage k A S).mapIso (H.mapIso ((moduleCrystal k A).asEquivalence.unitIso.app K)) ≪≫
      e₃.app _ ≪≫ (affineModule k S).mapIso (e₂ ≪≫ ((shiftFunctorZero _ ℤ).app _).symm) ≪≫ e₁
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hS : Nontrivial S := (IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors hfg)).nontrivial
  obtain rfl : i = 0 := by
    by_contra hi
    have hz : IsZero (H.obj K) := by
      obtain h | h := lt_or_gt_of_ne hi
      · exact DerivedCategory.isZero_of_isLE K i 0 h
      · exact DerivedCategory.isZero_of_isGE K i 0 h
    exact not_subsingleton S
      (ModuleCat.subsingleton_of_isZero (((inverseImage k A S).map_isZero hz).of_iso e₄.symm))
  obtain ⟨e⟩ := Spencer.nonempty_functions_iso_of_away hfg (L := L)
    ((inverseImage k A S).mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app L).symm ≪≫ e₄)
  exact sheafClass_eq_iff.2
    ⟨(moduleCrystal k A).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e.symm)⟩

/-- **An invertible crystal on a smooth domain that is trivial on a principal open set is
trivial.** -/
theorem eq_one_of_pullbackClass_away : c = 1 :=
  (sheafClass_eq_functions hg hc h).trans
    (sheafClass_eq_functions hg (B := B) isUnit_one (map_one _)).symm

end SatakeTheory.CoarseFunctor.Joint

end
