import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.LineTwists
import Canon.Lemmas.SatakeTheory.ModuleNotions.ExponentialModule

/-!
# Exponential modules on affine schemes

Comparisons of D-modules with crystals take the exponential module of a function on a smooth affine
scheme to the inverse image of the exponential crystal under this function.

## Main result

* `SatakeTheory.nonempty_toStable_functionTwist_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry LanglandsStatement SSet Simplicial
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (affineLine)
open DerivedGeometry.SmoothCrystals (functionsModule fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack)
open SatakeTheory.SmoothCrystalsLight SatakeTheory.Transforms

namespace SatakeTheory

attribute [local instance] smooth_hom isSeparated_hom sectionsAlgebra functionsModule

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

variable (k) in
/-- The exponential module of a function on an affine scheme. -/
abbrev specExponential (F : R) : DModule (smoothSpec k R).obj :=
  ⟨exponentialModule ((smoothSpecFunctions k R).symm F), isQuasicoherentDModule_exponentialModule _⟩

/-- The function one transforms like the exponential. -/
theorem exists_isExponentialGenerator_specExponential (F : R) :
    ∃ g : (specSections k R).obj (specExponential k F), IsExponentialGenerator c F g := by
  let f := smoothSpecFunctions k R
  let C := exponentialConnection (f.symm F)
  have h₁ (r : R) (s : Γ((smoothSpec k R).obj.left, ⊤)) :
      r • (show (specSections k R).obj (specExponential k F) from s) =
        (show (specSections k R).obj (specExponential k F) from f.symm r * s) :=
    (congrArg (fun P => C.act P s) (specOperator_mulOperator r)).trans (C.act_mulOn (f.symm r) s)
  refine ⟨(1 : Γ((smoothSpec k R).obj.left, ⊤)), fun x => ?_, fun j => ?_⟩
  · refine ⟨f x, (h₁ _ _).trans ((mul_one _).trans (f.symm_apply_apply x)), fun r hr => ?_⟩
    exact f.symm_apply_eq.1 ((mul_one _).symm.trans ((h₁ r 1).symm.trans hr))
  · have hv : IsVectorField (specOperator (c.derivOperator j)) :=
      isVectorField_specOperator c (c.deriv j).leibniz
    have h₂ (a : R) : (specOperator (c.derivOperator j)).1 ⟨⊤, le_rfl⟩ (f.symm a) =
        f.symm (c.deriv j a) :=
      (specOperator_apply _ _).trans (congrArg (fun b => f.symm (c.deriv j b))
        (f.apply_symm_apply a))
    refine (operatorSMul_exponentialModule (f.symm F) hv _).trans (Eq.trans ?_ (h₁ _ _).symm)
    have h₃ := h₂ 1
    rw [map_one, (c.deriv j).map_one_eq_zero, map_zero] at h₃
    rw [h₃, zero_add, restrictSections_self, h₂]

include c in
/-- **The crystal of an exponential module** is the inverse image of the exponential crystal. -/
theorem nonempty_toStable_functionTwist_iso
    {e₀ : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he₀ : IsExponentialCrystal e₀)
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (Prestack.QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ExtendsReductionPoints E)
    [(fromKFlat (smoothSpec k R).obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso (smoothSpec k R).obj).inverseImage (fromKFlat (smoothSpec k R).obj))]
    (F : R) (j : ℤ) :
    Nonempty ((Crystals.toStable _).obj
        ((functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) F)⟦j⟧) ≅
      (E (smoothSpec k R)).obj (((singleFunctor _ 0).obj (specExponential k F))⟦j⟧)) := by
  have (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨N, g, hg, ⟨a⟩⟩ := exists_moduleCrystal_iso c he₀ F
  obtain ⟨g', hg'⟩ := exists_isExponentialGenerator_specExponential c F
  obtain ⟨b⟩ := hg.nonempty_iso hg'
  obtain ⟨s⟩ := Crystals.nonempty_affineComplex_shift
    (functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) F) j
  obtain ⟨θ⟩ := hE.nonempty_crystal_iso c
  let S := specSections k R
  let t : (affineComplex R).obj (functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) F) ≅
      (singleFunctor _ 0).obj N :=
    (affineComplex R).mapIso a.symm ≪≫ (specCrystal k R).inv.mapIso
      ((Crystals.ofStable _).asEquivalence.unitIso.app _).symm ≪≫
        ((specCrystal k R).asEquivalence.unitIso.app _).symm
  let i : (affineComplex R).obj ((functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) F)⟦j⟧) ≅
      S.mapDerivedCategory.obj (((singleFunctor _ 0).obj (specExponential k F))⟦j⟧) :=
    s ≪≫ (shiftFunctor _ j).mapIso (t ≪≫ (singleFunctor _ 0).mapIso b ≪≫
      ((S.mapDerivedCategorySingleFunctor 0).app _).symm) ≪≫
        ((S.mapDerivedCategory.commShiftIso j).app _).symm
  exact ⟨((specCrystal k R).asEquivalence.counitIso.app ((Crystals.toStable _).obj
    ((functionTwist ((Crystals.ofStable _).obj (hoObj e₀)) F)⟦j⟧))).symm ≪≫
      (specCrystal k R).mapIso i ≪≫ θ.app _⟩

end SatakeTheory

end
