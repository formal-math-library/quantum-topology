import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCrystals
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PointValue

/-!
# The exponential crystal along a function is a holonomic D-module

On a smooth separated scheme of finite type, the pull-back of the exponential crystal along a
function is the crystal of a D-module in degree zero. Over small affine opens its sections are the
functions with a twisted connection, so it is holonomic.

## Main results

* `ClassicalLanglands.isHolonomicDModule_of_finite`: D-modules with finite sections over charts.
* `LanglandsStatement.IsExponentialCrystal.exists_isHolonomicDModule_iso`: the D-module.
-/

universe w u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry Simplicial

noncomputable section

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A D-module whose sections over small affine opens are finite over the functions is
holonomic. -/
theorem isHolonomicDModule_of_finite (hM : isQuasicoherentDModule X M)
    (h : ∀ x : X.left, ∃ (U : X.left.affineOpens) (m : ℕ)
      (_ : CoordinateSystem k Γ(X.left, U.1) (Fin m)), x ∈ U.1 ∧
        Module.Finite Γ(X.left, U.1) Γ((forgetAction X).obj M, U.1)) :
    IsHolonomicDModule M := by
  refine isHolonomicDModule_of_forall_exists ⟨hM, fun x => ?_⟩ fun x => ?_
  all_goals
    obtain ⟨U, m, c, hx, hfin⟩ := h x
    let : Module Γ(X.left, U.1) (dSections M U.1) :=
      inferInstanceAs (Module Γ(X.left, U.1) Γ((forgetAction X).obj M, U.1))
    have : Module.Finite Γ(X.left, U.1) (dSections M U.1) := hfin
  · let : SMul Γ(X.left, U.1) (differentialOperatorsOn X U.1) := ⟨fun a P => mulOn X U.1 a * P⟩
    have : IsScalarTower Γ(X.left, U.1) (differentialOperatorsOn X U.1) (dSections M U.1) :=
      ⟨fun a P y => mul_smul (mulOn X U.1 a) P y⟩
    exact ⟨U.1, hx, U.2, .of_restrictScalars_finite Γ(X.left, U.1) _ _⟩
  · have : Algebra.Smooth k Γ(X.left, U.1) := smooth_sections (k := k) U.2
    refine ⟨U, m, c, hx, (differentialFrameOn X U.2 c).hasCharDimLE_of_finite (fun a y => ?_)
      (ringKrullDim_le_of_forall_minimalPrimes fun q hq =>
        (c.ringKrullDim_quotient_minimalPrime hq).le)⟩
    exact congrArg (fun P : differentialOperatorsOn X U.1 => P • y)
      (coe_differentialFrameOn_coeff X U.2 c a).symm

end ClassicalLanglands

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

/-- Sections that are the functions with a twisted connection are finite over the functions. -/
theorem finite_of_twistedFunctions_iso {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens} (hW : IsAffineOpen W) {M : DModule X}
    {ψ : Γ(X.left, W)} (i : twistedFunctions (k := k) ψ ≅ (openSections hW).obj M) :
    Module.Finite Γ(X.left, W) Γ((forgetAction X).obj M.obj, W) := by
  let f : twistedFunctions (k := k) ψ ≃ₗ[differentialOperators k Γ(X.left, W)]
    (openSections hW).obj M := i.toLinearEquiv
  let g : M.obj.val.obj (op W) := f (1 : Γ(X.left, W))
  refine ⟨{(show Γ((forgetAction X).obj M.obj, W) from g)}, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨s, rfl⟩ := f.surjective (show (openSections hW).obj M from x)
  have h₁ : (mulOperator s : differentialOperators k Γ(X.left, W)) •
      (show twistedFunctions (k := k) ψ from (1 : Γ(X.left, W))) = s := by
    refine (congrArg (fun P : differentialOperators k Γ(X.left, W) =>
      (P : Module.End k Γ(X.left, W)) 1) (expTwist_mulOperator ψ s)).trans ?_
    exact mul_one (show Γ(X.left, W) from s)
  have h₂ : (mulOperator s : differentialOperators k Γ(X.left, W)) •
      (show (openSections hW).obj M from g) = f s :=
    (f.map_smul (mulOperator s : differentialOperators k Γ(X.left, W)) _).symm.trans (congrArg f h₁)
  have h₃ : mulOn X W s • g = f s := (congrArg (fun P : differentialOperatorsOn X W =>
    (P • g : M.obj.val.obj (op W))) (openOperatorsEquiv_symm_mulOperator hW s)).symm.trans h₂
  rw [Finset.coe_singleton]
  exact Submodule.mem_span_singleton.2 ⟨s, h₃⟩

end DerivedGeometry.SmoothCrystals

namespace LanglandsStatement

open SSet (hoObj hoFunctor)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctorMap)
open DerivedGeometry.Prestack (QCoh schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (openSections isZero_of_openSections)
open ClassicalLanglands (IsHolonomicDModule)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory SatakeTheory.CoarseFunctor
open SmoothCrystalsLight (openPoint)
open DerivedCategory (singleFunctor homologyFunctor)

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The exponential crystal along a function is a holonomic D-module.** -/
theorem IsExponentialCrystal.exists_isHolonomicDModule_iso (he : IsExponentialCrystal e)
    (hE : ExtendsReductionPoints E) (Y : (smoothSeparatedFiniteType k).FullSubcategory)
    (χ : (schemePrestack Y.obj).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) :
    ∃ M : DModule Y.obj, IsHolonomicDModule M.obj ∧
      Nonempty ((E Y).obj ((singleFunctor _ 0).obj M) ≅
        hoObj ((underlyingPullback (deRhamMap χ)).app _ e)) := by
  let : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) := fun R _ _ =>
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := hE.isEquivalence Y
  let x := (underlyingPullback (deRhamMap χ)).app _ e
  let K : DerivedCategory (DModule Y.obj) := (E Y).objPreimage (hoObj x)
  let j : (E Y).obj K ≅ hoObj x := (E Y).objObjPreimageIso (hoObj x)
  have hK {U : Y.obj.left.Opens} (hU : IsAffineOpen U) {m : ℕ}
      (c : CoordinateSystem k Γ(Y.obj.left, U) (Fin m)) :
      ∃ ψ : Γ(Y.obj.left, U), Nonempty ((openSections hU).mapDerivedCategory.obj K ≅
        (singleFunctor _ 0).obj (twistedFunctions (k := k) ψ)) := by
    have := SmoothCrystals.smooth_functions (k := k) hU
    obtain ⟨i⟩ := hE.nonempty_derivedSections_iso hU c
    let f := ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map (openPoint hU))
    obtain ⟨l⟩ := he.nonempty_moduleCrystal_iso c (BasedFunctor.comp f χ)
    have := Joint.isEquivalence_moduleCrystal k Γ(Y.obj.left, U)
    exact ⟨_, ⟨(Joint.moduleCrystal k Γ(Y.obj.left, U)).preimageIso (i.app K ≪≫
      (hoFunctor.map (underlyingPullback (deRhamMap f))).toFunctor.mapIso j ≪≫
        eqToIso (congrArg hoObj (pullback_twist χ f e)) ≪≫ l.symm)⟩⟩
  have hc (y : Y.obj.left) := ClassicalLanglands.exists_affineOpens_coordinateSystem_le (k := k)
    (X := Y.obj) (TopologicalSpace.Opens.mem_top y)
  choose U _ hyU m c using hc
  have hU (y : Y.obj.left) : IsAffineOpen (U y).1 := (U y).2
  have h₀ (l : ℤ) (hl : l ≠ 0) : Limits.IsZero ((homologyFunctor (DModule Y.obj) l).obj K) := by
    refine isZero_of_openSections hU (fun y => ⟨y, hyU y⟩) fun y => ?_
    obtain ⟨ψ, ⟨i⟩⟩ := hK (hU y) (c y).some
    exact (DerivedCategory.isZero_homology_singleFunctor_obj _ hl).of_iso
      (((openSections (hU y)).mapDerivedHomologyIso l).symm.app K ≪≫ (homologyFunctor _ l).mapIso i)
  have : K.IsGE 0 := (K.isGE_iff 0).2 fun l hl => h₀ l hl.ne
  have : K.IsLE 0 := (K.isLE_iff 0).2 fun l hl => h₀ l hl.ne'
  obtain ⟨M, ⟨θ⟩⟩ := K.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  refine ⟨M, ClassicalLanglands.isHolonomicDModule_of_finite M.property fun y =>
    ⟨U y, m y, (c y).some, hyU y, ?_⟩, ⟨(E Y).mapIso θ.symm ≪≫ j⟩⟩
  obtain ⟨ψ, ⟨i⟩⟩ := hK (hU y) (c y).some
  let i' : twistedFunctions (k := k) ψ ≅ (openSections (hU y)).obj M :=
    (singleFunctor _ 0).preimageIso (i.symm ≪≫ (openSections (hU y)).mapDerivedCategory.mapIso θ ≪≫
      ((openSections (hU y)).mapDerivedCategorySingleFunctor 0).app M)
  exact SmoothCrystals.finite_of_twistedFunctions_iso (hU y) i'

end LanglandsStatement

end
