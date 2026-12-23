import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.TrivialCofibration
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.RelativeProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Complexes that vanish on a divisor

Let `A → C` be the quotient of a smooth algebra by a function that is not a zero divisor.  If the
derived inverse image of a complex of modules over the operators of `A` to `C` is zero, then the
function acts bijectively on the cohomology modules of the complex.

## Main results

* `SatakeTheory.Transforms.shortExact_mulFunction`: the inverse image of a flat module.
* `SatakeTheory.Transforms.bijective_smul_of_isZero`: complexes that vanish on the divisor.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals
open DerivedCategory SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.Transforms

attribute [local instance] functionsModule

/-- A free module is flat over a ring over which the coefficients are flat. -/
theorem flat_finsupp {A D : Type u} [CommRing A] [Ring D] (j : A →+* D)
    (h : @Module.Flat A D _ _ (Module.compHom D j)) (G : Type u) :
    @Module.Flat A (G →₀ D) _ _ (Module.compHom (G →₀ D) j) := by
  classical
  let := Module.compHom D j
  exact Module.Flat.of_linearEquiv (finsuppLEquivDirectSum A D G)

section Modules

variable {k A C : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]

/-- Multiplication of modules over the operators by a function. -/
def mulFunction (a : A) : forget₂ (ModuleCat.{u} (differentialOperators k A)) AddCommGrpCat.{u} ⟶
    forget₂ (ModuleCat.{u} (differentialOperators k A)) AddCommGrpCat.{u} where
  app M := AddCommGrpCat.ofHom
    (DistribSMul.toAddMonoidHom M (mulOperator a : differentialOperators k A))
  naturality M N f := by
    ext x
    exact (f.hom.map_smul (mulOperator a : differentialOperators k A) x).symm

variable [Algebra A C] [IsScalarTower k A C] [Algebra.Smooth k A]

variable (k A C) in
/-- The map from modules to their inverse images. -/
def inverseImageUnitMap : forget₂ (ModuleCat.{u} (differentialOperators k A)) AddCommGrpCat.{u} ⟶
    inverseImage k A C ⋙ forget₂ (ModuleCat.{u} (differentialOperators k C)) AddCommGrpCat.{u} where
  app M := AddCommGrpCat.ofHom (inverseImageUnit C M)
  naturality _ _ _ := rfl

theorem inverseImageUnit_mulOperator_smul (a : A) (M : ModuleCat.{u} (differentialOperators k A))
    (x : M) : inverseImageUnit C M ((mulOperator a : differentialOperators k A) • x) =
      (algebraMap A C a ⊗ₜ[A] x : C ⊗[A] M) :=
  (TensorProduct.tmul_smul a (1 : C) x).trans (by
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one])

/-- The inverse image to the zeros of a function `a` is the quotient by multiplication by `a`. -/
theorem shortExact_mulFunction {a : A} (ha : a ∈ nonZeroDivisors A)
    (h : ∀ b, algebraMap A C b = 0 ↔ a ∣ b) (hC : Function.Surjective (algebraMap A C))
    (M : ModuleCat.{u} (differentialOperators k A)) [Module.Flat A M]
    (h0 : (mulFunction a).app M ≫ (inverseImageUnitMap k A C).app M = 0) :
    (ShortComplex.mk _ _ h0).ShortExact := by
  have h1 : Mono ((mulFunction a).app M) := by
    rw [AddCommGrpCat.mono_iff_injective]
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := M) ha
  have h2 : Epi ((inverseImageUnitMap k A C).app M) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact TensorProduct.mk_surjective A M C hC
  refine ⟨(ShortComplex.ab_exact_iff _).2 fun x hx => ?_⟩
  have h3 : Function.Exact (LinearMap.mulLeft A a) (Algebra.linearMap A C) := fun b => by
    rw [Algebra.linearMap_apply, h]
    exact exists_congr fun _ => eq_comm
  have h4 (z : A ⊗[A] M) : TensorProduct.lid A M (LinearMap.rTensor M (LinearMap.mulLeft A a) z) =
      a • TensorProduct.lid A M z := by
    induction z with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
    | tmul b y => simp [mul_smul]
  obtain ⟨z, hz⟩ := (rTensor_exact M h3 hC (1 ⊗ₜ x)).1
    ((LinearMap.rTensor_tmul _ _ _ _).trans (by
      rw [Algebra.linearMap_apply, map_one]
      exact hx))
  exact ⟨TensorProduct.lid A M z, (h4 z).symm.trans (by rw [hz, TensorProduct.lid_tmul, one_smul])⟩

end Modules

variable {k A C : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
  [Algebra.Smooth k A]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Complexes that vanish on the zeros of a function**: the function acts bijectively on the
cohomology modules. -/
theorem bijective_smul_of_isZero (f : A →ₐ[k] C) {a : A} (ha : a ∈ nonZeroDivisors A)
    (h : ∀ b, f b = 0 ↔ a ∣ b) (hf : Function.Surjective f)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : IsZero ((derivedPullback f).obj K)) (i : ℤ) : Function.Bijective
      fun x : (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) i).obj K =>
        (mulOperator a : differentialOperators k A) • x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨e⟩ := isInverseImageAlong_derivedPullback f
  let L := DerivedCategory.Q.objPreimage K
  let P := CochainComplex.SemifreeResolution.complex L
  let Ψ := PointModels.inverseImageComplexes k A C
  have h0 : IsZero (DerivedCategory.Q.obj (Ψ.obj P)) := hK.of_iso
    ((e.app L).symm ≪≫ (derivedPullback f).mapIso (DerivedCategory.Q.objObjPreimageIso K))
  rw [DerivedCategory.isZero_Q_obj_iff_exactAt] at h0
  let U := forget₂ (ModuleCat.{u} (differentialOperators k C)) AddCommGrpCat.{u}
  let α := NatTrans.mapHomologicalComplex (mulFunction (k := k) a) (ComplexShape.up ℤ)
  let β := NatTrans.mapHomologicalComplex (inverseImageUnitMap k A C) (ComplexShape.up ℤ)
  have hαβ : α.app P ≫ β.app P = 0 := HomologicalComplex.hom_ext _ _ fun n => by
    ext x
    exact (inverseImageUnit_mulOperator_smul a (P.X n) x).trans
      ((congrArg (· ⊗ₜ[A] (show P.X n from x)) ((h a).2 dvd_rfl)).trans
        (TensorProduct.zero_tmul _ _))
  let S : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) := ShortComplex.mk _ _ hαβ
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    have : Module.Flat A (P.X n) := flat_finsupp _ (have := projective_free k A; inferInstance) _
    exact shortExact_mulFunction ha h hf (P.X n) _
  have hS' : QuasiIso S.f := (CochainComplex.quasiIso_f_iff_acyclic hS).2 fun n => by
    exact (h0 n).map U
  have h1 : IsIso ((mulFunction a).app (P.sc i).homology) := by
    have h2 : IsIso (HomologicalComplex.homologyMap S.f i) := inferInstance
    let v := (P.sc i).mapHomologyIso (forget₂ (ModuleCat.{u} (differentialOperators k A))
      AddCommGrpCat.{u})
    have h3 : IsIso (v.hom ≫ (mulFunction a).app (P.sc i).homology ≫ v.inv) := Eq.mp (congrArg IsIso
      (ShortComplex.homologyMap_mapNatTrans (P.sc i) (mulFunction (k := k) a))) h2
    have := IsIso.of_isIso_comp_left v.hom ((mulFunction a).app (P.sc i).homology ≫ v.inv)
    exact IsIso.of_isIso_comp_right _ v.inv
  have := CochainComplex.SemifreeResolution.quasiIso_π L
  let v : P.homology i ≅ (homologyFunctor _ i).obj K :=
    asIso (HomologicalComplex.homologyMap (CochainComplex.SemifreeResolution.π L) i) ≪≫
      (homologyFunctorFactors _ i).symm.app L ≪≫
        (homologyFunctor _ i).mapIso (DerivedCategory.Q.objObjPreimageIso K)
  exact (ConcreteCategory.isIso_iff_bijective _).1 ((NatTrans.isIso_app_iff_of_iso _ v).1 h1)

end SatakeTheory.Transforms
