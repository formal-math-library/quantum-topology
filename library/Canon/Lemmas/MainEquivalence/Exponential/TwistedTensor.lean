import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.VectorFields
import Canon.Lemmas.MainEquivalence.AffineImages.PrincipalOpen
import Canon.Lemmas.MainEquivalence.Exponential.TwistedFunctions
import Canon.Lemmas.MainEquivalence.Coefficients.TwistedInverseImage
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.KFlatTensor

/-!
# Tensor products with the functions with a twisted connection

The tensor product over the functions of a D-module with the functions with the connection `d + dψ`
is the D-module, twisted by the exponential of `ψ`, as seen on the sections over an affine open.

## Main results

* `SatakeTheory.DModuleProduct.bijective_mul`: products with a free generator over the functions
* `SatakeTheory.DModuleProduct.nonempty_sections_twist_iso`: products with twisted functions
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry DerivedGeometry.SmoothCrystals
  TensorProduct
open SatakeTheory.CoarseFunctor.Spencer (derivationOperator mem_of_derivationOperator_mem)

namespace DerivedGeometry.SmoothCrystals

/-- A map that carries the twisted action of functions and derivations to their action carries the
twisted action of all operators to their action. -/
theorem map_expTwist_smul {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] {N N' : Type*} [AddCommGroup N] [AddCommGroup N']
    [Module (differentialOperators k R) N] [Module (differentialOperators k R) N'] {ψ : R}
    {f : N →+ N'} (hr : ∀ (r : R) (n : N), f ((mulOperator r : differentialOperators k R) • n) =
      (mulOperator r : differentialOperators k R) • f n)
    (hδ : ∀ (δ : Derivation k R R) (n : N), derivationOperator δ • f n =
      f (derivationOperator δ • n + (mulOperator (δ ψ) : differentialOperators k R) • n))
    (P : differentialOperators k R) (n : N) : f (expTwist ψ P • n) = P • f n := by
  have := DivisionRing.toRatAlgebra (R := k)
  let L : Subring (differentialOperators k R) :=
    { carrier := {P | ∀ n, f (expTwist ψ P • n) = P • f n}
      mul_mem' := fun {P Q} hP hQ n => by
        rw [map_mul, mul_smul, hP, hQ, mul_smul]
      one_mem' := fun n => by rw [map_one, one_smul, one_smul]
      add_mem' := fun {P Q} hP hQ n => by
        rw [map_add, add_smul, map_add, hP, hQ, add_smul]
      zero_mem' := fun n => by rw [map_zero, zero_smul, zero_smul, map_zero]
      neg_mem' := fun {P} hP n => by
        rw [map_neg, neg_smul, map_neg, hP, neg_smul] }
  refine mem_of_derivationOperator_mem L (fun r n => ?_) (fun δ n => ?_) P n
  · rw [expTwist_mulOperator, hr]
  · rw [expTwist_derivation ψ (P := derivationOperator δ) (D := δ) fun _ => rfl, add_smul, hδ,
      map_add]

end DerivedGeometry.SmoothCrystals

namespace SatakeTheory.DModuleProduct

open AlgebraicGeometry.Scheme.Modules (bijective_tensorProductSection tensorProductSection)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}
  {T : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (t : DModuleProduct T) {W : Z.left.Opens} (hW : IsAffineOpen W) {M : DModule Z} (N : DModule Z)

include hW in
/-- Products with a section that generates a D-module freely over the functions. -/
theorem bijective_mul {m : DSections M.obj W}
    (hm : Function.Bijective fun a : Γ(Z.left, W) => functionSMul M.obj a m) :
    Function.Bijective (t.mul M.obj N.obj W m) := by
  let G := forgetAction Z
  have : (G.obj M.obj).IsQuasicoherent := M.property
  have : (G.obj N.obj).IsQuasicoherent := N.property
  have := t.isIso M.obj N.obj M.property N.property
  let m' : Γ(G.obj M.obj, W) := m
  let e : Γ(Z.left, W) ≃ₗ[Γ(Z.left, W)] Γ(G.obj M.obj, W) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(Z.left, W) Γ(G.obj M.obj, W) m') hm
  let u := (TensorProduct.lid Γ(Z.left, W) Γ(G.obj N.obj, W)).symm ≪≫ₗ
    e.rTensor Γ(G.obj N.obj, W)
  have hu (n : Γ(G.obj N.obj, W)) : u n = m' ⊗ₜ[Γ(Z.left, W)] n :=
    congrArg (· ⊗ₜ[Γ(Z.left, W)] n) (one_smul Γ(Z.left, W) m')
  have h := (ConcreteCategory.bijective_of_isIso ((t.hom M.obj N.obj).app W)).comp
    ((bijective_tensorProductSection (G.obj M.obj) (G.obj N.obj) hW).comp u.bijective)
  refine (congrArg Function.Bijective (funext fun n => ?_)).mp h
  exact congrArg (fun z => (t.hom M.obj N.obj).app W
    (tensorProductSection (G.obj M.obj) (G.obj N.obj) W z)) (hu n)

/-- Sections over an affine open, over the differential operators of the functions on it. -/
abbrev allSections : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    ModuleCat.{u} (differentialOperators k Γ(Z.left, W)) :=
  SheafOfModules.evaluation (R := differentialOperatorSheaf Z) (op W) ⋙
    (operatorsModulesEquiv hW).functor

/-- Derivations of the functions on an affine open are vector fields. -/
theorem isVectorField_symm_derivationOperator (δ : Derivation k Γ(Z.left, W) Γ(Z.left, W)) :
    IsVectorField ((openOperatorsEquiv hW).symm (derivationOperator δ)) := by
  have h : (openOperatorsEquiv hW).symm (derivationOperator δ) =
      sheafOperator hW ⟨δ.toLinearMap, derivation_mem_operators δ⟩ :=
    (openOperatorsEquiv hW).symm_apply_eq.2 (Subtype.ext
      (sheafOperator_eval hW ⟨δ.toLinearMap, derivation_mem_operators δ⟩).symm)
  exact h ▸ isVectorField_sheafOperator hW δ

/-- Functions act as such. -/
theorem mulOperator_smul_sections (N : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (r : Γ(Z.left, W)) (n : (allSections hW).obj N) :
    (mulOperator r : differentialOperators k Γ(Z.left, W)) • n =
      functionSMul N r (show DSections N W from n) :=
  congrArg (operatorSMul N · n) (openOperatorsEquiv_symm_mulOperator hW r)

/-- Products with a section of a D-module. -/
def mulHom (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (m : DSections M W) :
    (allSections hW).obj N →+ (allSections hW).obj ((T.obj M).obj N) :=
  t.mul M N W m

/-- Products with a section are linear over the functions. -/
theorem mulHom_mulOperator_smul {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (m : DSections M W) (r : Γ(Z.left, W)) (n : (allSections hW).obj N) :
    t.mulHom hW M N m ((mulOperator r : differentialOperators k Γ(Z.left, W)) • n) =
      (mulOperator r : differentialOperators k Γ(Z.left, W)) • t.mulHom hW M N m n :=
  (congrArg (t.mulHom hW M N m) (mulOperator_smul_sections hW N r n)).trans
    ((sectionProduct_smul_right (t.hom M N) r m n).trans (mulOperator_smul_sections hW _ r _).symm)

/-- The product rule for a section on which a derivation acts as a function. -/
theorem derivationOperator_smul_mulHom {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {m : (allSections hW).obj M} {δ : Derivation k Γ(Z.left, W) Γ(Z.left, W)} {a : Γ(Z.left, W)}
    (hm : derivationOperator δ • m = (mulOperator a : differentialOperators k Γ(Z.left, W)) • m)
    (n : (allSections hW).obj N) :
    derivationOperator δ • t.mulHom hW M N m n = t.mulHom hW M N m
      (derivationOperator δ • n + (mulOperator a : differentialOperators k Γ(Z.left, W)) • n) := by
  have h : t.mul M N W (show DSections M W from derivationOperator δ • m) n =
      t.mulHom hW M N m ((mulOperator a : differentialOperators k Γ(Z.left, W)) • n) :=
    (congrArg (fun x : DSections M W => t.mul M N W x n)
      (hm.trans (mulOperator_smul_sections hW M a m))).trans
        ((sectionProduct_smul_left (t.hom M N) a m n).trans
          ((mulOperator_smul_sections hW _ a _).symm.trans
            (t.mulHom_mulOperator_smul hW m a n).symm))
  refine Eq.trans ?_ (map_add (t.mulHom hW M N m) _ _).symm
  refine Eq.trans ?_ (congrArg (t.mulHom hW M N m (derivationOperator δ • n) + ·) h)
  exact (t.leibniz M N W _ (isVectorField_symm_derivationOperator hW δ) m n).trans (add_comm _ _)

/-- Products with a section are natural. -/
theorem mulHom_map {M N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (m : DSections M W)
    (f : N ⟶ N') (n : (allSections hW).obj N) :
    (allSections hW).map ((T.obj M).map f) (t.mulHom hW M N m n) =
      t.mulHom hW M N' m ((allSections hW).map f n) :=
  congr(sectionProduct $(t.naturality_right M f) W m n).symm.trans
    (sectionProduct_tensorMap (t.hom M N') (𝟙 ((forgetAction Z).obj M)) ((forgetAction Z).map f)
      (show Γ((forgetAction Z).obj M, W) from m) n)

include t in
/-- **Tensor products with the functions with the connection `d + dψ`** are twists by the
exponential of `ψ`, on sections over an affine open. -/
theorem nonempty_sections_twist_iso [CharZero k] [Smooth Z.hom] {ψ : Γ(Z.left, W)}
    (i : (openSections hW).obj M ≅ twistedFunctions (k := k) ψ) :
    Nonempty ((isQuasicoherentDModule Z).ι ⋙ T.obj M.obj ⋙ allSections hW ≅
      openSections hW ⋙ twist ψ) := by
  have := smooth_functions (k := k) hW
  let m : (openSections hW).obj M := i.inv (1 : Γ(Z.left, W))
  have hP (P : differentialOperators k Γ(Z.left, W)) :
      P • m = i.inv ((expTwist ψ P : Module.End k Γ(Z.left, W)) 1) :=
    (i.inv.hom.map_smul P _).symm
  have hm (r : Γ(Z.left, W)) : (mulOperator r : differentialOperators k Γ(Z.left, W)) • m =
      i.inv r := by
    refine (hP _).trans (congrArg i.inv ?_)
    rw [expTwist_mulOperator]
    exact mul_one r
  have hδ (δ : Derivation k Γ(Z.left, W) Γ(Z.left, W)) : derivationOperator δ • m =
      (mulOperator (δ ψ) : differentialOperators k Γ(Z.left, W)) • m := by
    refine (hP _).trans ((congrArg i.inv ?_).trans (hm _).symm)
    rw [expTwist_derivation ψ (D := δ) fun _ => rfl]
    exact (congrArg₂ (· + ·) δ.map_one_eq_zero (mul_one _)).trans (zero_add _)
  have hb (N : DModule Z) : Function.Bijective (t.mulHom hW M.obj N.obj m) := by
    refine t.bijective_mul hW N ?_
    refine (congrArg Function.Bijective (funext fun r => ?_)).mpr i.symm.toLinearEquiv.bijective
    exact (mulOperator_smul_sections hW M.obj r m).symm.trans (hm r)
  let e (N : DModule Z) : (allSections hW).obj ((T.obj M.obj).obj N.obj) ≃+
      (openSections hW).obj N := (AddEquiv.ofBijective _ (hb N)).symm
  have he (N : DModule Z) (P : differentialOperators k Γ(Z.left, W))
      (x : (allSections hW).obj ((T.obj M.obj).obj N.obj)) :
      e N (P • x) = expTwist ψ P • e N x := by
    refine (AddEquiv.symm_apply_eq _).2 (Eq.symm ?_)
    refine (map_expTwist_smul (f := t.mulHom hW M.obj N.obj m) (t.mulHom_mulOperator_smul hW m)
      (fun δ => t.derivationOperator_smul_mulHom hW (hδ δ)) P (e N x)).trans ?_
    exact congrArg (P • ·) ((e N).symm_apply_apply x)
  exact ⟨NatIso.ofComponents (fun N => ModuleCat.isoRestrictScalars _ (e N) (he N)) fun {N N'} f =>
    ModuleCat.isoRestrictScalars_naturality _ (he N) (he N') fun x =>
      (AddEquiv.symm_apply_eq _).2 ((congrArg _ ((e N).symm_apply_apply x).symm).trans
        (t.mulHom_map hW m f.hom (e N x)))⟩

end SatakeTheory.DModuleProduct

end
