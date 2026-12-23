/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Tannaka.MonoidalEndomorphism
import Canon.Lemmas.SatakeTheory.CentreAutomorphism.PointAction
import Canon.RingTheory.HopfAlgebra.Points

/-!
# Points of an affine group in an algebra as automorphisms of the fibre functor

For a commutative Hopf algebra `A` over a field `k` and a commutative `k`-algebra `R`, the points
of `Spec A` in `R` act `R`-linearly and compatibly with tensor products on `R ⊗ V` for every
finite-dimensional comodule `V`, and every such family of automorphisms is one point.

## Main results

* `SatakeTheory.pointAutHom`: the action of the points.
* `SatakeTheory.pointAutHom_injective`: it is faithful.
* `SatakeTheory.exists_pointAutHom_eq`: the natural families of automorphisms compatible with
  tensor products are the actions of points.
* `SatakeTheory.baseChange_pointAutHom`: it is natural in the algebra.

See more: Deligne–Milne, *Tannakian categories*, Proposition 2.8.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory WithConv FDComod HopfAlgebra

namespace SatakeTheory

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A family of endomorphisms of the `R ⊗ V` is compatible with tensor products. -/
def IsTensorCompatible (η : ∀ M : FDComod k A, R ⊗[k] M →ₗ[R] R ⊗[k] M) : Prop :=
  ∀ M N : FDComod k A,
    (TensorProduct.AlgebraTensorModule.distribBaseChange k R M N).toLinearMap ∘ₗ
        η (tensorObj M N) =
      TensorProduct.map (η M) (η N) ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange k R M N).toLinearMap

/-- A point acts on a tensor product through the actions on the factors. -/
theorem isTensorCompatible_pointAct (g : A →ₐ[k] R) :
    IsTensorCompatible (pointAct (A := A) g.toLinearMap) := by
  intro M N
  refine ext_one_tmul fun (z : M ⊗[k] N) => ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul v w =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
      pointAct_one_tmul]
    refine (congrArg (TensorProduct.AlgebraTensorModule.distribBaseChange k R M N)
      (pointAct_one_tmul g.toLinearMap (tensorObj M N) (v ⊗ₜ[k] w))).trans ?_
    change TensorProduct.AlgebraTensorModule.distribBaseChange k R M N
        (TensorProduct.comm k (M ⊗[k] N) R (g.toLinearMap.lTensor (M ⊗[k] N)
          (mulTensor k M N A (M.coact v ⊗ₜ[k] N.coact w)))) = _
    generalize M.coact v = s
    generalize N.coact w = t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul m a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul n b =>
        simp only [mulTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
          AlgHom.toLinearMap_apply, map_mul]
        rw [← TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul k R m n (g a) (g b),
          LinearEquiv.apply_symm_apply]

/-- Evaluation of tensor products of functionals is multiplicative. -/
theorem evalVectors_distribBaseChange_symm {M N : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k)
    (x : R ⊗[k] M) (y : R ⊗[k] N) :
    evalVectors (M ⊗[k] N) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange k R M N).symm (x ⊗ₜ[R] y)) =
      evalVectors M ξ x * evalVectors N ζ y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hx']
  | tmul r v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hy']
    | tmul s w => simp [mul_mul_mul_comm]

/-- The action evaluated on coordinates is the value at the matrix coefficient. -/
theorem evalVectors_pointAct (φ : A →ₗ[k] R) (M : FDComod k A) (ξ : M →ₗ[k] k) (v : M) :
    evalVectors M ξ (pointAct φ M (1 ⊗ₜ[k] v)) = φ (coeffMap M ξ v) := by
  rw [pointAct_one_tmul, coeffMap_apply]
  generalize M.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m a =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, evalVectors_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
    rw [Algebra.smul_def, mul_comm]

/-- A map whose action is compatible with tensor products is multiplicative. -/
theorem map_mul_of_isTensorCompatible {φ : A →ₗ[k] R}
    (h : IsTensorCompatible (pointAct (A := A) φ)) (a b : A) : φ (a * b) = φ a * φ b := by
  obtain ⟨x, hx⟩ := exists_regularSubIncl_eq (orbitSpan a)
    (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw) (self_mem_orbitSpan a)
  obtain ⟨y, hy⟩ := exists_regularSubIncl_eq (orbitSpan b)
    (fun φ _ hw => regAct_mem_orbitSpan (k := k) b φ hw) (self_mem_orbitSpan b)
  rw [← hx, ← hy]
  simp only [← coeffMap_counit_comp]
  rw [← coeffMap_tensor, ← evalVectors_pointAct, ← evalVectors_pointAct, ← evalVectors_pointAct,
    ← evalVectors_distribBaseChange_symm]
  refine congrArg _ ?_
  have := LinearMap.congr_fun (h _ _) (1 ⊗ₜ[k] (x ⊗ₜ[k] y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul] at this
  exact (LinearEquiv.symm_apply_eq _).2 this.symm |>.symm

/-- The neutral point acts trivially. -/
theorem pointAct_one (M : FDComod k A) :
    pointAct (1 : WithConv (A →ₐ[k] R)).ofConv.toLinearMap M = LinearMap.id := by
  refine ext_one_tmul fun v => ext_evalScalars fun ψ => ?_
  rw [evalScalars_pointAct, LinearMap.id_apply, evalScalars_tmul,
    show ψ ∘ₗ (1 : WithConv (A →ₐ[k] R)).ofConv.toLinearMap = ψ 1 • Coalgebra.counit from
      LinearMap.ext fun a => by simp [AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one,
        mul_comm]]
  rw [act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_apply]
  exact congrArg _ (LinearMap.congr_fun (act_counit M) v)

/-- The product of points acts as the composite. -/
theorem pointAct_convMul (g g' : WithConv (A →ₐ[k] R)) (M : FDComod k A) :
    pointAct (g * g').ofConv.toLinearMap M =
      pointAct g.ofConv.toLinearMap M ∘ₗ pointAct g'.ofConv.toLinearMap M := by
  refine Eq.trans ?_ (pointAct_mul (toConv g.ofConv.toLinearMap) (toConv g'.ofConv.toLinearMap) M)
  rw [← AlgHom.toLinearMap_convMul, ofConv_toConv]

/-- The action of the points on the `R ⊗ V`. -/
def pointAutHom :
    HopfAlgebra.Points k A R →* ∀ M : FDComod k A, R ⊗[k] M ≃ₗ[R] R ⊗[k] M where
  toFun g M := LinearEquiv.ofLinearMap (pointAct g.1.ofConv.toLinearMap M)
    (pointAct g⁻¹.1.ofConv.toLinearMap M)
    (by rw [← pointAct_convMul, Units.mul_inv, pointAct_one])
    (by rw [← pointAct_convMul, Units.inv_mul, pointAct_one])
  map_one' := funext fun M => LinearEquiv.toLinearMap_injective (pointAct_one M)
  map_mul' g g' := funext fun M => LinearEquiv.toLinearMap_injective
    (pointAct_convMul g.1 g'.1 M)

/-- The linear maps of the action of a point. -/
theorem pointAutHom_toLinearMap (g : HopfAlgebra.Points k A R) (M : FDComod k A) :
    (pointAutHom g M).toLinearMap = pointAct g.1.ofConv.toLinearMap M :=
  rfl

/-- The points act faithfully. -/
theorem pointAutHom_injective :
    Function.Injective (pointAutHom (k := k) (R := R) (A := A)) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective (AlgHom.toLinearMap_injective
    (pointAct_injective fun M => congrArg LinearEquiv.toLinearMap (congrFun h M))))

/-- The action of a point is natural. -/
theorem pointAutHom_natural (g : HopfAlgebra.Points k A R) {M N : FDComod k A} (f : M ⟶ N) :
    (Hom.toLinearMap f).baseChange R ∘ₗ (pointAutHom g M).toLinearMap =
      (pointAutHom g N).toLinearMap ∘ₗ (Hom.toLinearMap f).baseChange R :=
  pointAct_natural _ f

/-- The action of a point is compatible with tensor products. -/
theorem isTensorCompatible_pointAutHom (g : HopfAlgebra.Points k A R) :
    IsTensorCompatible fun M => (pointAutHom g M).toLinearMap :=
  isTensorCompatible_pointAct g.1.ofConv

/-- **The natural automorphisms compatible with tensor products are the points.** -/
theorem exists_pointAutHom_eq (η : ∀ M : FDComod k A, R ⊗[k] M ≃ₗ[R] R ⊗[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      (Hom.toLinearMap f).baseChange R ∘ₗ (η M).toLinearMap =
        (η N).toLinearMap ∘ₗ (Hom.toLinearMap f).baseChange R)
    (hten : IsTensorCompatible fun M => (η M).toLinearMap) :
    ∃ g : HopfAlgebra.Points k A R, pointAutHom g = η := by
  obtain ⟨φ, hφ⟩ := exists_pointAct_eq (fun M => (η M).toLinearMap) hη
  simp only [hφ] at hten
  have hmul := map_mul_of_isTensorCompatible hten
  -- on the unit the action is multiplication by the value at one, and it is surjective
  have h1 : φ 1 = 1 := by
    let ξ : (unitObj k A) →ₗ[k] k := LinearMap.id
    have hunit : ∀ z, evalVectors (unitObj k A) ξ (η (unitObj k A) z) =
        φ 1 * evalVectors (unitObj k A) ξ z := fun z => by
      have : evalVectors (unitObj k A) ξ ∘ₗ (η (unitObj k A)).toLinearMap =
          φ 1 • evalVectors (unitObj k A) ξ := ext_one_tmul fun v => by
        rw [LinearMap.comp_apply, hφ, evalVectors_pointAct, LinearMap.smul_apply,
          evalVectors_tmul, coeffMap_apply]
        simp only [unitObj, ξ, LinearMap.flip_apply, TensorProduct.mk_apply,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, map_smul, one_mul,
          smul_eq_mul]
        rw [Algebra.smul_def, mul_comm]
      exact LinearMap.congr_fun this z
    obtain ⟨z, hz⟩ := (η (unitObj k A)).surjective (1 ⊗ₜ[k] (1 : k))
    have hu := hunit z
    rw [hz, evalVectors_tmul] at hu
    simp only [ξ, LinearMap.id_apply, map_one, mul_one] at hu
    calc φ 1 = φ 1 * 1 := (mul_one _).symm
      _ = φ 1 * (φ 1 * evalVectors (unitObj k A) ξ z) := by rw [← hu]
      _ = φ (1 * 1) * evalVectors (unitObj k A) ξ z := by rw [hmul, mul_assoc]
      _ = 1 := by rw [mul_one, ← hu]
  refine ⟨HopfAlgebra.Points.ofAlgHom k A (AlgHom.ofLinearMap φ h1 hmul),
    funext fun M => LinearEquiv.toLinearMap_injective ?_⟩
  exact (congrArg (fun φ => pointAct φ M) (LinearMap.ext fun a => rfl)).trans (hφ M).symm

/-- The action is natural in the algebra. -/
theorem baseChange_pointAutHom {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (g : HopfAlgebra.Points k A R) (M : FDComod k A) (x : R ⊗[k] M) :
    f.toLinearMap.rTensor M (pointAutHom g M x) =
      pointAutHom (HopfAlgebra.pointsMap k A f g) M (f.toLinearMap.rTensor M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    have h : ∀ (S : Type u) [CommRing S] [Algebra k S] (g : HopfAlgebra.Points k A S) (s : S),
        pointAutHom g M (s ⊗ₜ[k] v) =
          s • TensorProduct.comm k M S (g.1.ofConv.toLinearMap.lTensor M (M.coact v)) := by
      intro S _ _ g s
      rw [show s ⊗ₜ[k] v = s • ((1 : S) ⊗ₜ[k] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
      exact congrArg _ (pointAct_one_tmul _ _ _)
    rw [LinearMap.rTensor_tmul, h, h]
    change _ = _ • TensorProduct.comm k M R'
      ((f.comp g.1.ofConv).toLinearMap.lTensor M (M.coact v))
    generalize M.coact v = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul m a => simp [TensorProduct.smul_tmul']

end SatakeTheory

end
