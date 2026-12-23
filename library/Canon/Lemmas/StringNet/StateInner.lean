import Canon.Lemmas.StringNet.StateSpace
import Canon.Lemmas.StringNet.UnitaryTensor
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The inner product on the state space of a cell decomposition

In a unitary fusion category the vertex colours of a face carry the inner product given by the
dagger, and the state space of a cell decomposition carries the inner product in which the
summands of the labellings are orthogonal and each is the tensor product over the faces.

## Main definitions

* `StringNet.stateBra l χ`: the inner product against the pure tensor `χ` of the summand of `l`.
* `StringNet.stateInner x y`: the inner product, linear in `x` and conjugate linear in `y`.
* `StringNet.IsStateAdjoint L L'`: `L'` is adjoint to `L`.

## Main results

* `StringNet.stateInner_labelIncl_labelTprod`: the inner product against a pure tensor.
* `StringNet.conj_stateInner`: the inner product is Hermitian.
* `StringNet.state_ext_inner`: a vector is determined by its inner products.
-/

universe v u t t'

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped TensorProduct ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  {D V E F : Type t} [Finite D] [Fintype F] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- The inner product against the pure tensor `χ` of the summand of the labelling `l`. -/
noncomputable def stateBra (l : E → SimpleClass C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    labelSumSpace ℂ C M o base →ₗ[ℂ] ℂ :=
  labelLift ((MultilinearMap.mkPiAlgebra ℂ F ℂ).compLinearMap fun f => unitBra (χ f)) ∘ₗ
    labelProj ℂ C M o base l

omit [IsCStarFusion C] in
/-- The inner product of two pure tensors of one summand. -/
theorem stateBra_labelIncl_self (l : E → SimpleClass C)
    (χ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    stateBra l χ (labelIncl ℂ C M o base l (labelTprod ℂ M o base l ψ)) =
      ∏ f, daggerInner (ψ f) (χ f) := by
  rw [stateBra, LinearMap.comp_apply, labelProj_labelIncl_self, labelLift_labelTprod]
  rfl

omit [IsCStarFusion C] in
/-- Different summands are orthogonal. -/
theorem stateBra_labelIncl_of_ne {l l' : E → SimpleClass C} (h : l' ≠ l)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)
    (x : labelSpace ℂ C M o base l') : stateBra l χ (labelIncl ℂ C M o base l' x) = 0 := by
  rw [stateBra, LinearMap.comp_apply, labelProj_labelIncl_of_ne h, map_zero]

/-- The inner product on the state space as a linear functional of its first variable. -/
noncomputable def stateInnerLeft (y : labelSumSpace ℂ C M o base) :
    labelSumSpace ℂ C M o base →ₗ[ℂ] ℂ :=
  open Classical in
  ∑ᶠ l : E → SimpleClass C,
    ∑ b : ∀ f, Fin (Module.finrank ℂ (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)),
      conj (stateBra l (fun f => unitOnb _ (b f)) y) • stateBra l fun f => unitOnb _ (b f)

/-- The inner product on the state space: linear in the first variable, conjugate linear in the
second. -/
noncomputable def stateInner (x y : labelSumSpace ℂ C M o base) : ℂ :=
  stateInnerLeft y x

/-- The inner product against a pure tensor. -/
theorem stateInner_labelIncl_labelTprod (x : labelSumSpace ℂ C M o base) (l : E → SimpleClass C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    stateInner x (labelIncl ℂ C M o base l (labelTprod ℂ M o base l χ)) = stateBra l χ x := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ := Fintype.ofFinite (E → SimpleClass C)
  refine LinearMap.congr_fun (f := stateInnerLeft _) (g := stateBra l χ) ?_ x
  refine stateSpace_hom_ext fun l₁ ψ => ?_
  rw [stateInnerLeft, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_eq_single l]
  · by_cases h : l₁ = l
    · subst h
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, stateBra_labelIncl_self]
      have hx := congrArg (tensorBra χ) (eq_sum_tensorBra_smul (PiTensorProduct.tprod ℂ ψ))
      simp only [map_sum, map_smul, smul_eq_mul, tensorBra_tprod] at hx
      rw [hx]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, map_prod]
      congr 1
      have := IsFusion.simple_unit ℂ C
      exact Finset.prod_congr rfl fun f _ => conj_daggerInner _ _
    · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [stateBra_labelIncl_of_ne h]
      exact Finset.sum_eq_zero fun b _ => by rw [stateBra_labelIncl_of_ne h, mul_zero]
  · intro l₂ _ h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun b _ => by
      rw [stateBra_labelIncl_of_ne (Ne.symm h), map_zero, zero_mul]
  · simp

/-- The inner product is homogeneous in the first variable. -/
theorem stateInner_smul_left (c : ℂ) (x y : labelSumSpace ℂ C M o base) :
    stateInner (c • x) y = c * stateInner x y :=
  map_smul _ _ _

/-- The inner product is conjugate homogeneous in the second variable. -/
theorem stateInner_smul_right (c : ℂ) (x y : labelSumSpace ℂ C M o base) :
    stateInner x (c • y) = conj c * stateInner x y := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ := Fintype.ofFinite (E → SimpleClass C)
  simp only [stateInner, stateInnerLeft, finsum_eq_sum_of_fintype, map_smul, smul_eq_mul,
    map_mul, mul_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.mul_sum]

/-- Two vectors with the same inner products against all pure tensors are equal. -/
theorem state_ext_inner {x y : labelSumSpace ℂ C M o base}
    (h : ∀ l χ, stateBra l χ x = stateBra l χ y) : x = y :=
  stateSpace_ext fun l => tensor_ext_bra (W := fun f => boundaryWord M o base _ f) fun χ => h l χ

/-- The inner product is Hermitian. -/
theorem conj_stateInner (x y : labelSumSpace ℂ C M o base) :
    conj (stateInner x y) = stateInner y x := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ := Fintype.ofFinite (E → SimpleClass C)
  simp only [stateInner, stateInnerLeft, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

variable {D' V' E' F' : Type t'} [Finite D'] [Fintype F'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {base' : F' → D'}

/-- The linear maps `L` and `L'` between two state spaces are adjoint to each other. -/
def IsStateAdjoint (L : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M' o' base')
    (L' : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] labelSumSpace ℂ C M o base) : Prop :=
  ∀ x y, stateInner (L x) y = stateInner x (L' y)

/-- Two linear maps are adjoint when they are on pure tensors. -/
theorem IsStateAdjoint.of_pure
    {L : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M' o' base'}
    {L' : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] labelSumSpace ℂ C M o base}
    (h : ∀ l ψ l' χ, stateBra l' χ (L (labelIncl ℂ C M o base l (labelTprod ℂ M o base l ψ))) =
      conj (stateBra l ψ (L' (labelIncl ℂ C M' o' base' l' (labelTprod ℂ M' o' base' l' χ))))) :
    IsStateAdjoint L L' := by
  have h1 : ∀ l' χ, stateBra l' χ ∘ₗ L =
      stateInnerLeft (L' (labelIncl ℂ C M' o' base' l' (labelTprod ℂ M' o' base' l' χ))) := by
    intro l' χ
    refine stateSpace_hom_ext fun l ψ => ?_
    rw [LinearMap.comp_apply, h, ← stateInner_labelIncl_labelTprod _ l ψ, conj_stateInner]
    rfl
  intro x y
  rw [← conj_stateInner y, ← conj_stateInner (L' y)]
  congr 1
  refine LinearMap.congr_fun (f := stateInnerLeft (L x)) (g := stateInnerLeft x ∘ₗ L') ?_ y
  refine stateSpace_hom_ext fun l' χ => ?_
  refine (starRingEnd ℂ).injective ?_
  rw [LinearMap.comp_apply]
  change conj (stateInner _ (L x)) = conj (stateInner _ x)
  rw [conj_stateInner, conj_stateInner, stateInner_labelIncl_labelTprod]
  exact LinearMap.congr_fun (h1 l' χ) x

/-- A map with a right inverse that preserves inner products has this inverse as its adjoint. -/
theorem IsStateAdjoint.of_isometry
    {L : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M' o' base'}
    {L' : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] labelSumSpace ℂ C M o base}
    (hL : ∀ x z, stateInner (L x) (L z) = stateInner x z) (hinv : ∀ y, L (L' y) = y) :
    IsStateAdjoint L L' := fun x y => by
  rw [← hL x (L' y), hinv]

/-- Adjointness is symmetric. -/
theorem IsStateAdjoint.symm
    {L : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M' o' base'}
    {L' : labelSumSpace ℂ C M' o' base' →ₗ[ℂ] labelSumSpace ℂ C M o base}
    (h : IsStateAdjoint L L') : IsStateAdjoint L' L := fun y x => by
  rw [← conj_stateInner, ← h, conj_stateInner]

/-- A map preserves inner products when it does so on pure tensors. -/
theorem stateInner_map_of_pure
    {L : labelSumSpace ℂ C M o base →ₗ[ℂ] labelSumSpace ℂ C M' o' base'}
    (h : ∀ l ψ l₁ χ, stateInner (L (labelIncl ℂ C M o base l (labelTprod ℂ M o base l ψ)))
        (L (labelIncl ℂ C M o base l₁ (labelTprod ℂ M o base l₁ χ))) =
      stateBra l₁ χ (labelIncl ℂ C M o base l (labelTprod ℂ M o base l ψ)))
    (x z : labelSumSpace ℂ C M o base) : stateInner (L x) (L z) = stateInner x z := by
  have h1 : ∀ l₁ χ, stateInnerLeft (L (labelIncl ℂ C M o base l₁ (labelTprod ℂ M o base l₁ χ)))
      ∘ₗ L = stateBra l₁ χ := fun l₁ χ => stateSpace_hom_ext fun l ψ => h l ψ l₁ χ
  rw [← conj_stateInner (L z), ← conj_stateInner z]
  congr 1
  refine LinearMap.congr_fun (f := stateInnerLeft (L x) ∘ₗ L) (g := stateInnerLeft x) ?_ z
  refine stateSpace_hom_ext fun l₁ χ => ?_
  refine (starRingEnd ℂ).injective ?_
  change conj (stateInner _ (L x)) = conj (stateInner _ x)
  rw [conj_stateInner, conj_stateInner, stateInner_labelIncl_labelTprod]
  exact LinearMap.congr_fun (h1 l₁ χ) x

end StringNet
