import Canon.Lemmas.YangBaxter.PartialTraceBasis
import Canon.Lemmas.YangBaxter.SiteOperator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Explicit operators on `ℂ² ⊗ ℂ²`

Concrete linear maps on the plane `Fin 2 → ℂ` and on its tensor square, with the identities
(Yang–Baxter equation, commutation with `μ ⊗ μ`, partial traces) that make them examples or
counterexamples for enhanced Yang–Baxter operators:

* `jonesR t`, `jonesMu t`: the `R`-matrix of the two-dimensional representation of quantum `sl₂`
  with `q = t⁴`, and its enhancement;
* `bellR`, `bellMu`: the operator `1 + Z ⊗ J`, which solves the Yang–Baxter equation, and a
  diagonal map whose partial traces against it are scalar although `bellMu ⊗ bellMu` does not
  commute with `bellR`;
* `skewR`: a diagonal operator that fails the Yang–Baxter equation while its partial traces are
  scalar.
-/

open TensorProduct

namespace YangBaxter

/-! ### The identity and the flip on a tensor square -/

section General

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- `id ⊗ id`, read on `(V ⊗ V) ⊗ V`, is the identity. -/
theorem lTensorAssoc_id : lTensorAssoc k V (LinearMap.id : Module.End k (V ⊗[k] V)) = LinearMap.id := by
  ext x y z
  simp [lTensorAssoc]

/-- The identity of `V ⊗ V` solves the Yang–Baxter equation. -/
theorem refl_yang_baxter :
    LinearMap.rTensor V (LinearEquiv.refl k (V ⊗[k] V)).toLinearMap ∘ₗ
        lTensorAssoc k V (LinearEquiv.refl k (V ⊗[k] V)).toLinearMap ∘ₗ
          LinearMap.rTensor V (LinearEquiv.refl k (V ⊗[k] V)).toLinearMap =
      lTensorAssoc k V (LinearEquiv.refl k (V ⊗[k] V)).toLinearMap ∘ₗ
        LinearMap.rTensor V (LinearEquiv.refl k (V ⊗[k] V)).toLinearMap ∘ₗ
          lTensorAssoc k V (LinearEquiv.refl k (V ⊗[k] V)).toLinearMap := by
  simp [lTensorAssoc_id]

/-- The flip `x ⊗ y ↦ y ⊗ x` of `V ⊗ V` solves the Yang–Baxter equation. -/
theorem comm_yang_baxter :
    LinearMap.rTensor V (TensorProduct.comm k V V).toLinearMap ∘ₗ
        lTensorAssoc k V (TensorProduct.comm k V V).toLinearMap ∘ₗ
          LinearMap.rTensor V (TensorProduct.comm k V V).toLinearMap =
      lTensorAssoc k V (TensorProduct.comm k V V).toLinearMap ∘ₗ
        LinearMap.rTensor V (TensorProduct.comm k V V).toLinearMap ∘ₗ
          lTensorAssoc k V (TensorProduct.comm k V V).toLinearMap := by
  ext x y z
  simp [lTensorAssoc]

/-- The flip of `V ⊗ V` commutes with `f ⊗ f` for every endomorphism `f` of `V`. -/
theorem comm_comp_map (f : Module.End k V) :
    (TensorProduct.comm k V V).toLinearMap ∘ₗ TensorProduct.map f f =
      TensorProduct.map f f ∘ₗ (TensorProduct.comm k V V).toLinearMap := by
  ext x y
  simp

variable [Module.Free k V] [Module.Finite k V]

/-- The partial trace of the identity of `V ⊗ V`, in the form used for enhanced Yang–Baxter
operators: `Tr₂ (id ∘ (id ⊗ id)) = rank V • id`. -/
theorem refl_partialTrace :
    partialTraceRight k V V ((LinearEquiv.refl k (V ⊗[k] V)).toLinearMap ∘ₗ
        LinearMap.lTensor V (LinearEquiv.refl k V).toLinearMap) =
      (Module.finrank k V : k) • LinearMap.id := by
  have h := partialTraceRight_one (k := k) (W := V) (V := V)
  simpa [Module.End.one_eq_id] using h

/-- The partial trace of the flip `x ⊗ y ↦ y ⊗ x` of `V ⊗ V` is the identity of `V`. -/
theorem partialTraceRight_comm :
    partialTraceRight k V V (TensorProduct.comm k V V).toLinearMap = LinearMap.id := by
  classical
  ext w
  rw [partialTraceRight_apply_eq_sum (Module.Free.chooseBasis k V)]
  simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, Module.Basis.coord_apply, LinearMap.id_coe, id_eq]
  exact (Module.Free.chooseBasis k V).sum_repr w

end General

/-- The basis vector `e i` of the plane `Fin 2 → ℂ`. -/
noncomputable abbrev planeVec (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1

/-- The standard basis of the tensor square of the plane, `(i, j) ↦ e i ⊗ e j`. -/
noncomputable def planeSqBasis :
    Module.Basis (Fin 2 × Fin 2) ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  (Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))

/-- The vectors of `planeSqBasis`. -/
theorem planeSqBasis_apply (i j : Fin 2) :
    planeSqBasis (i, j) = planeVec i ⊗ₜ[ℂ] planeVec j := by
  simp [planeSqBasis]

/-- The standard basis of the tensor cube of the plane, `((i, j), l) ↦ (e i ⊗ e j) ⊗ e l`. -/
noncomputable def planeCubeBasis : Module.Basis ((Fin 2 × Fin 2) × Fin 2) ℂ
    (((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ⊗[ℂ] (Fin 2 → ℂ)) :=
  planeSqBasis.tensorProduct (Pi.basisFun ℂ (Fin 2))

/-- The vectors of `planeCubeBasis`. -/
theorem planeCubeBasis_apply (i j l : Fin 2) :
    planeCubeBasis ((i, j), l) = (planeVec i ⊗ₜ[ℂ] planeVec j) ⊗ₜ[ℂ] planeVec l := by
  simp [planeCubeBasis, planeSqBasis_apply]

/-- A linear map out of the plane is determined by its values on the two basis vectors. -/
theorem plane_hom_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : (Fin 2 → ℂ) →ₗ[ℂ] M}
    (h0 : f (planeVec 0) = g (planeVec 0)) (h1 : f (planeVec 1) = g (planeVec 1)) : f = g := by
  apply (Pi.basisFun ℂ (Fin 2)).ext
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The partial trace over the second factor of an endomorphism of the tensor square of the plane,
evaluated on a vector: the sum over the two basis vectors `e j` of the coefficient of `e j` in
the second factor of `X (w ⊗ e j)`. -/
theorem plane_partialTraceRight_apply (X : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))
    (w : Fin 2 → ℂ) :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) X w =
      TensorProduct.rid ℂ (Fin 2 → ℂ)
          (LinearMap.lTensor (Fin 2 → ℂ) (LinearMap.proj 0) (X (w ⊗ₜ[ℂ] planeVec 0))) +
        TensorProduct.rid ℂ (Fin 2 → ℂ)
          (LinearMap.lTensor (Fin 2 → ℂ) (LinearMap.proj 1) (X (w ⊗ₜ[ℂ] planeVec 1))) := by
  rw [partialTraceRight_apply_eq_sum (Pi.basisFun ℂ (Fin 2)), Fin.sum_univ_two]
  have h : ∀ j : Fin 2, (Pi.basisFun ℂ (Fin 2)).coord j = LinearMap.proj j := by
    intro j
    ext v
    simp
  simp [h]

/-- The diagonal endomorphism `e₀ ↦ c₀ e₀`, `e₁ ↦ c₁ e₁` of the plane. -/
noncomputable def planeDiag (c₀ c₁ : ℂ) : Module.End ℂ (Fin 2 → ℂ) :=
  (Pi.basisFun ℂ (Fin 2)).constr ℂ ![c₀ • planeVec 0, c₁ • planeVec 1]

/-- `planeDiag c₀ c₁` multiplies the first basis vector by `c₀`. -/
@[simp]
theorem planeDiag_apply_zero (c₀ c₁ : ℂ) : planeDiag c₀ c₁ (planeVec 0) = c₀ • planeVec 0 := by
  simp [planeDiag]

/-- `planeDiag c₀ c₁` multiplies the second basis vector by `c₁`. -/
@[simp]
theorem planeDiag_apply_one (c₀ c₁ : ℂ) : planeDiag c₀ c₁ (planeVec 1) = c₁ • planeVec 1 := by
  simp [planeDiag]

/-- Diagonal endomorphisms of the plane compose entry by entry. -/
theorem planeDiag_comp (a₀ a₁ c₀ c₁ : ℂ) :
    planeDiag a₀ a₁ ∘ₗ planeDiag c₀ c₁ = planeDiag (a₀ * c₀) (a₁ * c₁) := by
  apply plane_hom_ext <;> simp [smul_smul, mul_comm]

/-- The diagonal endomorphism with entries `1`, `1` is the identity. -/
theorem planeDiag_one_one : planeDiag 1 1 = LinearMap.id := by
  apply plane_hom_ext <;> simp

/-- The diagonal automorphism `e₀ ↦ c₀ e₀`, `e₁ ↦ c₁ e₁` of the plane, for invertible `c₀`,
`c₁`. -/
noncomputable def planeDiagEquiv (c₀ c₁ : ℂˣ) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofLinearMap (planeDiag c₀ c₁) (planeDiag ((c₀⁻¹ : ℂˣ) : ℂ) ((c₁⁻¹ : ℂˣ) : ℂ))
    (by rw [planeDiag_comp, Units.mul_inv, Units.mul_inv, planeDiag_one_one])
    (by rw [planeDiag_comp, Units.inv_mul, Units.inv_mul, planeDiag_one_one])

/-- `planeDiagEquiv c₀ c₁` multiplies the first basis vector by `c₀`. -/
@[simp]
theorem planeDiagEquiv_apply_zero (c₀ c₁ : ℂˣ) :
    planeDiagEquiv c₀ c₁ (planeVec 0) = (c₀ : ℂ) • planeVec 0 :=
  planeDiag_apply_zero _ _

/-- `planeDiagEquiv c₀ c₁` multiplies the second basis vector by `c₁`. -/
@[simp]
theorem planeDiagEquiv_apply_one (c₀ c₁ : ℂˣ) :
    planeDiagEquiv c₀ c₁ (planeVec 1) = (c₁ : ℂ) • planeVec 1 :=
  planeDiag_apply_one _ _

/-! ### The `R`-matrix of the Jones polynomial -/

/-- The images of the basis vectors `e i ⊗ e j` under the `R`-matrix of the two-dimensional
representation of quantum `sl₂`, with parameter `x = q^{1/4}`. -/
noncomputable def jonesRFun (x : ℂ) : Fin 2 × Fin 2 → (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)
  | (0, 0) => x • (planeVec 0 ⊗ₜ[ℂ] planeVec 0)
  | (0, 1) => (x - x⁻¹ ^ 3) • (planeVec 0 ⊗ₜ[ℂ] planeVec 1) + x⁻¹ • (planeVec 1 ⊗ₜ[ℂ] planeVec 0)
  | (1, 0) => x⁻¹ • (planeVec 0 ⊗ₜ[ℂ] planeVec 1)
  | (1, 1) => x • (planeVec 1 ⊗ₜ[ℂ] planeVec 1)

/-- The images of the basis vectors under the inverse of the `R`-matrix `jonesRFun x`. -/
noncomputable def jonesRInvFun (x : ℂ) : Fin 2 × Fin 2 → (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)
  | (0, 0) => x⁻¹ • (planeVec 0 ⊗ₜ[ℂ] planeVec 0)
  | (0, 1) => x • (planeVec 1 ⊗ₜ[ℂ] planeVec 0)
  | (1, 0) => x • (planeVec 0 ⊗ₜ[ℂ] planeVec 1) + (x⁻¹ - x ^ 3) • (planeVec 1 ⊗ₜ[ℂ] planeVec 0)
  | (1, 1) => x⁻¹ • (planeVec 1 ⊗ₜ[ℂ] planeVec 1)

/-- The linear map on the tensor square of the plane with values `jonesRFun x` on the basis. -/
noncomputable def jonesRLin (x : ℂ) : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  planeSqBasis.constr ℂ (jonesRFun x)

/-- The linear map on the tensor square of the plane with values `jonesRInvFun x` on the basis. -/
noncomputable def jonesRInvLin (x : ℂ) : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  planeSqBasis.constr ℂ (jonesRInvFun x)

/-- Values of `jonesRLin` on the basis. -/
theorem jonesRLin_apply (x : ℂ) (i j : Fin 2) :
    jonesRLin x (planeVec i ⊗ₜ[ℂ] planeVec j) = jonesRFun x (i, j) := by
  rw [← planeSqBasis_apply, jonesRLin, Module.Basis.constr_basis]

/-- Values of `jonesRInvLin` on the basis. -/
theorem jonesRInvLin_apply (x : ℂ) (i j : Fin 2) :
    jonesRInvLin x (planeVec i ⊗ₜ[ℂ] planeVec j) = jonesRInvFun x (i, j) := by
  rw [← planeSqBasis_apply, jonesRInvLin, Module.Basis.constr_basis]

/-- `jonesRInvLin x` is a right inverse of `jonesRLin x` for `x ≠ 0`. -/
theorem jonesRLin_comp_jonesRInvLin {x : ℂ} (hx : x ≠ 0) :
    jonesRLin x ∘ₗ jonesRInvLin x = LinearMap.id := by
  apply planeSqBasis.ext
  rintro ⟨i, j⟩
  rw [planeSqBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [jonesRLin_apply, jonesRInvLin_apply, jonesRFun, jonesRInvFun, smul_smul, hx]
  match_scalars <;> field_simp
  ring

/-- `jonesRInvLin x` is a left inverse of `jonesRLin x` for `x ≠ 0`. -/
theorem jonesRInvLin_comp_jonesRLin {x : ℂ} (hx : x ≠ 0) :
    jonesRInvLin x ∘ₗ jonesRLin x = LinearMap.id := by
  apply planeSqBasis.ext
  rintro ⟨i, j⟩
  rw [planeSqBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [jonesRLin_apply, jonesRInvLin_apply, jonesRFun, jonesRInvFun, smul_smul, hx]
  match_scalars <;> field_simp
  ring

/-- The `R`-matrix of the two-dimensional representation of quantum `sl₂` with `q = t⁴`, as a
linear automorphism of the tensor square of the plane:
`e₀ ⊗ e₀ ↦ t e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ (t - t⁻³) e₀ ⊗ e₁ + t⁻¹ e₁ ⊗ e₀`, `e₁ ⊗ e₀ ↦ t⁻¹ e₀ ⊗ e₁`,
`e₁ ⊗ e₁ ↦ t e₁ ⊗ e₁`. -/
noncomputable def jonesR (t : ℂˣ) :
    ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  LinearEquiv.ofLinearMap (jonesRLin t) (jonesRInvLin t) (jonesRLin_comp_jonesRInvLin t.ne_zero)
    (jonesRInvLin_comp_jonesRLin t.ne_zero)

/-- The enhancement of `jonesR t`: the diagonal automorphism `e₀ ↦ t⁻² e₀`, `e₁ ↦ t² e₁` of the
plane. -/
noncomputable def jonesMu (t : ℂˣ) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  planeDiagEquiv (t⁻¹ ^ 2) (t ^ 2)

/-- The value of `jonesR t` on a basis vector. -/
theorem jonesR_apply (t : ℂˣ) (i j : Fin 2) :
    jonesR t (planeVec i ⊗ₜ[ℂ] planeVec j) = jonesRFun t (i, j) :=
  jonesRLin_apply t i j

/-- The value of the inverse of `jonesR t` on a basis vector. -/
theorem jonesR_symm_apply (t : ℂˣ) (i j : Fin 2) :
    (jonesR t).symm (planeVec i ⊗ₜ[ℂ] planeVec j) = jonesRInvFun t (i, j) :=
  jonesRInvLin_apply t i j

/-- `jonesMu t` multiplies the first basis vector by `t⁻²`. -/
theorem jonesMu_apply_zero (t : ℂˣ) : jonesMu t (planeVec 0) = ((t : ℂ)⁻¹ ^ 2) • planeVec 0 := by
  simp [jonesMu]

/-- `jonesMu t` multiplies the second basis vector by `t²`. -/
theorem jonesMu_apply_one (t : ℂˣ) : jonesMu t (planeVec 1) = ((t : ℂ) ^ 2) • planeVec 1 := by
  simp [jonesMu]

/-- `jonesR t` solves the Yang–Baxter equation. -/
theorem jonesR_yang_baxter (t : ℂˣ) :
    LinearMap.rTensor (Fin 2 → ℂ) (jonesR t).toLinearMap ∘ₗ
        lTensorAssoc ℂ (Fin 2 → ℂ) (jonesR t).toLinearMap ∘ₗ
          LinearMap.rTensor (Fin 2 → ℂ) (jonesR t).toLinearMap =
      lTensorAssoc ℂ (Fin 2 → ℂ) (jonesR t).toLinearMap ∘ₗ
        LinearMap.rTensor (Fin 2 → ℂ) (jonesR t).toLinearMap ∘ₗ
          lTensorAssoc ℂ (Fin 2 → ℂ) (jonesR t).toLinearMap := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  apply planeCubeBasis.ext
  rintro ⟨⟨i, j⟩, l⟩
  rw [planeCubeBasis_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [lTensorAssoc, jonesR_apply, jonesRFun, smul_smul, ht, TensorProduct.tmul_add,
      TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] <;>
    first | ring1 | (match_scalars <;> (try field_simp); ring1)

/-- `jonesR t` commutes with `jonesMu t ⊗ jonesMu t`. -/
theorem jonesR_comm (t : ℂˣ) :
    (jonesR t).toLinearMap ∘ₗ TensorProduct.map (jonesMu t).toLinearMap (jonesMu t).toLinearMap =
      TensorProduct.map (jonesMu t).toLinearMap (jonesMu t).toLinearMap ∘ₗ
        (jonesR t).toLinearMap := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  apply planeSqBasis.ext
  rintro ⟨i, j⟩
  rw [planeSqBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [jonesR_apply, jonesRFun, jonesMu_apply_zero, jonesMu_apply_one, smul_smul, ht,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul] <;>
    first | ring1 | (match_scalars; field_simp)

/-- The partial trace of `jonesR t ∘ (id ⊗ jonesMu t)` is `t³`. -/
theorem jonesR_partialTrace (t : ℂˣ) :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        ((jonesR t).toLinearMap ∘ₗ LinearMap.lTensor (Fin 2 → ℂ) (jonesMu t).toLinearMap) =
      ((t : ℂ) ^ 3) • LinearMap.id := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  apply plane_hom_ext <;> rw [plane_partialTraceRight_apply] <;>
    simp [jonesR_apply, jonesRFun, jonesMu_apply_zero, jonesMu_apply_one, smul_smul,
      TensorProduct.tmul_smul] <;>
    first | ring1 | (match_scalars; (try field_simp); ring1)

/-- The partial trace of `(jonesR t)⁻¹ ∘ (id ⊗ jonesMu t)` is `t⁻³`. -/
theorem jonesR_symm_partialTrace (t : ℂˣ) :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        ((jonesR t).symm.toLinearMap ∘ₗ LinearMap.lTensor (Fin 2 → ℂ) (jonesMu t).toLinearMap) =
      ((t : ℂ)⁻¹ ^ 3) • LinearMap.id := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  apply plane_hom_ext <;> rw [plane_partialTraceRight_apply] <;>
    simp [jonesR_symm_apply, jonesRInvFun, jonesMu_apply_zero, jonesMu_apply_one, smul_smul,
      TensorProduct.tmul_smul] <;>
    first | ring1 | (match_scalars; (try field_simp); ring1)

/-! ### The Bell matrix: the commutation axiom is independent -/

/-- The coordinates of a basis vector of the tensor square of the plane. -/
theorem planeSqBasis_repr_tmul (i j : Fin 2) :
    planeSqBasis.repr (planeVec i ⊗ₜ[ℂ] planeVec j) = Finsupp.single (i, j) 1 := by
  rw [← planeSqBasis_apply, Module.Basis.repr_self]

/-- The coordinates of a basis vector of the tensor cube of the plane. -/
theorem planeCubeBasis_repr_tmul (i j l : Fin 2) :
    planeCubeBasis.repr ((planeVec i ⊗ₜ[ℂ] planeVec j) ⊗ₜ[ℂ] planeVec l) =
      Finsupp.single ((i, j), l) 1 := by
  rw [← planeCubeBasis_apply, Module.Basis.repr_self]

/-! ### Traces for the operator of the Jones polynomial -/

/-- The trace of `jonesMu t` is `t² + t⁻²`. -/
theorem trace_jonesMu (t : ℂˣ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (jonesMu t).toLinearMap = (t : ℂ) ^ 2 + (t : ℂ)⁻¹ ^ 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace, Fin.sum_univ_two]
  have h0 := jonesMu_apply_zero t
  have h1 := jonesMu_apply_one t
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    LinearEquiv.coe_coe, h0, h1]
  simp [add_comm]

/-- The trace of an endomorphism of the tensor square of the plane is the sum of its four
diagonal coefficients in the standard basis. -/
theorem plane_trace_eq (X : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) :
    LinearMap.trace ℂ _ X =
      planeSqBasis.repr (X (planeVec 0 ⊗ₜ[ℂ] planeVec 0)) (0, 0) +
        planeSqBasis.repr (X (planeVec 0 ⊗ₜ[ℂ] planeVec 1)) (0, 1) +
        planeSqBasis.repr (X (planeVec 1 ⊗ₜ[ℂ] planeVec 0)) (1, 0) +
        planeSqBasis.repr (X (planeVec 1 ⊗ₜ[ℂ] planeVec 1)) (1, 1) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ planeSqBasis, Matrix.trace, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, planeSqBasis_apply]
  ring

/-- The trace of `jonesR t ^ 2 ∘ (jonesMu t ⊗ jonesMu t)`. -/
theorem trace_jonesR_sq_comp_map (t : ℂˣ) :
    LinearMap.trace ℂ _
        ((((jonesR t).toLinearMap : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) ^ 2) ∘ₗ
          TensorProduct.map (jonesMu t).toLinearMap (jonesMu t).toLinearMap) =
      (t : ℂ) ^ 6 + (t : ℂ) ^ 2 + (t : ℂ)⁻¹ ^ 2 + (t : ℂ)⁻¹ ^ 6 := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  rw [plane_trace_eq]
  simp [pow_succ, jonesR_apply, jonesRFun, jonesMu_apply_zero, jonesMu_apply_one, smul_smul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', planeSqBasis_repr_tmul]
  field_simp
  ring

/-- The trace of `jonesR t ^ 3 ∘ (jonesMu t ⊗ jonesMu t)`. -/
theorem trace_jonesR_cube_comp_map (t : ℂˣ) :
    LinearMap.trace ℂ _
        ((((jonesR t).toLinearMap : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) ^ 3) ∘ₗ
          TensorProduct.map (jonesMu t).toLinearMap (jonesMu t).toLinearMap) =
      (t : ℂ) ^ 7 + (t : ℂ) ^ 3 + (t : ℂ)⁻¹ - (t : ℂ)⁻¹ ^ 9 := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  rw [plane_trace_eq]
  simp [pow_succ, jonesR_apply, jonesRFun, jonesMu_apply_zero, jonesMu_apply_one, smul_smul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', planeSqBasis_repr_tmul]
  field_simp
  ring

/-- The images of the basis vectors under the Bell matrix `1 + Z ⊗ J`, where `Z e₀ = e₀`,
`Z e₁ = -e₁`, `J e₀ = -e₁`, `J e₁ = e₀`. -/
noncomputable def bellRFun : Fin 2 × Fin 2 → (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)
  | (0, 0) => planeVec 0 ⊗ₜ[ℂ] planeVec 0 - planeVec 0 ⊗ₜ[ℂ] planeVec 1
  | (0, 1) => planeVec 0 ⊗ₜ[ℂ] planeVec 0 + planeVec 0 ⊗ₜ[ℂ] planeVec 1
  | (1, 0) => planeVec 1 ⊗ₜ[ℂ] planeVec 0 + planeVec 1 ⊗ₜ[ℂ] planeVec 1
  | (1, 1) => planeVec 1 ⊗ₜ[ℂ] planeVec 1 - planeVec 1 ⊗ₜ[ℂ] planeVec 0

/-- The images of the basis vectors under the inverse `(1 - Z ⊗ J) / 2` of the Bell matrix. -/
noncomputable def bellRInvFun : Fin 2 × Fin 2 → (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)
  | (0, 0) => (2 : ℂ)⁻¹ • (planeVec 0 ⊗ₜ[ℂ] planeVec 0 + planeVec 0 ⊗ₜ[ℂ] planeVec 1)
  | (0, 1) => (2 : ℂ)⁻¹ • (planeVec 0 ⊗ₜ[ℂ] planeVec 1 - planeVec 0 ⊗ₜ[ℂ] planeVec 0)
  | (1, 0) => (2 : ℂ)⁻¹ • (planeVec 1 ⊗ₜ[ℂ] planeVec 0 - planeVec 1 ⊗ₜ[ℂ] planeVec 1)
  | (1, 1) => (2 : ℂ)⁻¹ • (planeVec 1 ⊗ₜ[ℂ] planeVec 0 + planeVec 1 ⊗ₜ[ℂ] planeVec 1)

/-- The linear map on the tensor square of the plane with values `bellRFun` on the basis. -/
noncomputable def bellRLin : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  planeSqBasis.constr ℂ bellRFun

/-- The linear map on the tensor square of the plane with values `bellRInvFun` on the basis. -/
noncomputable def bellRInvLin : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  planeSqBasis.constr ℂ bellRInvFun

/-- Values of `bellRLin` on the basis. -/
theorem bellRLin_apply (i j : Fin 2) :
    bellRLin (planeVec i ⊗ₜ[ℂ] planeVec j) = bellRFun (i, j) := by
  rw [← planeSqBasis_apply, bellRLin, Module.Basis.constr_basis]

/-- Values of `bellRInvLin` on the basis. -/
theorem bellRInvLin_apply (i j : Fin 2) :
    bellRInvLin (planeVec i ⊗ₜ[ℂ] planeVec j) = bellRInvFun (i, j) := by
  rw [← planeSqBasis_apply, bellRInvLin, Module.Basis.constr_basis]

/-- The Bell matrix as a linear automorphism of the tensor square of the plane. -/
noncomputable def bellR : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  LinearEquiv.ofLinearMap bellRLin bellRInvLin
    (by
      apply planeSqBasis.ext
      rintro ⟨i, j⟩
      rw [planeSqBasis_apply]
      fin_cases i <;> fin_cases j <;>
        simp [bellRLin_apply, bellRInvLin_apply, bellRFun, bellRInvFun] <;> module)
    (by
      apply planeSqBasis.ext
      rintro ⟨i, j⟩
      rw [planeSqBasis_apply]
      fin_cases i <;> fin_cases j <;>
        simp [bellRLin_apply, bellRInvLin_apply, bellRFun, bellRInvFun] <;> module)

/-- The value of the Bell matrix on a basis vector. -/
theorem bellR_apply (i j : Fin 2) : bellR (planeVec i ⊗ₜ[ℂ] planeVec j) = bellRFun (i, j) :=
  bellRLin_apply i j

/-- The value of the inverse of the Bell matrix on a basis vector. -/
theorem bellR_symm_apply (i j : Fin 2) :
    bellR.symm (planeVec i ⊗ₜ[ℂ] planeVec j) = bellRInvFun (i, j) :=
  bellRInvLin_apply i j

/-- The diagonal automorphism `e₀ ↦ e₀`, `e₁ ↦ 2 e₁` of the plane. -/
noncomputable def bellMu : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  planeDiagEquiv 1 (Units.mk0 2 two_ne_zero)

/-- `bellMu` fixes the first basis vector. -/
theorem bellMu_apply_zero : bellMu (planeVec 0) = planeVec 0 := by
  simp [bellMu]

/-- `bellMu` doubles the second basis vector. -/
theorem bellMu_apply_one : bellMu (planeVec 1) = (2 : ℂ) • planeVec 1 := by
  simp [bellMu]

/-- The Bell matrix solves the Yang–Baxter equation. -/
theorem bellR_yang_baxter :
    LinearMap.rTensor (Fin 2 → ℂ) bellR.toLinearMap ∘ₗ
        lTensorAssoc ℂ (Fin 2 → ℂ) bellR.toLinearMap ∘ₗ
          LinearMap.rTensor (Fin 2 → ℂ) bellR.toLinearMap =
      lTensorAssoc ℂ (Fin 2 → ℂ) bellR.toLinearMap ∘ₗ
        LinearMap.rTensor (Fin 2 → ℂ) bellR.toLinearMap ∘ₗ
          lTensorAssoc ℂ (Fin 2 → ℂ) bellR.toLinearMap := by
  apply planeCubeBasis.ext
  rintro ⟨⟨i, j⟩, l⟩
  rw [planeCubeBasis_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [lTensorAssoc, bellR_apply, bellRFun, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul] <;>
    abel

/-- The partial trace of `bellR ∘ (id ⊗ bellMu)` is `3`. -/
theorem bellR_partialTrace :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        (bellR.toLinearMap ∘ₗ LinearMap.lTensor (Fin 2 → ℂ) bellMu.toLinearMap) =
      (3 : ℂ) • LinearMap.id := by
  apply plane_hom_ext <;> rw [plane_partialTraceRight_apply] <;>
    simp [bellR_apply, bellRFun, bellMu_apply_zero, bellMu_apply_one, TensorProduct.tmul_smul] <;>
    first | ring1 | module

/-- The partial trace of `bellR⁻¹ ∘ (id ⊗ bellMu)` is `3 / 2`. -/
theorem bellR_symm_partialTrace :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        (bellR.symm.toLinearMap ∘ₗ LinearMap.lTensor (Fin 2 → ℂ) bellMu.toLinearMap) =
      (3 / 2 : ℂ) • LinearMap.id := by
  apply plane_hom_ext <;> rw [plane_partialTraceRight_apply] <;>
    simp [bellR_symm_apply, bellRInvFun, bellMu_apply_zero, bellMu_apply_one,
      TensorProduct.tmul_smul] <;>
    first | ring1 | module

/-- The Bell matrix does not commute with `bellMu ⊗ bellMu`. -/
theorem bellR_not_comm :
    bellR.toLinearMap ∘ₗ TensorProduct.map bellMu.toLinearMap bellMu.toLinearMap ≠
      TensorProduct.map bellMu.toLinearMap bellMu.toLinearMap ∘ₗ bellR.toLinearMap := by
  intro h
  have h' := congrArg
    (fun f : Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) =>
      planeSqBasis.repr (f (planeVec 0 ⊗ₜ[ℂ] planeVec 0)) (0, 1)) h
  simp [bellR_apply, bellRFun, bellMu_apply_zero, bellMu_apply_one, TensorProduct.tmul_smul,
    planeSqBasis_repr_tmul] at h'

/-- A square root of `2` in `ℂ`, as a unit. -/
noncomputable def sqrtTwoUnit : ℂˣ :=
  Units.mk0 ((Real.sqrt 2 : ℝ) : ℂ) (by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by norm_num)]
    norm_num)

/-- The square of `sqrtTwoUnit` is `2`. -/
theorem sqrtTwoUnit_mul_self : (sqrtTwoUnit : ℂ) * (sqrtTwoUnit : ℂ) = 2 := by
  simp only [sqrtTwoUnit, Units.val_mk0]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The unit `3 / √2 = (3 / 2) √2` of `ℂ`. -/
noncomputable def threeDivSqrtTwoUnit : ℂˣ :=
  Units.mk0 (3 / 2) (by norm_num) * sqrtTwoUnit

/-- `√2 * (3 / √2) = 3`. -/
theorem sqrtTwoUnit_mul_threeDivSqrtTwoUnit :
    (sqrtTwoUnit : ℂ) * (threeDivSqrtTwoUnit : ℂ) = 3 := by
  have h := sqrtTwoUnit_mul_self
  simp only [threeDivSqrtTwoUnit, Units.val_mul, Units.val_mk0]
  linear_combination (3 / 2 : ℂ) * h

/-- `(√2)⁻¹ * (3 / √2) = 3 / 2`. -/
theorem sqrtTwoUnit_inv_mul_threeDivSqrtTwoUnit :
    (sqrtTwoUnit : ℂ)⁻¹ * (threeDivSqrtTwoUnit : ℂ) = 3 / 2 := by
  have h : (sqrtTwoUnit : ℂ) ≠ 0 := sqrtTwoUnit.ne_zero
  simp only [threeDivSqrtTwoUnit, Units.val_mul, Units.val_mk0]
  field_simp

/-! ### A diagonal operator that fails the Yang–Baxter equation -/

/-- The diagonal linear map `e i ⊗ e j ↦ c (i, j) • e i ⊗ e j` of the tensor square of the
plane. -/
noncomputable def planeSqDiag (c : Fin 2 × Fin 2 → ℂ) :
    Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  planeSqBasis.constr ℂ fun p => c p • planeSqBasis p

/-- Values of `planeSqDiag` on the basis. -/
theorem planeSqDiag_apply (c : Fin 2 × Fin 2 → ℂ) (i j : Fin 2) :
    planeSqDiag c (planeVec i ⊗ₜ[ℂ] planeVec j) = c (i, j) • (planeVec i ⊗ₜ[ℂ] planeVec j) := by
  rw [← planeSqBasis_apply, planeSqDiag, Module.Basis.constr_basis]

/-- The diagonal automorphism of the tensor square of the plane with eigenvalue `1` on
`e₀ ⊗ e₀`, `e₁ ⊗ e₁` and eigenvalue `4` on `e₀ ⊗ e₁`, `e₁ ⊗ e₀`. -/
noncomputable def skewR : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
  LinearEquiv.ofLinearMap (planeSqDiag fun p => if p.1 = p.2 then 1 else 4)
    (planeSqDiag fun p => if p.1 = p.2 then 1 else 4⁻¹)
    (by
      apply planeSqBasis.ext
      rintro ⟨i, j⟩
      rw [planeSqBasis_apply]
      fin_cases i <;> fin_cases j <;> simp [planeSqDiag_apply])
    (by
      apply planeSqBasis.ext
      rintro ⟨i, j⟩
      rw [planeSqBasis_apply]
      fin_cases i <;> fin_cases j <;> simp [planeSqDiag_apply])

/-- The value of `skewR` on a basis vector. -/
theorem skewR_apply (i j : Fin 2) :
    skewR (planeVec i ⊗ₜ[ℂ] planeVec j) =
      (if i = j then (1 : ℂ) else 4) • (planeVec i ⊗ₜ[ℂ] planeVec j) :=
  planeSqDiag_apply _ i j

/-- The value of the inverse of `skewR` on a basis vector. -/
theorem skewR_symm_apply (i j : Fin 2) :
    skewR.symm (planeVec i ⊗ₜ[ℂ] planeVec j) =
      (if i = j then (1 : ℂ) else 4⁻¹) • (planeVec i ⊗ₜ[ℂ] planeVec j) :=
  planeSqDiag_apply _ i j

/-- `skewR` does not solve the Yang–Baxter equation. -/
theorem skewR_not_yang_baxter :
    LinearMap.rTensor (Fin 2 → ℂ) skewR.toLinearMap ∘ₗ
        lTensorAssoc ℂ (Fin 2 → ℂ) skewR.toLinearMap ∘ₗ
          LinearMap.rTensor (Fin 2 → ℂ) skewR.toLinearMap ≠
      lTensorAssoc ℂ (Fin 2 → ℂ) skewR.toLinearMap ∘ₗ
        LinearMap.rTensor (Fin 2 → ℂ) skewR.toLinearMap ∘ₗ
          lTensorAssoc ℂ (Fin 2 → ℂ) skewR.toLinearMap := by
  intro h
  have h' := congrArg
    (fun f : Module.End ℂ (((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ⊗[ℂ] (Fin 2 → ℂ)) =>
      planeCubeBasis.repr (f ((planeVec 0 ⊗ₜ[ℂ] planeVec 0) ⊗ₜ[ℂ] planeVec 1)) ((0, 0), 1)) h
  simp [lTensorAssoc, skewR_apply, TensorProduct.tmul_smul, planeCubeBasis_repr_tmul] at h'

/-- The partial trace of `skewR ∘ (id ⊗ id)` is `5`. -/
theorem skewR_partialTrace :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        (skewR.toLinearMap ∘ₗ
          LinearMap.lTensor (Fin 2 → ℂ) (LinearEquiv.refl ℂ (Fin 2 → ℂ)).toLinearMap) =
      (5 : ℂ) • LinearMap.id := by
  apply plane_hom_ext <;> rw [plane_partialTraceRight_apply] <;>
    simp [skewR_apply] <;>
    first | ring1 | module

/-- The partial trace of `skewR⁻¹ ∘ (id ⊗ id)` is `5 / 4`. -/
theorem skewR_symm_partialTrace :
    partialTraceRight ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
        (skewR.symm.toLinearMap ∘ₗ
          LinearMap.lTensor (Fin 2 → ℂ) (LinearEquiv.refl ℂ (Fin 2 → ℂ)).toLinearMap) =
      (5 / 4 : ℂ) • LinearMap.id := by
  apply plane_hom_ext <;> rw [plane_partialTraceRight_apply] <;>
    simp [skewR_symm_apply] <;>
    first | ring1 | module

end YangBaxter
