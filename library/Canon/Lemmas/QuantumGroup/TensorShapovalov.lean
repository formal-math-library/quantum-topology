/-
Existence, uniqueness and values of the factor-wise q-Shapovalov form.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Canon.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.Shapovalov
import Canon.Lemmas.PiTensorProduct.Semilinear
import Canon.Lemmas.PiTensorProduct.Snoc

/-!
# Lemmas on the factor-wise q-Shapovalov form

Let `V(λ_m)` be the space of the integrable highest weight module with `⟨h_i, λ_m⟩ = lam m i`.
The factor-wise q-Shapovalov form `QuantumGroup.IntegrableModule.Carrier.piTensorShapovalov C lam`
on `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`, antilinear in the first variable and linear in the second, exists and
is unique (`existsUnique_piTensorShapovalov`), with `⟨⨂ x_m, ⨂ y_m⟩ = ∏ ⟨x_m, y_m⟩`
(`piTensorShapovalov_tprod`).  For the numbers `⟨h_i, λ_m⟩` of dominant weights of a weight
lattice it is the form `QuantumGroup.IntegrableModule.piTensorShapovalov` of the tensor product
of the modules.

The other lemmas are stated for the form with its variables exchanged,
`QuantumGroup.IntegrableModule.Carrier.piTensorShapovalovFlip C lam`, `(x, y) ↦ ⟨y, x⟩`, linear
in the first variable and antilinear in the second (`piTensorShapovalovFlip_eq_flip`).  It is
`(x, y) ↦ (x, bar y)` for the product `piTensorPolarization C lam` of the polarizations of the
factors and the tensor product `piTensorBar C lam` of their bar involutions
(`piTensorShapovalovFlip_apply`), with the value `∏ ⟨y_m, x_m⟩` at `(⨂ x_m, ⨂ y_m)`
(`piTensorShapovalovFlip_tprod`).  An operator on one factor of its second variable moves to the
first variable as its adjoint for the q-Shapovalov form of that factor
(`piTensorShapovalovFlip_map`, `piTensorShapovalovFlip_map_update`,
`piTensorShapovalovFlip_update_opF`, `piTensorShapovalovFlip_update_opE`,
`piTensorShapovalovFlip_update_opK`).  With one more factor its value at `(x ⊗ a, y ⊗ b)` is the
value at `(x, y)` times `⟨b, a⟩` (`piTensorShapovalovFlip_snocTensor`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The tensor product of the bar involutions of the modules `V(λ_m)`: the map of
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`, semilinear over `q ↦ q⁻¹`, with `⨂ x_m ↦ ⨂ bar x_m`. -/
noncomputable def piTensorBar :
    (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m) :=
  PiTensorProduct.mapSemilinear ratFuncBar fun m => barSemilinear C (lam m)

/-- The tensor product of the bar involutions on a pure tensor. -/
theorem piTensorBar_tprod (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (⨂ₜ[RatFunc ℚ] m, x m) = ⨂ₜ[RatFunc ℚ] m, bar C (lam m) (x m) :=
  PiTensorProduct.mapSemilinear_tprod _ _ x

/-- The product of the polarizations of the modules `V(λ_m)`: the bilinear form on
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` with `(⨂ x_m, ⨂ y_m) = ∏ (x_m, y_m)`. -/
noncomputable def piTensorPolarization :
    LinearMap.BilinForm (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  PiTensorProduct.dualDistrib ∘ₗ PiTensorProduct.map fun m => polarization C (lam m)

/-- The product of the polarizations on pure tensors. -/
theorem piTensorPolarization_tprod (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    piTensorPolarization C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
      ∏ m, polarization C (lam m) (x m) (y m) := by
  rw [piTensorPolarization, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.dualDistrib_apply]

/-- The form `(x, y) ↦ (x, bar y)` on the tensor product, built from the product of the
polarizations and the tensor product of the bar involutions. -/
noncomputable def piTensorPolarizationBar :
    (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ :=
  (piTensorPolarization C lam).compl₂ (piTensorBar C lam)

/-- On pure tensors the form `(x, y) ↦ (x, bar y)` is the product of the q-Shapovalov forms of
the factors, with the arguments exchanged. -/
theorem piTensorPolarizationBar_tprod (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    piTensorPolarizationBar C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
      ∏ m, Carrier.shapovalov C (lam m) (y m) (x m) := by
  rw [piTensorPolarizationBar, LinearMap.compl₂_apply, piTensorBar_tprod,
    piTensorPolarization_tprod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [shapovalov_apply, polarization_symm]

/-- Two forms on the tensor product, linear in the first variable and antilinear in the second,
that agree on pure tensors are equal. -/
theorem piTensor_sesquilinear_ext
    {B B' : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ}
    (h : ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
      B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
        B' (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m)) : B = B' := by
  refine LinearMap.ext fun z => LinearMap.ext fun w => ?_
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r' y =>
      simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, h]
    | add w w' hw hw' => rw [map_add, map_add, hw, hw']
  | add z z' hz hz' =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz, hz']

/-- Two forms on the tensor product, antilinear in the first variable and linear in the second,
that agree on pure tensors are equal. -/
theorem piTensor_sesquilinear_ext'
    {B B' : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h : ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
      B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
        B' (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m)) : B = B' := by
  have hf : B.flip = B'.flip := piTensor_sesquilinear_ext C lam fun x y => h y x
  refine LinearMap.ext fun z => LinearMap.ext fun w => ?_
  exact LinearMap.congr_fun (LinearMap.congr_fun hf w) z

/-- There is exactly one form on the tensor product, antilinear in the first variable and linear
in the second, whose value on pure tensors is the product of the q-Shapovalov forms of the
factors: the form `(x, y) ↦ (y, bar x)`, for the product of the polarizations and the tensor
product of the bar involutions of the factors, has these values, and the pure tensors span the
tensor product. -/
theorem existsUnique_piTensorShapovalov :
    ∃! B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ,
      ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
        B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
          ∏ m, Carrier.shapovalov C (lam m) (x m) (y m) :=
  ⟨(piTensorPolarizationBar C lam).flip, fun x y => piTensorPolarizationBar_tprod C lam y x,
    fun _ hB => piTensor_sesquilinear_ext' C lam fun x y =>
      (hB x y).trans (piTensorPolarizationBar_tprod C lam y x).symm⟩

end IntegrableModule.RootForm

namespace IntegrableModule.Carrier

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The factor-wise q-Shapovalov form on the tensor product over `ℚ(q)` of the spaces of the
integrable highest weight modules with `⟨h_i, λ_m⟩ = lam m i`: the form, antilinear in the first
variable for the involution `q ↦ q⁻¹` and linear in the second, whose value on pure tensors is
the product of the q-Shapovalov forms of the factors,
`⟨x_1 ⊗ ⋯ ⊗ x_ℓ, y_1 ⊗ ⋯ ⊗ y_ℓ⟩ = ⟨x_1, y_1⟩ ⋯ ⟨x_ℓ, y_ℓ⟩`; there is exactly one
(`RootForm.existsUnique_piTensorShapovalov`).  For the numbers `⟨h_i, λ_m⟩` of dominant weights
`λ_m` of a weight lattice it is `QuantumGroup.IntegrableModule.piTensorShapovalov`. -/
noncomputable def piTensorShapovalov :
    (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (RootForm.existsUnique_piTensorShapovalov C lam).choose

/-- The factor-wise q-Shapovalov form with its two variables exchanged: `(x, y) ↦ ⟨y, x⟩_Ш`,
linear in the first variable and antilinear in the second for the involution `q ↦ q⁻¹`. -/
noncomputable def piTensorShapovalovFlip :
    (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ :=
  (piTensorShapovalov C lam).flip

end IntegrableModule.Carrier

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The value of the factor-wise q-Shapovalov form on pure tensors:
`⟨⨂ x_m, ⨂ y_m⟩ = ∏ ⟨x_m, y_m⟩`. -/
theorem piTensorShapovalov_tprod (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
      ∏ m, Carrier.shapovalov C (lam m) (x m) (y m) :=
  (existsUnique_piTensorShapovalov C lam).choose_spec.1 x y

/-- The factor-wise q-Shapovalov form with its variables exchanged is `(x, y) ↦ ⟨y, x⟩`. -/
theorem piTensorShapovalovFlip_eq_flip
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x y = Carrier.piTensorShapovalov C lam y x :=
  rfl

/-- The value of the factor-wise q-Shapovalov form with its variables exchanged on pure tensors:
`(⨂ x_m, ⨂ y_m) ↦ ∏ ⟨y_m, x_m⟩`. -/
theorem piTensorShapovalovFlip_tprod (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
      ∏ m, Carrier.shapovalov C (lam m) (y m) (x m) :=
  piTensorShapovalov_tprod C lam y x

/-- A form, antilinear in the first variable and linear in the second, with the values
`∏ ⟨x_m, y_m⟩` on pure tensors is the factor-wise q-Shapovalov form. -/
theorem eq_piTensorShapovalov
    {B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h : ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
      B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
        ∏ m, Carrier.shapovalov C (lam m) (x m) (y m)) : B = Carrier.piTensorShapovalov C lam :=
  piTensor_sesquilinear_ext' C lam fun x y => by rw [h, piTensorShapovalov_tprod]

/-- A form with the values of the factor-wise q-Shapovalov form on pure tensors is the
factor-wise q-Shapovalov form. -/
theorem eq_piTensorShapovalovFlip
    {B : (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar] RatFunc ℚ}
    (h : ∀ x y : ∀ m, IntegrableModule.RootForm C (lam m),
      B (⨂ₜ[RatFunc ℚ] m, x m) (⨂ₜ[RatFunc ℚ] m, y m) =
        ∏ m, Carrier.shapovalov C (lam m) (y m) (x m)) : B = Carrier.piTensorShapovalovFlip C lam :=
  piTensor_sesquilinear_ext C lam fun x y => by rw [h, piTensorShapovalovFlip_tprod]

/-- The factor-wise q-Shapovalov form is `⟨x, y⟩ = (x, bar y)`, for the product of the
polarizations and the tensor product of the bar involutions of the factors. -/
theorem piTensorShapovalovFlip_apply (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam
    m)) :
    Carrier.piTensorShapovalovFlip C lam x y = piTensorPolarization C lam x (piTensorBar C lam y) :=
        by
  rw [← eq_piTensorShapovalovFlip C lam (piTensorPolarizationBar_tprod C lam)]
  rfl

/-- The factor-wise q-Shapovalov form is linear in the first variable. -/
theorem piTensorShapovalovFlip_smul_left (a : RatFunc ℚ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam (a • x) y = a * Carrier.piTensorShapovalovFlip C lam x y :=
        by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The factor-wise q-Shapovalov form is antilinear in the second variable. -/
theorem piTensorShapovalovFlip_smul_right (a : RatFunc ℚ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x (a • y) = ratFuncBar a * Carrier.piTensorShapovalovFlip C
        lam x y := by
  rw [LinearMap.map_smulₛₗ, smul_eq_mul]

/-- The factor-wise q-Shapovalov form takes the value `1` on the tensor product of the highest
weight vectors. -/
theorem piTensorShapovalovFlip_vector :
    Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, vector C (lam m))
      (⨂ₜ[RatFunc ℚ] m, vector C (lam m)) = 1 := by
  rw [piTensorShapovalovFlip_tprod]
  exact Finset.prod_eq_one fun m _ => shapovalov_vector C (lam m)

/-- An operator `A` on the `k`-th factor with adjoint `A'` for the q-Shapovalov form of that
factor: on pure tensors, `A` on the `k`-th factor of the second variable of the factor-wise form
is `A'` on the `k`-th factor of the first variable. -/
theorem piTensorShapovalovFlip_update (k : Fin l)
    (A A' : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam k)))
    (hA : ∀ u w, Carrier.shapovalov C (lam k) (A u) w = Carrier.shapovalov C (lam k) u (A' w))
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k (A (y k)) m) =
      Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, Function.update x k (A' (x k)) m)
        (⨂ₜ[RatFunc ℚ] m, y m) := by
  rw [piTensorShapovalovFlip_tprod, piTensorShapovalovFlip_tprod]
  refine Finset.prod_congr rfl fun m _ => ?_
  by_cases hm : m = k
  · subst hm
    rw [Function.update_self, Function.update_self, hA]
  · rw [Function.update_of_ne hm, Function.update_of_ne hm]

/-- A family of operators `A m` on the factors, with adjoints `A' m` for the q-Shapovalov forms
of the factors: the tensor product of the `A m` in the second variable of the factor-wise form
is the tensor product of the `A' m` in the first variable, `⟨x, (⨂ A) y⟩ = ⟨(⨂ A') x, y⟩`. -/
theorem piTensorShapovalovFlip_map
    (A A' : ∀ m, Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))
    (hA : ∀ m u w, Carrier.shapovalov C (lam m) (A m u) w = Carrier.shapovalov C (lam m) u (A' m w))
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x (PiTensorProduct.map A y) =
      Carrier.piTensorShapovalovFlip C lam (PiTensorProduct.map A' x) y := by
  have h : (Carrier.piTensorShapovalovFlip C lam).compl₂ (PiTensorProduct.map A) =
      (Carrier.piTensorShapovalovFlip C lam) ∘ₗ (PiTensorProduct.map A') := by
    refine piTensor_sesquilinear_ext C lam fun x y => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod, piTensorShapovalovFlip_tprod, piTensorShapovalovFlip_tprod]
    exact Finset.prod_congr rfl fun m _ => hA m (y m) (x m)
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- An operator `A` on the `k`-th factor with adjoint `A'` for the q-Shapovalov form of that
factor: `⟨x, (1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1) y⟩ = ⟨(1 ⊗ ⋯ ⊗ A' ⊗ ⋯ ⊗ 1) x, y⟩` for the factor-wise
form. -/
theorem piTensorShapovalovFlip_map_update (k : Fin l)
    (A A' : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam k)))
    (hA : ∀ u w, Carrier.shapovalov C (lam k) (A u) w = Carrier.shapovalov C (lam k) u (A' w))
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) k A) y) =
      Carrier.piTensorShapovalovFlip C lam
        (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) k A') x) y := by
  refine piTensorShapovalovFlip_map C lam _ _ (fun m u w => ?_) x y
  by_cases hm : m = k
  · subst hm
    rw [Function.update_self, Function.update_self, hA]
  · rw [Function.update_of_ne hm, Function.update_of_ne hm]
    rfl

/-- A tensor product of operators `A m'` whose adjoints for the q-Shapovalov forms of the
factors are `G m' ∘ B m'`, up to the scalar `c` on the factor `m`:
`⟨x, (⨂ A) y⟩ = ⟨c • (⨂ G) (⨂ B) x, y⟩` for the factor-wise form. -/
theorem piTensorShapovalovFlip_map_comp (c : RatFunc ℚ) (m : Fin l)
    (A G B : ∀ m', Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m')))
    (hA : ∀ m' u w, Carrier.shapovalov C (lam m') (A m' u) w =
      Carrier.shapovalov C (lam m') u ((if m' = m then c else 1) • G m' (B m' w)))
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x (PiTensorProduct.map A y) =
      Carrier.piTensorShapovalovFlip C lam (c • PiTensorProduct.map G (PiTensorProduct.map B x)) y
          := by
  rw [piTensorShapovalovFlip_map C lam A (fun m' => (if m' = m then c else 1) • (G m' ∘ₗ B m'))
    (fun m' u w => hA m' u w) x y, PiTensorProduct.map_smul_family,
    Finset.prod_ite_eq' Finset.univ m, if_pos (Finset.mem_univ m), PiTensorProduct.map_comp]
  rfl

/-- `⟨x, (K_i ⊗ ⋯ ⊗ K_i) y⟩ = ⟨(K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹) x, y⟩` for the factor-wise form. -/
theorem piTensorShapovalovFlip_map_opK (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam x (PiTensorProduct.map (fun m => opK C (lam m) i) y) =
      Carrier.piTensorShapovalovFlip C lam (PiTensorProduct.map (fun m => opKInv C (lam m) i) x) y
          :=
  piTensorShapovalovFlip_map C lam _ _ (fun m u w => shapovalov_opK C (lam m) i u w) x y

/-- `F_i` on the `k`-th factor of the second variable is `q_i⁻¹ K_i E_i` on the `k`-th factor of
the first variable. -/
theorem piTensorShapovalovFlip_update_opF (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k (opF C (lam k) i (y k)) m) =
      Carrier.piTensorShapovalovFlip C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k
          (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C (lam k) i (opE C (lam k) i (x k))) m)
        (⨂ₜ[RatFunc ℚ] m, y m) :=
  piTensorShapovalovFlip_update C lam k (opF C (lam k) i)
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C (lam k) i * opE C (lam k) i))
    (fun u w => shapovalov_opF C (lam k) i u w) x y

/-- `E_i` on the `k`-th factor of the second variable is `q_i⁻¹ K_i⁻¹ F_i` on the `k`-th factor
of the first variable. -/
theorem piTensorShapovalovFlip_update_opE (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k (opE C (lam k) i (y k)) m) =
      Carrier.piTensorShapovalovFlip C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k
          (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C (lam k) i (opF C (lam k) i (x k))) m)
        (⨂ₜ[RatFunc ℚ] m, y m) :=
  piTensorShapovalovFlip_update C lam k (opE C (lam k) i)
    (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opKInv C (lam k) i * opF C (lam k) i))
    (fun u w => shapovalov_opE C (lam k) i u w) x y

/-- `K_i` on the `k`-th factor of the second variable is `K_i⁻¹` on the `k`-th factor of the
first variable. -/
theorem piTensorShapovalovFlip_update_opK (k : Fin l) (i : I)
    (x y : ∀ m, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalovFlip C lam (⨂ₜ[RatFunc ℚ] m, x m)
        (⨂ₜ[RatFunc ℚ] m, Function.update y k (opK C (lam k) i (y k)) m) =
      Carrier.piTensorShapovalovFlip C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update x k (opKInv C (lam k) i (x k)) m)
        (⨂ₜ[RatFunc ℚ] m, y m) :=
  piTensorShapovalovFlip_update C lam k (opK C (lam k) i) (opKInv C (lam k) i)
    (fun u w => shapovalov_opK C (lam k) i u w) x y

/-- `⟨F_i v_λ, v_λ⟩ = 0` for the q-Shapovalov form. -/
theorem shapovalov_opF_vector_vector (n : I → ℕ) (i : I) :
    Carrier.shapovalov C n (opF C n i (vector C n)) (vector C n) = 0 := by
  rw [shapovalov_opF, opE_vector, map_zero, smul_zero, map_zero]

/-- The value of the factor-wise form at `F_i` applied to the `k`-th factor of the tensor product
of the highest weight vectors: `1 + q_i² + ⋯ + q_i^(2 (lam k i - 1))`. -/
theorem piTensorShapovalovFlip_update_opF_vector (k : Fin l) (i : I) :
    Carrier.piTensorShapovalovFlip C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector C (lam m)) k
          (opF C (lam k) i (vector C (lam k))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector C (lam m)) k
          (opF C (lam k) i (vector C (lam k))) m) =
      ∑ j ∈ Finset.range (lam k i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * j) := by
  rw [piTensorShapovalovFlip_tprod, Finset.prod_eq_single k, Function.update_self,
    shapovalov_opF_vector]
  · intro m _ hm
    rw [Function.update_of_ne hm, shapovalov_vector]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The vectors obtained from the tensor product of the highest weight vectors by `F_i` on the
`k`-th factor and by `F_j` on another factor are orthogonal for the factor-wise form. -/
theorem piTensorShapovalovFlip_update_opF_vector_of_ne {k k' : Fin l} (h : k ≠ k') (i j : I) :
    Carrier.piTensorShapovalovFlip C lam
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector C (lam m)) k
          (opF C (lam k) i (vector C (lam k))) m)
        (⨂ₜ[RatFunc ℚ] m, Function.update (fun m => vector C (lam m)) k'
          (opF C (lam k') j (vector C (lam k'))) m) = 0 := by
  rw [piTensorShapovalovFlip_tprod]
  refine Finset.prod_eq_zero (Finset.mem_univ k') ?_
  rw [Function.update_self, Function.update_of_ne h.symm, shapovalov_opF_vector_vector]

/-- The factor-wise form on `l + 1` factors is the product of the factor-wise form on the first
`l` factors and the q-Shapovalov form of the last factor with its arguments exchanged:
`⟨x ⊗ a, y ⊗ b⟩ = ⟨x, y⟩ ⟨b, a⟩`. -/
theorem piTensorShapovalovFlip_snocTensor {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (a b : IntegrableModule.RootForm C (lam (Fin.last l))) :
    Carrier.piTensorShapovalovFlip C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x a)
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y b) =
      Carrier.piTensorShapovalovFlip C (fun m : Fin l => lam m.castSucc) x y *
        Carrier.shapovalov C (lam (Fin.last l)) b a := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c' y =>
      simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]
      rw [PiTensorProduct.snocTensor_tprod, PiTensorProduct.snocTensor_tprod,
        piTensorShapovalovFlip_tprod, piTensorShapovalovFlip_tprod, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    | add y y' hy hy' =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, hy, hy', add_mul]
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, hx, hx', add_mul]

end IntegrableModule.RootForm

end QuantumGroup
