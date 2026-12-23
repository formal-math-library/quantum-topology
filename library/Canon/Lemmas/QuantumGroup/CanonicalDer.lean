/-
The twisted derivations of `f` on the canonical elements of Lusztig's form.
-/
import Canon.Lemmas.QuantumGroup.CanonicalElement
import Canon.Lemmas.Crystal.LusztigString

/-!
# The twisted derivations on the canonical elements

Let `Ω_ν = ∑ b ⊗ b*` be the canonical element of the weight space `f_ν` of Lusztig's algebra.
Since `(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))` and `(x θ_i, y) = (1 - q_i²)⁻¹ (x, r_i (y))`, the
twisted derivations on one tensor factor of `Ω_(ν+i)` are multiplications by `θ_i` on the other
factor of `Ω_ν`:

* `(1 ⊗ _i r) Ω_(ν+i) = (1 - q_i²) (θ_i · ⊗ 1) Ω_ν` (`map_id_der_canonicalElement`),
* `(1 ⊗ r_i) Ω_(ν+i) = (1 - q_i²) (· θ_i ⊗ 1) Ω_ν` (`map_id_derRight_canonicalElement`),
* `(_i r ⊗ 1) Ω_(ν+i) = (1 - q_i²) (1 ⊗ θ_i ·) Ω_ν` (`map_der_id_canonicalElement`),
* `(r_i ⊗ 1) Ω_(ν+i) = (1 - q_i²) (1 ⊗ · θ_i) Ω_ν` (`map_derRight_id_canonicalElement`).

These are the identities behind the commutation of the quasi-R-matrix with the generators.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Contracting the first factor of a tensor after applying a map to the second factor is
applying the map to the contraction. -/
theorem lid_map_eq_apply_lid_map {M N N' : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    [AddCommGroup N] [Module (RatFunc ℚ) N] [AddCommGroup N'] [Module (RatFunc ℚ) N']
    (f : M →ₗ[RatFunc ℚ] RatFunc ℚ) (g : N →ₗ[RatFunc ℚ] N') (t : M ⊗[RatFunc ℚ] N) :
    TensorProduct.lid (RatFunc ℚ) N' (TensorProduct.map f g t) =
      g (TensorProduct.lid (RatFunc ℚ) N (TensorProduct.map f LinearMap.id t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, LinearMap.id_apply, map_smul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Contracting the first factor of the image of `t` in `f ⊗ f` with `x` in `f_μ` by the form
applies the map `f_μ → f_ν` that `t` stands for. -/
theorem lid_map_form_map_of_mem {μ ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C μ)
    (t : Module.Dual (RatFunc ℚ) (weightSpace C μ) ⊗[RatFunc ℚ] weightSpace C ν) :
    TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map
          ((weightSpace C μ).subtype ∘ₗ
            (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).symm.toLinearMap)
          (weightSpace C ν).subtype t)) =
      (dualTensorHom (RatFunc ℚ) (weightSpace C μ) (weightSpace C ν) t ⟨x, hx⟩ :
        LusztigAlgebraB C) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g v =>
    have h := LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := nondegenerate_form_weightSpace C μ) g ⟨x, hx⟩
    rw [LinearMap.domRestrict₁₂_apply] at h
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      dualTensorHom_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
      Submodule.subtype_apply, LinearMap.id_apply, form_symm, h, Submodule.coe_smul]
  | add s t hs ht => simp only [map_add, hs, ht, LinearMap.add_apply, Submodule.coe_add]

/-- An element of the image of `f_μ ⊗ f_ν` in `f ⊗ f` that contracts to zero with every `x` in
`f_μ` is zero. -/
theorem eq_zero_of_lid_map_form_eq_zero {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range
      (TensorProduct.map (weightSpace C μ).subtype (weightSpace C ν).subtype))
    (h : ∀ x ∈ weightSpace C μ, TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id t) = 0) :
    t = 0 := by
  obtain ⟨s, rfl⟩ := ht
  have h2 : ((LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).symm.toLinearMap ∘ₗ
      (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).toLinearMap) =
      LinearMap.id := by
    ext y
    simp
  have hmap : TensorProduct.map
      ((weightSpace C μ).subtype ∘ₗ
        (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).symm.toLinearMap)
      (weightSpace C ν).subtype
      (TensorProduct.map
        (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).toLinearMap
        LinearMap.id s) =
      TensorProduct.map (weightSpace C μ).subtype (weightSpace C ν).subtype s := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc, h2,
      LinearMap.comp_id, LinearMap.comp_id]
  have hzero : dualTensorHom (RatFunc ℚ) (weightSpace C μ) (weightSpace C ν)
      (TensorProduct.map
        (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).toLinearMap
        LinearMap.id s) = 0 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h3 := lid_map_form_map_of_mem C x.2 (ν := ν) (TensorProduct.map
      (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).toLinearMap
      LinearMap.id s)
    rw [hmap, h x x.2] at h3
    rw [← h3, LinearMap.zero_apply, Submodule.coe_zero]
  have hs : TensorProduct.map
      (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C μ)).toLinearMap
      LinearMap.id s = 0 := by
    refine (dualTensorHomEquiv (RatFunc ℚ) (weightSpace C μ) (weightSpace C ν)).injective ?_
    rw [map_zero, ← hzero]
    rfl
  rw [← hmap, hs, map_zero]

/-- Two elements of the image of `f_μ ⊗ f_ν` in `f ⊗ f` with the same contractions with all
`x` in `f_μ` are equal. -/
theorem eq_of_lid_map_form_eq {μ ν : I →₀ ℕ}
    {s t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (hs : s ∈ LinearMap.range
      (TensorProduct.map (weightSpace C μ).subtype (weightSpace C ν).subtype))
    (ht : t ∈ LinearMap.range
      (TensorProduct.map (weightSpace C μ).subtype (weightSpace C ν).subtype))
    (h : ∀ x ∈ weightSpace C μ, TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map (form C x) LinearMap.id s) =
      TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map (form C x) LinearMap.id t)) :
    s = t := by
  rw [← sub_eq_zero]
  refine eq_zero_of_lid_map_form_eq_zero C (sub_mem hs ht) fun x hx => ?_
  rw [map_sub, map_sub, h x hx, sub_self]

/-- Maps that respect weight spaces take the image of `f_μ ⊗ f_ν` into the image of
`f_μ' ⊗ f_ν'`. -/
theorem map_mem_range_map_subtype {μ ν μ' ν' : I →₀ ℕ}
    (f g : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C)
    (hf : ∀ x ∈ weightSpace C μ, f x ∈ weightSpace C μ')
    (hg : ∀ x ∈ weightSpace C ν, g x ∈ weightSpace C ν')
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range
      (TensorProduct.map (weightSpace C μ).subtype (weightSpace C ν).subtype)) :
    TensorProduct.map f g t ∈ LinearMap.range
      (TensorProduct.map (weightSpace C μ').subtype (weightSpace C ν').subtype) := by
  obtain ⟨s, rfl⟩ := ht
  refine ⟨TensorProduct.map (f.restrict hf) (g.restrict hg) s, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, LinearMap.subtype_comp_restrict, LinearMap.subtype_comp_restrict]
  rfl

/-- The functional `y ↦ (x, θ_i y)` is `(1 - q_i²)⁻¹ (_i r (x), y)`. -/
theorem form_comp_mulLeft_theta (i : I) (x : LusztigAlgebraB C) :
    form C x ∘ₗ LinearMap.mulLeft (RatFunc ℚ) (theta C i) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • form C (der C i x) := by
  ext y
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, form_symm, form_theta_mul, form_symm,
    LinearMap.smul_apply, smul_eq_mul]

/-- The functional `y ↦ (x, y θ_i)` is `(1 - q_i²)⁻¹ (r_i (x), y)`. -/
theorem form_comp_mulRight_theta (i : I) (x : LusztigAlgebraB C) :
    form C x ∘ₗ LinearMap.mulRight (RatFunc ℚ) (theta C i) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • form C (derRight C i x) := by
  ext y
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, form_symm, form_mul_theta, form_symm,
    LinearMap.smul_apply, smul_eq_mul]

/-- The functional `y ↦ (x, _i r (y))` is `(1 - q_i²) (θ_i x, y)`. -/
theorem form_comp_der (i : I) (x : LusztigAlgebraB C) :
    form C x ∘ₗ der C i =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • form C (theta C i * x) := by
  ext y
  rw [LinearMap.comp_apply, LinearMap.smul_apply, form_theta_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i), one_mul]

/-- The functional `y ↦ (x, r_i (y))` is `(1 - q_i²) (x θ_i, y)`. -/
theorem form_comp_derRight (i : I) (x : LusztigAlgebraB C) :
    form C x ∘ₗ derRight C i =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • form C (x * theta C i) := by
  ext y
  rw [LinearMap.comp_apply, LinearMap.smul_apply, form_mul_theta, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i), one_mul]

/-- Right multiplication by `θ_i` maps `f_ν` into `f_(ν+i)`. -/
theorem mul_theta_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : x * theta C i ∈ weightSpace C (ν + Finsupp.single i 1) :=
  mul_mem_weightSpace C hx (theta_mem_weightSpace C i)

/-- `(1 ⊗ _i r) Ω_(ν+i) = (1 - q_i²) (θ_i · ⊗ 1) Ω_ν`. -/
theorem map_id_der_canonicalElement (i : I) (ν : I →₀ ℕ) :
    TensorProduct.map LinearMap.id (der C i) (canonicalElement C (ν + Finsupp.single i 1)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) LinearMap.id
          (canonicalElement C ν) := by
  refine eq_of_lid_map_form_eq C (μ := ν + Finsupp.single i 1) (ν := ν)
    (map_mem_range_map_subtype C _ _ (fun x hx => hx) (fun x hx => der_mem_weightSpace C i hx)
      (canonicalElement_mem_range C _))
    (Submodule.smul_mem _ _ (map_mem_range_map_subtype C _ _
      (fun x hx => theta_mul_mem_weightSpace C i hx) (fun x hx => hx)
      (canonicalElement_mem_range C _))) fun x hx => ?_
  have hL : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map LinearMap.id (der C i)
          (canonicalElement C (ν + Finsupp.single i 1)))) = der C i x := by
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, lid_map_eq_apply_lid_map,
      lid_map_form_canonicalElement C hx]
  have hR : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (theta C i)) LinearMap.id
          (canonicalElement C ν))) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • der C i x := by
    rw [TensorProduct.map_map, LinearMap.id_comp, form_comp_mulLeft_theta,
      TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul,
      lid_map_form_canonicalElement C (der_mem_weightSpace C i hx)]
  rw [hL, map_smul, map_smul, hR, smul_smul,
    mul_inv_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i), one_smul]

/-- `(1 ⊗ r_i) Ω_(ν+i) = (1 - q_i²) (· θ_i ⊗ 1) Ω_ν`. -/
theorem map_id_derRight_canonicalElement (i : I) (ν : I →₀ ℕ) :
    TensorProduct.map LinearMap.id (derRight C i)
        (canonicalElement C (ν + Finsupp.single i 1)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        TensorProduct.map (LinearMap.mulRight (RatFunc ℚ) (theta C i)) LinearMap.id
          (canonicalElement C ν) := by
  refine eq_of_lid_map_form_eq C (μ := ν + Finsupp.single i 1) (ν := ν)
    (map_mem_range_map_subtype C _ _ (fun x hx => hx)
      (fun x hx => derRight_mem_weightSpace C i hx) (canonicalElement_mem_range C _))
    (Submodule.smul_mem _ _ (map_mem_range_map_subtype C _ _
      (fun x hx => mul_theta_mem_weightSpace C i hx) (fun x hx => hx)
      (canonicalElement_mem_range C _))) fun x hx => ?_
  have hL : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map LinearMap.id (derRight C i)
          (canonicalElement C (ν + Finsupp.single i 1)))) = derRight C i x := by
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, lid_map_eq_apply_lid_map,
      lid_map_form_canonicalElement C hx]
  have hR : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map (LinearMap.mulRight (RatFunc ℚ) (theta C i)) LinearMap.id
          (canonicalElement C ν))) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • derRight C i x := by
    rw [TensorProduct.map_map, LinearMap.id_comp, form_comp_mulRight_theta,
      TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul,
      lid_map_form_canonicalElement C (derRight_mem_weightSpace C i hx)]
  rw [hL, map_smul, map_smul, hR, smul_smul,
    mul_inv_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i), one_smul]

/-- `(_i r ⊗ 1) Ω_(ν+i) = (1 - q_i²) (1 ⊗ θ_i ·) Ω_ν`. -/
theorem map_der_id_canonicalElement (i : I) (ν : I →₀ ℕ) :
    TensorProduct.map (der C i) LinearMap.id (canonicalElement C (ν + Finsupp.single i 1)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        TensorProduct.map LinearMap.id (LinearMap.mulLeft (RatFunc ℚ) (theta C i))
          (canonicalElement C ν) := by
  refine eq_of_lid_map_form_eq C (μ := ν) (ν := ν + Finsupp.single i 1)
    (map_mem_range_map_subtype C _ _ (fun x hx => der_mem_weightSpace C i hx) (fun x hx => hx)
      (canonicalElement_mem_range C _))
    (Submodule.smul_mem _ _ (map_mem_range_map_subtype C _ _ (fun x hx => hx)
      (fun x hx => theta_mul_mem_weightSpace C i hx) (canonicalElement_mem_range C _)))
    fun x hx => ?_
  have hL : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map (der C i) LinearMap.id
          (canonicalElement C (ν + Finsupp.single i 1)))) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • (theta C i * x) := by
    rw [TensorProduct.map_map, LinearMap.id_comp, form_comp_der, TensorProduct.map_smul_left,
      LinearMap.smul_apply, map_smul,
      lid_map_form_canonicalElement C (theta_mul_mem_weightSpace C i hx)]
  have hR : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map LinearMap.id (LinearMap.mulLeft (RatFunc ℚ) (theta C i))
          (canonicalElement C ν))) = theta C i * x := by
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, lid_map_eq_apply_lid_map,
      lid_map_form_canonicalElement C hx, LinearMap.mulLeft_apply]
  rw [hL, map_smul, map_smul, hR]

/-- `(r_i ⊗ 1) Ω_(ν+i) = (1 - q_i²) (1 ⊗ · θ_i) Ω_ν`. -/
theorem map_derRight_id_canonicalElement (i : I) (ν : I →₀ ℕ) :
    TensorProduct.map (derRight C i) LinearMap.id
        (canonicalElement C (ν + Finsupp.single i 1)) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        TensorProduct.map LinearMap.id (LinearMap.mulRight (RatFunc ℚ) (theta C i))
          (canonicalElement C ν) := by
  refine eq_of_lid_map_form_eq C (μ := ν) (ν := ν + Finsupp.single i 1)
    (map_mem_range_map_subtype C _ _ (fun x hx => derRight_mem_weightSpace C i hx)
      (fun x hx => hx) (canonicalElement_mem_range C _))
    (Submodule.smul_mem _ _ (map_mem_range_map_subtype C _ _ (fun x hx => hx)
      (fun x hx => mul_theta_mem_weightSpace C i hx) (canonicalElement_mem_range C _)))
    fun x hx => ?_
  have hL : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map (derRight C i) LinearMap.id
          (canonicalElement C (ν + Finsupp.single i 1)))) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • (x * theta C i) := by
    rw [TensorProduct.map_map, LinearMap.id_comp, form_comp_derRight,
      TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul,
      lid_map_form_canonicalElement C (mul_theta_mem_weightSpace C i hx)]
  have hR : TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map LinearMap.id (LinearMap.mulRight (RatFunc ℚ) (theta C i))
          (canonicalElement C ν))) = x * theta C i := by
    rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, lid_map_eq_apply_lid_map,
      lid_map_form_canonicalElement C hx, LinearMap.mulRight_apply]
  rw [hL, map_smul, map_smul, hR]

/-- `(1 ⊗ _i r) Ω_ν = 0` when `α_i` does not occur in `ν`. -/
theorem map_id_der_canonicalElement_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    TensorProduct.map LinearMap.id (der C i) (canonicalElement C ν) = 0 := by
  obtain ⟨s, hs⟩ := canonicalElement_mem_range C ν
  have h0 : der C i ∘ₗ (weightSpace C ν).subtype = 0 :=
    LinearMap.ext fun x => der_eq_zero_of_mem_weightSpace C i x.2 hν
  rw [← hs, TensorProduct.map_map, h0, TensorProduct.map_zero_right, LinearMap.zero_apply]

/-- `(1 ⊗ r_i) Ω_ν = 0` when `α_i` does not occur in `ν`. -/
theorem map_id_derRight_canonicalElement_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    TensorProduct.map LinearMap.id (derRight C i) (canonicalElement C ν) = 0 := by
  obtain ⟨s, hs⟩ := canonicalElement_mem_range C ν
  have h0 : derRight C i ∘ₗ (weightSpace C ν).subtype = 0 :=
    LinearMap.ext fun x => derRight_eq_zero_of_mem_weightSpace C i x.2 hν
  rw [← hs, TensorProduct.map_map, h0, TensorProduct.map_zero_right, LinearMap.zero_apply]

/-- `(_i r ⊗ 1) Ω_ν = 0` when `α_i` does not occur in `ν`. -/
theorem map_der_id_canonicalElement_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    TensorProduct.map (der C i) LinearMap.id (canonicalElement C ν) = 0 := by
  obtain ⟨s, hs⟩ := canonicalElement_mem_range C ν
  have h0 : der C i ∘ₗ (weightSpace C ν).subtype = 0 :=
    LinearMap.ext fun x => der_eq_zero_of_mem_weightSpace C i x.2 hν
  rw [← hs, TensorProduct.map_map, h0, TensorProduct.map_zero_left, LinearMap.zero_apply]

/-- `(r_i ⊗ 1) Ω_ν = 0` when `α_i` does not occur in `ν`. -/
theorem map_derRight_id_canonicalElement_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    TensorProduct.map (derRight C i) LinearMap.id (canonicalElement C ν) = 0 := by
  obtain ⟨s, hs⟩ := canonicalElement_mem_range C ν
  have h0 : derRight C i ∘ₗ (weightSpace C ν).subtype = 0 :=
    LinearMap.ext fun x => derRight_eq_zero_of_mem_weightSpace C i x.2 hν
  rw [← hs, TensorProduct.map_map, h0, TensorProduct.map_zero_left, LinearMap.zero_apply]

end LusztigAlgebraB

end QuantumGroup
