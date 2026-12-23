/-
The canonical element of Lusztig's form on a weight space of `f`: lemmas.
-/
import Canon.QuantumGroup.CanonicalElement
import Canon.Lemmas.QuantumGroup.IntegrableModule

/-!
# Lemmas on the canonical element of Lusztig's form

The canonical element `∑ b* ⊗ b` of the weight space `f_ν` is characterised by
`∑ (x, b*) b = x` for `x` in `f_ν` (`lid_map_form_canonicalElement`, `eq_canonicalElement`), and
it lies in the image of `f_ν ⊗ f_ν` (`canonicalElement_mem_range`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Contracting the first factor of the image of `t` in `f ⊗ f` with `x` in `f_ν` by the form
applies the operator of `f_ν` that `t` stands for. -/
theorem lid_map_form_map {ν : I →₀ ℕ} {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν)
    (t : Module.Dual (RatFunc ℚ) (weightSpace C ν) ⊗[RatFunc ℚ] weightSpace C ν) :
    TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id
        (TensorProduct.map
          ((weightSpace C ν).subtype ∘ₗ
            (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).symm.toLinearMap)
          (weightSpace C ν).subtype t)) =
      (dualTensorHom (RatFunc ℚ) (weightSpace C ν) (weightSpace C ν) t ⟨x, hx⟩ :
        LusztigAlgebraB C) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g v =>
    have h := LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := nondegenerate_form_weightSpace C ν) g ⟨x, hx⟩
    rw [LinearMap.domRestrict₁₂_apply] at h
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      dualTensorHom_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
      Submodule.subtype_apply, LinearMap.id_apply, form_symm, h, Submodule.coe_smul]
  | add s t hs ht => simp only [map_add, hs, ht, LinearMap.add_apply, Submodule.coe_add]

/-- The canonical element of `f_ν` contracts with `x` in `f_ν` to `x`:
`∑ (x, b*) b = x`. -/
theorem lid_map_form_canonicalElement {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) :
    TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id (canonicalElement C ν)) = x := by
  rw [canonicalElement, lid_map_form_map C hx]
  simp

/-- The canonical element of `f_ν` lies in the image of `f_ν ⊗ f_ν`. -/
theorem canonicalElement_mem_range (ν : I →₀ ℕ) :
    canonicalElement C ν ∈ LinearMap.range
      (TensorProduct.map (weightSpace C ν).subtype (weightSpace C ν).subtype) := by
  refine ⟨TensorProduct.map
    (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).symm.toLinearMap
    LinearMap.id
    ((dualTensorHomEquiv (RatFunc ℚ) (weightSpace C ν) (weightSpace C ν)).symm LinearMap.id), ?_⟩
  rw [canonicalElement, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]

/-- The canonical element is the only element of the image of `f_ν ⊗ f_ν` that contracts with
every `x` in `f_ν` to `x`. -/
theorem eq_canonicalElement {ν : I →₀ ℕ} {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range
      (TensorProduct.map (weightSpace C ν).subtype (weightSpace C ν).subtype))
    (h : ∀ x ∈ weightSpace C ν, TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C x) LinearMap.id t) = x) :
    t = canonicalElement C ν := by
  obtain ⟨s, rfl⟩ := ht
  have h2 : ((LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).symm.toLinearMap ∘ₗ
      (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).toLinearMap) =
      LinearMap.id := by
    ext y
    simp
  have hmap : TensorProduct.map
      ((weightSpace C ν).subtype ∘ₗ
        (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).symm.toLinearMap)
      (weightSpace C ν).subtype
      (TensorProduct.map
        (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).toLinearMap
        LinearMap.id s) =
      TensorProduct.map (weightSpace C ν).subtype (weightSpace C ν).subtype s := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc, h2,
      LinearMap.comp_id]
  have hid : dualTensorHom (RatFunc ℚ) (weightSpace C ν) (weightSpace C ν)
      (TensorProduct.map
        (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).toLinearMap
        LinearMap.id s) = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have h3 := lid_map_form_map C x.2 (TensorProduct.map
      (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).toLinearMap
      LinearMap.id s)
    rw [hmap, h x x.2] at h3
    exact h3.symm
  rw [canonicalElement, ← hid, ← hmap]
  simp only [dualTensorHomEquiv, LinearEquiv.ofBijective_symm_apply_apply]

/-- The canonical element of `f_0` is `1 ⊗ 1`. -/
theorem canonicalElement_zero :
    canonicalElement C 0 = (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C) := by
  refine (eq_canonicalElement C ⟨⟨1, one_mem_weightSpace C⟩ ⊗ₜ ⟨1, one_mem_weightSpace C⟩, rfl⟩
    fun x hx => ?_).symm
  rw [weightSpace_zero, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [TensorProduct.map_tmul, Submodule.subtype_apply, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, LinearMap.id_apply, map_smul, LinearMap.smul_apply, form_one_one,
    smul_eq_mul, mul_one]

/-- The weight space of `f` of weight `k α_i` is the line through `θ_i ^ k`. -/
theorem weightSpace_single (i : I) (k : ℕ) :
    weightSpace C (Finsupp.single i k) = Submodule.span (RatFunc ℚ) {theta C i ^ k} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, hw, rfl⟩
    rw [LusztigFree.eq_replicate_of_weight_eq_single hw, IntegrableModule.mk_word_replicate]
    exact Submodule.subset_span rfl
  · rintro _ rfl
    exact theta_pow_mem_weightSpace C i k

/-- The canonical element of `f_{α_i}` is `(1 - q_i²) θ_i ⊗ θ_i`. -/
theorem canonicalElement_single (i : I) :
    canonicalElement C (Finsupp.single i 1) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) •
        (theta C i ⊗ₜ[RatFunc ℚ] theta C i) := by
  have hθ : theta C i ∈ weightSpace C (Finsupp.single i 1) := by
    have h := theta_pow_mem_weightSpace C i 1
    rwa [pow_one] at h
  refine (eq_canonicalElement C
    ⟨(1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) • ((⟨theta C i, hθ⟩ :
      weightSpace C (Finsupp.single i 1)) ⊗ₜ[RatFunc ℚ] ⟨theta C i, hθ⟩), ?_⟩ fun x hx => ?_).symm
  · rw [map_smul, TensorProduct.map_tmul]
    rfl
  · rw [weightSpace_single, pow_one, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [map_smul, TensorProduct.map_tmul, map_smul, TensorProduct.lid_tmul, LinearMap.id_apply,
      map_smul, LinearMap.smul_apply, form_theta_theta_self, smul_eq_mul, smul_smul, mul_comm,
      mul_assoc, inv_mul_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i), mul_one]

end LusztigAlgebraB

end QuantumGroup
