import Canon.Models.QuantumSl2H.Header

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2.CMul

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

variable {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N] [Module ℚ⟦X⟧ N]

theorem map_of (f : M →ₗ[ℚ⟦X⟧] N) (a : M) :
    CompletedTensorProduct.map f (ιc M a) = ιc N (f a) :=
  AdicCompletion.map_of _ f a

theorem tensor_of_tmul_of (a : M) (b : N) :
    tensor M N (ιc M a ⊗ₜ ιc N b) = ιc _ (a ⊗ₜ b) := by
  simp only [tensor, extend, tensorRight, tensorLeft, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_of, LinearEquiv.coe_coe,
    AdicCompletion.ofLinearEquiv_symm_of, TensorProduct.comm_tmul, mk_apply, LinearMap.flip_apply]

variable {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A]

theorem completedMul_of (a b : A) : completedMul A (ιc A a) (ιc A b) = ιc A (a * b) := by
  simp only [completedMul, TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply,
    tensor_of_tmul_of, map_of, LinearMap.mul'_apply]

theorem map_pow_smul_top_le {P Q : Type*} [AddCommGroup P] [Module ℚ⟦X⟧ P] [AddCommGroup Q]
    [Module ℚ⟦X⟧ Q] (f : P →ₗ[ℚ⟦X⟧] Q) (n : ℕ) {x : P}
    (hx : x ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ P)) : f x ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ Q) := by
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun a b ha hb => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]; exact add_mem ha hb

theorem eval_eq_iff_sub_mem {P : Type*} [AddCommGroup P] [Module ℚ⟦X⟧ P] (n : ℕ)
    (x y : AdicCompletion 𝔥 P) : AdicCompletion.eval 𝔥 P n x = AdicCompletion.eval 𝔥 P n y ↔
      x - y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ (AdicCompletion 𝔥 P)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
    map_sub, sub_eq_zero]

/-- Modulo `hⁿ`, `completedMul x y` only depends on `x` and `y` modulo `hⁿ`. -/
theorem eval_completedMul (n : ℕ) {x y : AdicCompletion 𝔥 A} {a b : A}
    (hx : AdicCompletion.eval 𝔥 A n x = AdicCompletion.eval 𝔥 A n (ιc A a))
    (hy : AdicCompletion.eval 𝔥 A n y = AdicCompletion.eval 𝔥 A n (ιc A b)) :
    AdicCompletion.eval 𝔥 A n (completedMul A x y) = AdicCompletion.eval 𝔥 A n (ιc A (a * b)) := by
  rw [eval_eq_iff_sub_mem] at hx hy ⊢
  have e : completedMul A x y - ιc A (a * b) =
      completedMul A (x - ιc A a) y + completedMul A (ιc A a) (y - ιc A b) := by
    rw [← completedMul_of, map_sub, LinearMap.sub_apply, map_sub]; abel
  rw [e]
  exact add_mem (map_pow_smul_top_le ((completedMul A).flip y) n hx)
    (map_pow_smul_top_le (completedMul A (ιc A a)) n hy)

/-- `eval n (mk s) = eval n (ι (s n))`. -/
theorem eval_mk (n : ℕ) (s : AdicCompletion.AdicCauchySequence 𝔥 A) :
    AdicCompletion.eval 𝔥 A n (AdicCompletion.mk 𝔥 A s) = AdicCompletion.eval 𝔥 A n (ιc A (s n)) :=
  by rw [AdicCompletion.eval_of]; rfl

theorem eval_of_eq_of_sub_mem (n : ℕ) {a b : A} (h : a - b ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) :
    AdicCompletion.eval 𝔥 A n (ιc A a) = AdicCompletion.eval 𝔥 A n (ιc A b) := by
  rw [AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact h

end UhSl2.CMul
