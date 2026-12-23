/-
Values of products in the exterior algebra of the one-forms.
-/
import Canon.Lemmas.Manifold.ChernWeil.FormValue
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Values of products in the exterior algebra of the one-forms

* `ChernWeil.formValue_mul`: the values of a product are those of a wedge product.
* `ChernWeil.twoFormPower`, `ChernWeil.pow_mem_and_formValue_pow`: the powers of a two-form.
-/

open Module Finset

noncomputable section

namespace ChernWeil

variable {𝕂 T : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] [AddCommGroup T] [Module ℝ T] {p q : ℕ}

/-- The value of a product of one-forms is a signed sum over the permutations. -/
theorem formValue_ιMulti_eq_altSum (v : Fin p → T) (φ : Fin p → T →ₗ[ℝ] 𝕂) :
    formValue v (ExteriorAlgebra.ιMulti 𝕂 p φ) =
      Manifold.WedgeAlgebra.altSum (fun u => ∏ i, φ i (u i)) v := by
  rw [formValue_ιMulti, ← Matrix.det_transpose, Matrix.det_apply', Manifold.WedgeAlgebra.altSum]
  rfl

/-- **The value of a product** of an element of degree `p` and one of degree `q`. -/
theorem formValue_mul {a b : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)} (ha : a ∈ ⋀[𝕂]^p (T →ₗ[ℝ] 𝕂))
    (hb : b ∈ ⋀[𝕂]^q (T →ₗ[ℝ] 𝕂)) (v : Fin (p + q) → T) :
    (p.factorial * q.factorial : ℕ) * formValue v (a * b) = Manifold.WedgeAlgebra.altSum
      (fun u => formValue (u ∘ Fin.castAdd q) a * formValue (u ∘ Fin.natAdd p) b) v := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at ha hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨φ, rfl⟩ := ha
      obtain ⟨ψ, rfl⟩ := hb
      simp only [formValue_ιMulti_eq_altSum]
      rw [Manifold.WedgeAlgebra.altSum_altSum_mul_altSum]
      congr 1
      have h : ExteriorAlgebra.ιMulti 𝕂 p φ * ExteriorAlgebra.ιMulti 𝕂 q ψ =
          ExteriorAlgebra.ιMulti 𝕂 (p + q) (Fin.append φ ψ) := by
        rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
          ExteriorAlgebra.ιMulti_apply, ← List.prod_append, ← List.ofFn_fin_append]
        congr 2
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      rw [h, formValue_ιMulti_eq_altSum]
      congr 1
      funext u
      simp [Fin.prod_univ_add]
    | zero => simp [Manifold.WedgeAlgebra.altSum]
    | add b b' _ _ h h' =>
      simp only [mul_add, map_add, h, h', Manifold.WedgeAlgebra.altSum, sum_add_distrib]
    | smul r b _ h =>
      simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm _ r, h,
        Manifold.WedgeAlgebra.altSum, mul_sum]
  | zero => simp [Manifold.WedgeAlgebra.altSum]
  | add a a' _ _ h h' =>
    simp only [add_mul, mul_add, map_add, h, h', Manifold.WedgeAlgebra.altSum, sum_add_distrib]
  | smul r a _ h =>
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, mul_left_comm _ r, h, mul_assoc,
      Manifold.WedgeAlgebra.altSum, mul_sum]

/-- An element of degree `p` has no values on another number of vectors. -/
theorem formValue_eq_zero_of_mem {a : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)}
    (ha : a ∈ ⋀[𝕂]^p (T →ₗ[ℝ] 𝕂)) (h : p ≠ q) (v : Fin q → T) : formValue v a = 0 := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨φ, rfl⟩ := ha
    exact formValue_ιMulti_of_ne h v φ
  | zero => exact map_zero _
  | add a a' _ _ h h' => rw [map_add, h, h', add_zero]
  | smul r a _ h => rw [map_smul, h, smul_zero]

variable {κ : Type*} [Fintype κ]

/-- The element of a bilinear form has degree two. -/
theorem coe_twoFormElement_mem (e : Basis κ ℝ T) (α : T → T → 𝕂) :
    (twoFormElement e α : ExteriorAlgebra 𝕂 (T →ₗ[ℝ] 𝕂)) ∈ ⋀[𝕂]^2 (T →ₗ[ℝ] 𝕂) := by
  rw [twoFormElement, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun pq _ => ?_
  rw [Subalgebra.coe_smul, coe_pair, ← ExteriorAlgebra.ιMulti_span_fixedDegree]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨![coordForm e pq.1, coordForm e pq.2], ?_⟩)
  simp [ExteriorAlgebra.ιMulti_apply]

/-- The values of the element of a bilinear form. -/
theorem formValue_twoFormElement (e : Basis κ ℝ T) (α : T →ₗ[ℝ] T →ₗ[ℝ] 𝕂) (v : Fin 2 → T) :
    formValue v (twoFormElement e fun v w => α v w : CliffordAlgebra.even 0) =
      α (v 0) (v 1) - α (v 1) (v 0) := by
  have hp : ∀ φ ψ : T →ₗ[ℝ] 𝕂, formValue v (pair φ ψ : CliffordAlgebra.even 0) =
      φ (v 0) * ψ (v 1) - φ (v 1) * ψ (v 0) := fun φ ψ => by
    have h : (pair φ ψ : CliffordAlgebra.even 0) = ExteriorAlgebra.ιMulti 𝕂 2 ![φ, ψ] := by
      simp [ExteriorAlgebra.ιMulti_apply, coe_pair]
    rw [h, formValue_ιMulti, Matrix.det_fin_two]
    rfl
  have hα : ∀ v w, α v w = ∑ pq : κ × κ, α (e pq.1) (e pq.2) *
      (coordForm e pq.1 v * coordForm e pq.2 w) := fun v w => by
    conv_lhs => rw [← e.sum_repr v, ← e.sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [coordForm, Algebra.smul_def]
    ring
  rw [twoFormElement, AddSubmonoidClass.coe_finsetSum, map_sum, hα, hα (v 1),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [Subalgebra.coe_smul, map_smul, hp, smul_eq_mul]
  ring

section Power

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior powers of a real two-form. -/
def twoFormPower (w : E [⋀^Fin 2]→L[ℝ] ℝ) : (k : ℕ) → E [⋀^Fin (2 * k)]→L[ℝ] ℝ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | k + 1 => Manifold.wedgeAt (twoFormPower w k) w

/-- **The powers of an element of degree two** that stands for a real two-form. -/
theorem pow_mem_and_formValue_pow {W : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)}
    (hW : W ∈ ⋀[𝕂]^2 (E →ₗ[ℝ] 𝕂)) {w : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ v, formValue v W = algebraMap ℝ 𝕂 (w v)) (k : ℕ) :
    W ^ k ∈ ⋀[𝕂]^(2 * k) (E →ₗ[ℝ] 𝕂) ∧
      ∀ v, formValue v (W ^ k) = algebraMap ℝ 𝕂 (twoFormPower w k v) := by
  induction k with
  | zero =>
    refine ⟨?_, fun v => ?_⟩
    · rw [pow_zero]
      exact SetLike.one_mem_graded (fun i : ℕ => ⋀[𝕂]^i (E →ₗ[ℝ] 𝕂))
    · have h1 : (1 : ExteriorAlgebra 𝕂 (E →ₗ[ℝ] 𝕂)) = ExteriorAlgebra.ιMulti 𝕂 0 ![] := by simp
      have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
      rw [pow_zero, h1]
      exact ((formValue_ιMulti v ![]).trans Matrix.det_isEmpty).trans (map_one _).symm
  | succ k ih =>
    obtain ⟨hk, ih⟩ := ih
    refine ⟨?_, fun v => ?_⟩
    · rw [pow_succ]
      exact SetLike.mul_mem_graded (A := fun i : ℕ => ⋀[𝕂]^i (E →ₗ[ℝ] 𝕂)) hk hW
    · have h0 : ((2 * k).factorial * (2 : ℕ).factorial : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      have h1 := formValue_mul hk hW v
      have h2 : Manifold.WedgeAlgebra.altSum (fun u : Fin (2 * k + 2) → E =>
          formValue (u ∘ Fin.castAdd 2) (W ^ k) * formValue (u ∘ Fin.natAdd (2 * k)) W) v =
            algebraMap ℝ 𝕂 (Manifold.WedgeAlgebra.altSum (fun u : Fin (2 * k + 2) → E =>
              twoFormPower w k (u ∘ Fin.castAdd 2) * w (u ∘ Fin.natAdd (2 * k))) v) := by
        simp only [Manifold.WedgeAlgebra.altSum, ih, h, map_sum, map_mul, map_intCast]
      have h3 := Manifold.WedgeAlgebra.wedgeAt_apply (twoFormPower w k) w v
      rw [h2, ← map_natCast (algebraMap ℝ 𝕂), Nat.cast_mul] at h1
      refine mul_left_cancel₀ ((map_ne_zero (algebraMap ℝ 𝕂)).2 h0) ?_
      rw [pow_succ, h1, twoFormPower, h3, smul_eq_mul, ← map_mul, mul_inv_cancel_left₀ h0]

end Power

end ChernWeil
