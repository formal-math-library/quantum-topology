import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
# Interpolation by polynomials and by trigonometric polynomials

The functions `1, t, t²` on the line and the functions `1, cos 2πt, sin 2πt` of period one have
the following property: for every point `t` there is a combination which vanishes to second order
at `t` and at no other point. So the combinations of the products of two of the functions, with
complex coefficients, take prescribed values with prescribed derivatives at one point and vanish
to second order at another one, and they take a prescribed value at one point and vanish at two
others.
-/

open Set Module
open scoped ContDiff Real

noncomputable section

namespace Skein.Interpolation

/-- The functions `1, cos 2πt, sin 2πt` for a loop and the functions `1, t, t²` for an arc. -/
def basic (loop : Bool) (k : Fin 3) (t : ℝ) : ℝ :=
  if loop then ![1, Real.cos (2 * π * t), Real.sin (2 * π * t)] k else ![1, t, t ^ 2] k

/-- Two parameters which are parameters of different points of a loop or of an arc. -/
def Apart (loop : Bool) (s t : ℝ) : Prop := if loop then ∀ m : ℤ, s - t ≠ m else s ≠ t

theorem Apart.symm {loop : Bool} {s t : ℝ} (h : Apart loop s t) : Apart loop t s := by
  cases loop
  · exact Ne.symm h
  · intro m hm
    exact h (-m) (by push_cast; linarith)

theorem apart_add_half (loop : Bool) (s : ℝ) : Apart loop s (s + 1 / 2) := by
  cases loop
  · exact fun h => by norm_num at h
  · intro m hm
    have h : (2 * m : ℝ) = -1 := by linarith
    have h' : 2 * m = -1 := by exact_mod_cast h
    omega

theorem contDiff_basic (loop : Bool) (k : Fin 3) : ContDiff ℝ ∞ (basic loop k) := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * π * t) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * π * t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  cases loop <;> fin_cases k
  exacts [contDiff_const, contDiff_id, contDiff_id.pow 2, contDiff_const, hc, hs]

theorem periodic_basic (k : Fin 3) : Function.Periodic (basic true k) 1 := by
  intro t
  have e : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  fin_cases k
  · rfl
  · show Real.cos (2 * π * (t + 1)) = Real.cos (2 * π * t)
    rw [e, Real.cos_add_two_pi]
  · show Real.sin (2 * π * (t + 1)) = Real.sin (2 * π * t)
    rw [e, Real.sin_add_two_pi]

/-- The derivatives of the three functions. -/
theorem deriv_basic (loop : Bool) (k : Fin 3) (t : ℝ) : deriv (basic loop k) t =
    if loop then ![0, -(Real.sin (2 * π * t) * (2 * π)), Real.cos (2 * π * t) * (2 * π)] k
    else ![0, 1, 2 * t] k := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  cases loop <;> fin_cases k
  · exact deriv_const t _
  · exact deriv_id t
  · show deriv (fun t : ℝ => t ^ 2) t = 2 * t
    simp
  · exact deriv_const t _
  · show deriv (fun t : ℝ => Real.cos (2 * π * t)) t = -(Real.sin (2 * π * t) * (2 * π))
    rw [h.cos.deriv, neg_mul]
  · exact h.sin.deriv

/-- For every point there is a combination of the three functions which vanishes to second order
at this point and at no other point. -/
theorem exists_double_zero (loop : Bool) (t : ℝ) : ∃ τ : Fin 3 → ℝ,
    ∑ k, τ k * basic loop k t = 0 ∧ ∑ k, τ k * deriv (basic loop k) t = 0 ∧
      ∀ s, Apart loop s t → ∑ k, τ k * basic loop k s ≠ 0 := by
  cases loop
  · refine ⟨![t ^ 2, -(2 * t), 1], ?_, ?_, fun s hs => ?_⟩
    · simp [Fin.sum_univ_three, basic]
      ring
    · simp [Fin.sum_univ_three, deriv_basic]
    · have e : ∑ k, (![t ^ 2, -(2 * t), 1] : Fin 3 → ℝ) k * basic false k s = (s - t) ^ 2 := by
        simp [Fin.sum_univ_three, basic]
        ring
      rw [e]
      exact pow_ne_zero 2 (sub_ne_zero.2 hs)
  · have e : ∀ s, ∑ k, (![1, -Real.cos (2 * π * t), -Real.sin (2 * π * t)] : Fin 3 → ℝ) k *
        basic true k s = 1 - Real.cos (2 * π * (s - t)) := fun s => by
      rw [mul_sub, Real.cos_sub]
      simp [Fin.sum_univ_three, basic]
      ring
    refine ⟨![1, -Real.cos (2 * π * t), -Real.sin (2 * π * t)], ?_, ?_, fun s hs h => ?_⟩
    · rw [e, sub_self, mul_zero, Real.cos_zero, sub_self]
    · simp [Fin.sum_univ_three, deriv_basic]
      ring
    · rw [e, sub_eq_zero] at h
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h.symm
      refine hs m ?_
      have h' : 2 * π * (s - t - m) = 0 := by linarith
      linarith [(mul_eq_zero.1 h').resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- For every point there is a combination of the three functions which vanishes at this point
and has derivative one there. -/
theorem exists_simple_zero (loop : Bool) (t : ℝ) : ∃ σ : Fin 3 → ℝ,
    ∑ k, σ k * basic loop k t = 0 ∧ ∑ k, σ k * deriv (basic loop k) t = 1 := by
  cases loop
  · exact ⟨![-t, 1, 0], by simp [Fin.sum_univ_three, basic],
      by simp [Fin.sum_univ_three, deriv_basic]⟩
  · refine ⟨![0, -(Real.sin (2 * π * t) / (2 * π)), Real.cos (2 * π * t) / (2 * π)], ?_, ?_⟩
    · simp [Fin.sum_univ_three, basic]
      ring
    · have h := Real.sin_sq_add_cos_sq (2 * π * t)
      have hπ : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      simp only [Fin.sum_univ_three, deriv_basic, if_true, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      linarith

/-- The products of two of the three functions. -/
def products (loop : Bool) (k : Fin 3 × Fin 3) (t : ℝ) : ℝ := basic loop k.1 t * basic loop k.2 t

theorem contDiff_products (loop : Bool) (k : Fin 3 × Fin 3) : ContDiff ℝ ∞ (products loop k) :=
  (contDiff_basic loop k.1).mul (contDiff_basic loop k.2)

theorem deriv_products (loop : Bool) (k : Fin 3 × Fin 3) (t : ℝ) : deriv (products loop k) t =
    deriv (basic loop k.1) t * basic loop k.2 t + basic loop k.1 t * deriv (basic loop k.2) t :=
  deriv_fun_mul ((contDiff_basic loop k.1).differentiable (by simp) t)
    ((contDiff_basic loop k.2).differentiable (by simp) t)

/-- The combination `∑ k, f k * a k` of real numbers with complex coefficients, as a linear map
of the coefficients. -/
def comb {κ : Type*} [Fintype κ] (f : κ → ℝ) : (κ → ℂ) →L[ℝ] ℂ :=
  ∑ k, f k • ContinuousLinearMap.proj k

theorem comb_apply {κ : Type*} [Fintype κ] (f : κ → ℝ) (a : κ → ℂ) :
    comb f a = ∑ k, (f k : ℂ) * a k := by
  simp [comb]

theorem comb_products (loop : Bool) (t : ℝ) (x y : Fin 3 → ℂ) :
    comb (fun k => products loop k t) (fun k => x k.1 * y k.2) =
      (∑ k, x k * basic loop k t) * ∑ k, y k * basic loop k t := by
  rw [comb_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [products]
  push_cast
  ring

theorem comb_deriv_products (loop : Bool) (t : ℝ) (x y : Fin 3 → ℂ) :
    comb (fun k => deriv (products loop k) t) (fun k => x k.1 * y k.2) =
      (∑ k, x k * (deriv (basic loop k) t : ℝ)) * ∑ k, y k * basic loop k t +
        (∑ k, x k * basic loop k t) * ∑ k, y k * (deriv (basic loop k) t : ℝ) := by
  rw [comb_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_products]
  push_cast
  ring

/-- A value and a derivative at one point, and a double zero at another point. -/
theorem exists_jet {loop : Bool} {s t : ℝ} (h : Apart loop s t) (v w : ℂ) :
    ∃ a : Fin 3 × Fin 3 → ℂ, comb (fun k => products loop k s) a = v ∧
      comb (fun k => deriv (products loop k) s) a = w ∧
      comb (fun k => products loop k t) a = 0 ∧
      comb (fun k => deriv (products loop k) t) a = 0 := by
  obtain ⟨x, hx0, hx1, hx⟩ := exists_double_zero loop t
  obtain ⟨y, hy0, hy1⟩ := exists_simple_zero loop s
  -- the first factor vanishes to second order at `t`, the second has the jet `(α, β)` at `s`
  have e : ∀ f : Fin 3 → ℝ, ∑ k, (x k : ℂ) * f k = ((∑ k, x k * f k : ℝ) : ℂ) :=
    fun f => by push_cast; rfl
  have e' : ∀ (α β : ℂ) (f : Fin 3 → ℝ), ∑ k, ((if k = 0 then α else 0) + β * (y k : ℂ)) * f k =
      α * f 0 + β * ((∑ k, y k * f k : ℝ) : ℂ) := fun α β f => by
    push_cast
    rw [Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have h0 : basic loop 0 s = 1 := by cases loop <;> rfl
  have h1 : deriv (basic loop 0) s = 0 := by rw [deriv_basic]; cases loop <;> rfl
  have hq := Complex.ofReal_ne_zero.2 (hx s h)
  set q : ℂ := ((∑ k, x k * basic loop k s : ℝ) : ℂ)
  set q' : ℂ := ((∑ k, x k * deriv (basic loop k) s : ℝ) : ℂ)
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ,
      z = fun k => (if k = 0 then v / q else 0) + (w - q' * (v / q)) / q * (y k : ℂ) := ⟨_, rfl⟩
  have hz0 : ∑ k, z k * basic loop k s = v / q := by
    rw [hz, e' _ _ fun k => basic loop k s, hy0, h0]
    simp
  have hz1 : ∑ k, z k * (deriv (basic loop k) s : ℝ) = (w - q' * (v / q)) / q := by
    rw [hz, e' _ _ fun k => deriv (basic loop k) s, hy1, h1]
    simp
  refine ⟨fun k => x k.1 * z k.2, ?_, ?_, ?_, ?_⟩
  · rw [comb_products loop s (fun k => x k) z, e, hz0]
    exact mul_div_cancel₀ v hq
  · rw [comb_deriv_products loop s (fun k => x k) z, e, e, hz0, hz1]
    show q' * (v / q) + q * ((w - q' * (v / q)) / q) = w
    rw [mul_div_cancel₀ _ hq]
    ring
  · rw [comb_products loop t (fun k => x k) z, e, hx0]
    simp
  · rw [comb_deriv_products loop t (fun k => x k) z, e, e, hx0, hx1]
    simp

/-- A value at one point, and zeros at two other points. -/
theorem exists_value {loop : Bool} {s t u : ℝ} (ht : Apart loop s t) (hu : Apart loop s u)
    (v : ℂ) : ∃ a : Fin 3 × Fin 3 → ℂ, comb (fun k => products loop k s) a = v ∧
      comb (fun k => products loop k t) a = 0 ∧ comb (fun k => products loop k u) a = 0 := by
  obtain ⟨x, hx0, -, hx⟩ := exists_double_zero loop t
  obtain ⟨y, hy0, -, hy⟩ := exists_double_zero loop u
  have e : ∀ (z : Fin 3 → ℝ) (r : ℝ), ∑ k, (z k : ℂ) * basic loop k r =
      ((∑ k, z k * basic loop k r : ℝ) : ℂ) := fun z r => by push_cast; rfl
  have e' : ∀ (c : ℂ) (r : ℝ), ∑ k, c * (y k : ℂ) * basic loop k r =
      c * ((∑ k, y k * basic loop k r : ℝ) : ℂ) := fun c r => by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hxs := Complex.ofReal_ne_zero.2 (hx s ht)
  have hys := Complex.ofReal_ne_zero.2 (hy s hu)
  refine ⟨fun k => x k.1 * (v / (((∑ k, x k * basic loop k s : ℝ) : ℂ) *
    ((∑ k, y k * basic loop k s : ℝ) : ℂ)) * y k.2), ?_, ?_, ?_⟩
  · rw [comb_products loop s (fun k => x k) (fun k => _ * (y k : ℂ)), e, e']
    field_simp
  · rw [comb_products loop t (fun k => x k) (fun k => _ * (y k : ℂ)), e, hx0]
    simp
  · rw [comb_products loop u (fun k => x k) (fun k => _ * (y k : ℂ)), e', hy0]
    simp

end Skein.Interpolation

end
