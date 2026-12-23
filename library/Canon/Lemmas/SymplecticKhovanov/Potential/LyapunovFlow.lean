/-
Evolutions of fields that are controlled by a Lyapunov function.
-/
import Canon.Lemmas.Analysis.CompleteFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Evolutions controlled by a Lyapunov function

A smooth field `X (t, p, y)` on a finite-dimensional space depends on the time `t` and on parameters
`p`.  A function `ρ ≥ 1` with bounded sublevel sets controls it if along the solutions `ρ` grows at
most like `ρ (1 + log ρ)`; then `ρ` grows at most doubly exponentially, so that solutions exist for
all times.

## Main result

* `SeidelSmith.exists_evolution_of_lyapunov`: the evolution, smooth in all variables.
-/

open Filter Set Topology
open scoped ContDiff

namespace SeidelSmith

/-- If `ρ ≥ 1` and `ρ' ≤ C ρ (1 + log ρ)` in absolute value, then `log (1 + log ρ)` grows at most
linearly. -/
theorem log_one_add_log_le {ρ ρ' : ℝ → ℝ} {C T : ℝ} (h1 : ∀ t, 1 ≤ ρ t)
    (hd : ∀ t, HasDerivAt ρ (ρ' t) t)
    (hC : ∀ t, |t| ≤ T → |ρ' t| ≤ C * ρ t * (1 + Real.log (ρ t))) {t : ℝ} (ht : |t| ≤ T) :
    Real.log (1 + Real.log (ρ t)) ≤ Real.log (1 + Real.log (ρ 0)) + C * T := by
  have hl : ∀ s, 0 < 1 + Real.log (ρ s) := fun s => by linarith [Real.log_nonneg (h1 s)]
  have hp : ∀ s, 0 < ρ s := fun s => one_pos.trans_le (h1 s)
  have hd' : ∀ s, HasDerivAt (fun s => Real.log (1 + Real.log (ρ s)))
      (ρ' s / ρ s / (1 + Real.log (ρ s))) s := fun s =>
    (((hd s).log (hp s).ne').const_add 1).log (hl s).ne'
  have hb : ∀ s ∈ Icc (-T) T, ‖ρ' s / ρ s / (1 + Real.log (ρ s))‖ ≤ C := fun s hs => by
    rw [div_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (hp s) (hl s)), div_le_iff₀ (mul_pos (hp s) (hl s)), ← mul_assoc]
    exact hC s (abs_le.2 hs)
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd' s).hasDerivWithinAt) hb (x := 0) (y := t) ⟨by linarith, hT⟩ (abs_le.1 ht)
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hb 0 ⟨by linarith, hT⟩)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith [le_abs_self (Real.log (1 + Real.log (ρ t)) - Real.log (1 + Real.log (ρ 0))),
    mul_le_mul_of_nonneg_left ht h0]

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Evolution controlled by a Lyapunov function.**  Let `X` be a smooth field that depends on the
time and on parameters, and `ρ ≥ 1` a function such that, for bounded times and each parameter, `ρ`
has bounded sublevel sets and its derivative along the field is at most a multiple of
`ρ (1 + log ρ)`.  Then the field carries each point from every time to every other one, smoothly in
all variables. -/
theorem exists_evolution_of_lyapunov {X : ℝ × P × E → E} (hX : ContDiff ℝ ∞ X)
    {ρ : ℝ × P × E → ℝ} (hρ : Differentiable ℝ ρ) (h1 : ∀ q, 1 ≤ ρ q)
    (hb : ∀ p (T a : ℝ), Bornology.IsBounded {y | ∃ t, |t| ≤ T ∧ ρ (t, p, y) ≤ a})
    (hC : ∀ p (T : ℝ), ∃ C, ∀ t y, |t| ≤ T → |fderiv ℝ ρ (t, p, y) (1, 0, X (t, p, y))| ≤
      C * ρ (t, p, y) * (1 + Real.log (ρ (t, p, y)))) :
    ∃ φ : ℝ → ℝ → P → E → E,
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × P × E => φ q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ s p y, φ s s p y = y) ∧
      (∀ s t p y, HasDerivAt (fun r => φ s r p y) (X (t, p, φ s t p y)) t) ∧
      ∀ s t u p y, φ t u p (φ s t p y) = φ s u p y := by
  let V : ℝ × P × E → ℝ × P × E := fun q => (1, 0, X q)
  have hV : ContDiff ℝ ∞ V := contDiff_const.prodMk (contDiff_const.prodMk hX)
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘa⟩ := SmoothFlow.exists_contDiff_flow_of_forall_solution hV
    fun ⟨t₀, p, y⟩ => SmoothFlow.exists_solution_of_bounded hV _ fun T => by
      obtain ⟨C, hC⟩ := hC p (|t₀| + T)
      set L := Real.log (1 + Real.log (ρ (t₀, p, y))) + C * T
      obtain ⟨R, hR⟩ := (hb p (|t₀| + T) (Real.exp (Real.exp L))).exists_norm_le
      refine ⟨max (|t₀| + T) (max ‖p‖ R), fun χ γ hχ h0 hγ t ht => ?_⟩
      have e1 : ∀ s, |s| ≤ T → |(γ s).1| ≤ |t₀| + T := fun s hs => by
        have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
          (f := fun s => (γ s).1) (fun r _ => ((hγ r).hasFDerivAt.fst).hasDerivAt.hasDerivWithinAt)
          (fun r _ => by
            simpa [V, abs_of_nonneg (hχ (γ r)).1] using (hχ (γ r)).2) (x := 0) (y := s)
            (abs_le.1 (by rw [abs_zero]; exact (abs_nonneg s).trans hs)) (abs_le.1 hs)
        rw [one_mul, h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
        linarith [abs_sub_abs_le_abs_sub (γ s).1 t₀]
      have e2 : ∀ s, (γ s).2.1 = p := fun s => by
        have hd : ∀ r, HasDerivAt (fun r => (γ r).2.1) 0 r := fun r =>
          ((hγ r).hasFDerivAt.snd.fst).hasDerivAt.congr_deriv (by simp [V])
        have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
          (fun r => (hd r).deriv) s 0
        rwa [h0] at h
      have e3 : ∀ s, γ s = ((γ s).1, p, (γ s).2.2) := fun s => by rw [← e2 s]
      have h2 := log_one_add_log_le (ρ := fun s => ρ (γ s)) (C := C) (T := T) (fun s => h1 _)
        (fun s => (hρ (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)) (fun s hs => by
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hχ _).1]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hχ _).2).trans ?_
          have h := hC (γ s).1 (γ s).2.2 (e1 s hs)
          rwa [← e3] at h) ht
      rw [h0] at h2
      have h3 : ρ (γ t) ≤ Real.exp (Real.exp L) := by
        have hp := one_pos.trans_le (h1 (γ t))
        rw [← Real.log_le_iff_le_exp hp]
        have hl : 0 < 1 + Real.log (ρ (γ t)) := by linarith [Real.log_nonneg (h1 (γ t))]
        linarith [(Real.log_le_iff_le_exp hl).1 h2]
      rw [e3]
      exact max_le_max (e1 t ht) (max_le_max le_rfl (hR _ ⟨(γ t).1, e1 t ht, by rwa [← e3]⟩))
  have hΘ1 : ∀ r s p y, Θ r (s, p, y) = (s + r, p, (Θ r (s, p, y)).2.2) := fun r s p y => by
    have hd : ∀ r, HasDerivAt (fun r => ((Θ r (s, p, y)).1 - r, (Θ r (s, p, y)).2.1)) 0 r :=
      fun r => ((((hΘd r _).hasFDerivAt.fst).hasDerivAt.sub (hasDerivAt_id r)).prodMk
        ((hΘd r _).hasFDerivAt.snd.fst).hasDerivAt).congr_deriv (by simp [V])
    have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) r 0
    simp only [hΘ0, sub_zero, Prod.mk.injEq] at h
    exact Prod.ext (sub_eq_iff_eq_add.1 h.1) (Prod.ext h.2 rfl)
  refine ⟨fun s t p y => (Θ (t - s) (s, p, y)).2.2, ?_, fun s p y => by simp [hΘ0],
    fun s t p y => ?_, fun s t u p y => ?_⟩
  · exact (hΘ.comp ((contDiff_snd.fst.sub contDiff_fst).prodMk
      (contDiff_fst.prodMk contDiff_snd.snd))).snd.snd
  · have h := ((hΘd (t - s) (s, p, y)).hasFDerivAt.snd.snd).hasDerivAt.comp_sub_const t s
    rw [hΘ1, add_sub_cancel] at h
    exact h.congr_deriv (by simp [V])
  · have h := hΘa (u - t) (t - s) (s, p, y)
    rw [hΘ1 (t - s), sub_add_sub_cancel, add_sub_cancel] at h
    exact (congrArg (fun q => q.2.2) h).symm

end SeidelSmith
