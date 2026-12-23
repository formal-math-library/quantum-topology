/-
Logarithms of functions without zeros off the centres of a family of discs.
-/
import Canon.Lemmas.Topology.LogChange
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Logarithms in polar coordinates

A continuous function on a product of two closed discs that has no zeros off the centres of the
second one has a continuous logarithm in the polar coordinates of the second disc.  If it winds once
round zero on one of the circles, the logarithm grows by `2 π i` at each turn.

## Main results

* `Geometry.SimplicialComplex.exists_polarLog`: the logarithm.
-/

noncomputable section

open Set Metric Topology
open scoped Real

namespace Geometry.SimplicialComplex

/-- A function without zeros off the centres has a logarithm in polar coordinates. -/
theorem exists_polarLog {h : ℂ × ℂ → ℂ} {r s₀ : ℝ} (hr : 0 < r) (hs₀ : 0 < s₀)
    (hc : ContinuousOn h (closedBall 0 r ×ˢ closedBall 0 s₀))
    (h0 : ∀ q ∈ closedBall (0 : ℂ) r, ∀ w ∈ closedBall (0 : ℂ) s₀, w ≠ 0 → h (q, w) ≠ 0)
    {s : ℝ} (hs : s ∈ Ioc 0 s₀) (hw : Complex.logChange (fun t : unitInterval =>
      h (0, s * Complex.exp ((2 * π * t : ℝ) * Complex.I))) = 2 * π * Complex.I) :
    ∃ L : ℂ × ℝ × ℝ → ℂ, ContinuousOn L (closedBall 0 r ×ˢ Ioc 0 s₀ ×ˢ univ) ∧
      ∀ q ∈ closedBall (0 : ℂ) r, ∀ σ ∈ Ioc 0 s₀, ∀ u : ℝ,
        Complex.exp (L (q, σ, u)) = h (q, σ * Complex.exp (u * Complex.I)) ∧
          L (q, σ, u + 2 * π) = L (q, σ, u) + 2 * π * Complex.I := by
  -- the function in coordinates without boundary
  let ρ : ℂ → ℂ := fun x => ((r / max r ‖x‖ : ℝ) : ℂ) * x
  let R : ℝ → ℝ := fun m => s₀ * Real.exp (-|m|)
  have hρ : Continuous ρ := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) fun x =>
      (lt_max_of_lt_left hr).ne'
  have hR : Continuous R := by fun_prop
  have hρr : ∀ x, ρ x ∈ closedBall (0 : ℂ) r := fun x => by
    have hm : 0 < max r ‖x‖ := lt_max_of_lt_left hr
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hρid : ∀ x ∈ closedBall (0 : ℂ) r, ρ x = x := fun x hx => by
    have : max r ‖x‖ = r := max_eq_left (mem_closedBall_zero_iff.1 hx)
    simp [ρ, this, hr.ne']
  have hR0 : ∀ m, R m ∈ Ioc 0 s₀ := fun m => ⟨by positivity,
    mul_le_of_le_one_right hs₀.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg m)))⟩
  have hRlog : ∀ σ ∈ Ioc 0 s₀, R (Real.log (s₀ / σ)) = σ := fun σ hσ => by
    have h1 : 1 ≤ s₀ / σ := (one_le_div hσ.1).2 hσ.2
    simp only [R]
    rw [abs_of_nonneg (Real.log_nonneg h1), Real.exp_neg, Real.exp_log (by positivity), inv_div,
      mul_div_cancel₀ _ hs₀.ne']
  have hball : ∀ σ ∈ Ioc 0 s₀, ∀ u : ℝ, (σ : ℂ) * Complex.exp (u * Complex.I) ∈
      closedBall (0 : ℂ) s₀ ∧ (σ : ℂ) * Complex.exp (u * Complex.I) ≠ 0 := fun σ hσ u => by
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.1.ne') (Complex.exp_ne_zero _)⟩
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hσ.1.le]
    exact hσ.2
  let Ψ : ℂ × ℝ × ℝ → ℂ := fun p => h (ρ p.1, R p.2.1 * Complex.exp (p.2.2 * Complex.I))
  have hΨ : Continuous Ψ := by
    refine hc.comp_continuous (by fun_prop) fun p => ⟨hρr _, (hball _ (hR0 _) _).1⟩
  have hΨ0 : ∀ p, Ψ p ≠ 0 := fun p => h0 _ (hρr _) _ (hball _ (hR0 _) _).1 (hball _ (hR0 _) _).2
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (A := ℂ × ℝ × ℝ) ⟨fun p => (⟨Ψ p, hΨ0 p⟩ : {z : ℂ // z ≠ 0}), hΨ.subtype_mk _⟩ 0
    (Complex.log (Ψ 0)) (Subtype.ext (Complex.exp_log (hΨ0 0)))
  have hexp : ∀ p, Complex.exp (L p) = Ψ p := fun p => congrArg Subtype.val (congrFun hL p)
  -- the logarithm grows by the same multiple of `2 π i` at each turn
  let D : ℂ × ℝ × ℝ → ℂ := fun p => L (p.1, p.2.1, p.2.2 + 2 * π) - L p
  have hD : Continuous D := by fun_prop
  have hper : ∀ p : ℂ × ℝ × ℝ, Ψ (p.1, p.2.1, p.2.2 + 2 * π) = Ψ p := fun p => by
    have : Complex.exp ((p.2.2 + 2 * π : ℝ) * Complex.I) = Complex.exp (p.2.2 * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [Ψ, this]
  have hDint : ∀ p, ∃ n : ℤ, D p = n * (2 * π * Complex.I) := fun p => by
    rw [← Complex.exp_eq_one_iff, Complex.exp_sub, hexp, hexp, hper, div_self (hΨ0 p)]
  have hD0 : D (0, Real.log (s₀ / s), 0) = 2 * π * Complex.I := by
    rw [← hw, Complex.logChange_eq (ℓ := fun t : unitInterval =>
      L (0, Real.log (s₀ / s), 2 * π * t)) (by fun_prop) fun t => ?_]
    · simp [D]
    · rw [hexp]
      simp only [Ψ, hRlog s hs, hρid 0 (mem_closedBall_self hr.le)]
  have hDp : ∀ p, D p = 2 * π * Complex.I := fun p =>
    (Complex.eq_of_continuous_of_forall_exists_int_mul hD hDint p _).trans hD0
  refine ⟨fun p => L (p.1, Real.log (s₀ / p.2.1), p.2.2), ?_, fun q hq σ hσ u => ⟨?_, ?_⟩⟩
  · refine L.continuous.comp_continuousOn (continuousOn_fst.prodMk (ContinuousOn.prodMk ?_
      (continuous_snd.comp continuous_snd).continuousOn))
    refine ContinuousOn.log (continuousOn_const.div
      (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp.2.1.1.ne') fun p hp =>
        (div_pos hs₀ hp.2.1.1).ne'
  · rw [hexp]
    simp only [Ψ, hRlog σ hσ, hρid q hq]
  · exact sub_eq_iff_eq_add'.1 (hDp (q, Real.log (s₀ / σ), u))

end Geometry.SimplicialComplex

end
