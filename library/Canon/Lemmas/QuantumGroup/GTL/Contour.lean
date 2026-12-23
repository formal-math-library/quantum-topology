/-
Integrals of partial fractions around one of their poles.
-/
import Canon.Lemmas.QuantumGroup.GTL.Jet

/-!
# Contour integrals of partial fractions

Around one of its poles the integral of a sum of partial fractions with analytic numerators is
`2πi` times the sum of Taylor coefficients of the numerators at that pole.

## Main results

* `QuantumGroup.GTL.eventually_circleIntegral_partialFractions`
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The integral of a principal part plus an analytic function around its pole. -/
theorem eventually_circleIntegral_principalPart {p : ℂ} (K : ℕ) {f : ℕ → ℂ → E} {G : ℂ → E}
    (hf : ∀ l, AnalyticAt ℂ (f l) p) (hG : AnalyticAt ℂ G p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * π * Complex.I)⁻¹ •
      (∮ z in C(p, ε), ((∑ l ∈ range K, ((z - p) ^ (l + 1))⁻¹ • f l z) + G z)) =
        ∑ l ∈ range K, jet (f l) p l := by
  have hG0 : AnalyticAt ℂ (fun z => (z - p) • G z) p :=
    (analyticAt_id.sub analyticAt_const).fun_smul hG
  have hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ l ∈ range K,
      ContinuousOn (f l) (Metric.sphere p ε)) ∧ ContinuousOn G (Metric.sphere p ε) := by
    have aux : ∀ {g : ℂ → E}, AnalyticAt ℂ g p →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn g (Metric.sphere p ε) := fun hg => by
      obtain ⟨r, hr, hd⟩ := hg.exists_ball_analyticOnNhd
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
      exact hd.continuousOn.mono fun z hz => by simpa [Metric.mem_sphere.1 hz] using hε.2
    filter_upwards [self_mem_nhdsWithin,
      (range K).eventually_all.2 fun l _ => aux (hf l), aux hG] with ε hε h1 h2
    exact ⟨hε, h1, h2⟩
  filter_upwards [hcont, (range K).eventually_all.2 fun l _ =>
    eventually_circleIntegral_eq_jet (hf l) l, eventually_circleIntegral_eq_jet hG0 0]
    with ε ⟨hε, hcf, hcG⟩ hj h0
  have hne : ∀ z ∈ Metric.sphere p ε, z - p ≠ 0 := fun z hz =>
    sub_ne_zero.2 (Metric.ne_of_mem_sphere hz hε.ne')
  have hc : ∀ m : ℕ, ContinuousOn (fun z : ℂ => ((z - p) ^ m)⁻¹) (Metric.sphere p ε) :=
    fun m => ((continuousOn_id.sub continuousOn_const).pow m).inv₀ fun z hz =>
      pow_ne_zero _ (hne z hz)
  have hint : ∀ l ∈ range K, CircleIntegrable (fun z => ((z - p) ^ (l + 1))⁻¹ • f l z) p ε :=
    fun l hl => ((hc _).fun_smul (hcf l hl)).circleIntegrable hε.le
  have hzero : (∮ z in C(p, ε), G z) = 0 := by
    rw [jet_zero, sub_self, zero_smul, smul_zero] at h0
    rw [← h0]
    exact circleIntegral.integral_congr hε.le fun z hz => by
      simp [smul_smul, inv_mul_cancel₀ (hne z hz)]
  rw [circleIntegral.integral_add ((continuousOn_finsetSum _ fun l hl =>
      (hc _).fun_smul (hcf l hl)).circleIntegrable hε.le) (hcG.circleIntegrable hε.le),
    circleIntegral.integral_fun_sum hint, sum_congr rfl hj, hzero, add_zero, ← smul_sum, smul_smul,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

/-- **The integral of partial fractions with analytic numerators around one of their poles.** -/
theorem eventually_circleIntegral_partialFractions (P : Finset ℂ) {p : ℂ} (hp : p ∈ P) (K : ℕ)
    {g : ℂ → ℕ → ℂ → E} (hg : ∀ q ∈ P, ∀ l, AnalyticAt ℂ (g q l) p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * π * Complex.I)⁻¹ •
      (∮ z in C(p, ε), ∑ q ∈ P, ∑ l ∈ range K, ((z - q) ^ (l + 1))⁻¹ • g q l z) =
        ∑ l ∈ range K, jet (g p l) p l := by
  have hG : AnalyticAt ℂ (fun z => ∑ q ∈ P.erase p, ∑ l ∈ range K,
      ((z - q) ^ (l + 1))⁻¹ • g q l z) p :=
    Finset.analyticAt_fun_sum _ fun q hq => Finset.analyticAt_fun_sum _ fun l _ =>
      ((analyticAt_id.sub analyticAt_const).pow _ |>.inv (pow_ne_zero _
        (sub_ne_zero.2 (Finset.ne_of_mem_erase hq).symm))).smul
          (hg q (Finset.mem_of_mem_erase hq) l)
  filter_upwards [eventually_circleIntegral_principalPart K (hg p hp) hG] with ε hε
  rw [← hε]
  congr 2
  funext z
  exact (add_sum_erase P _ hp).symm

end QuantumGroup.GTL
