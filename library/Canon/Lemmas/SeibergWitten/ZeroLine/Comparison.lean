/-
Comparison of the solutions along a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Potential

/-!
# Comparison of the solutions along a line of zeros

Both parts `α = z exp g` and `β = m exp (-g)` of the spinor grow like the square root of the
distance from zero.  So the linearised equation has a barrier that decays like the inverse of the
distance.  It bounds the change of the potential `g` when the constant changes and the plane is
moved.

## Main results

* `SeibergWitten.ZeroLine.IsPotential.exists_bounds`: the growth.
* `SeibergWitten.ZeroLine.IsPotential.exists_barrier`: the barrier.
* `SeibergWitten.ZeroLine.IsPotential.abs_sub_le`: the comparison.
-/

open Filter InnerProductSpace Laplacian Real Set SeibergWitten.PlaneVortex Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c c' : ℝ} {m : ℂ} {g g' : ℂ → ℝ}

/-- A bound at infinity gives a bound everywhere. -/
private theorem exists_le_mul {f h : ℂ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (h0 : ∀ z, 0 < h z) {C : ℝ} (hC : ∀ᶠ z in cocompact ℂ, f z ≤ C * h z) :
    ∃ C, 0 < C ∧ ∀ z, f z ≤ C * h z := by
  obtain ⟨K, hK, hKC⟩ := mem_cocompact.1 hC
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.div hh fun z => (h0 z).ne').continuousOn
  refine ⟨max 1 (max C M), by positivity, fun z => ?_⟩
  by_cases hz : z ∈ K
  · have h1 := (le_abs_self _).trans (hM z hz)
    rw [Pi.div_apply, div_le_iff₀ (h0 z)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (h0 z).le)
  · exact (hKC hz).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (h0 z).le)

/-- Two numbers with a given product and a bound for their difference. -/
private theorem le_add_of_mul_eq_sq {a b t D : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (h : a * b = t ^ 2)
    (hD : |a - b| ≤ D) : a ≤ D + t := by
  have h1 := (abs_le.1 hD).2
  have h2 := (abs_nonneg _).trans hD
  by_contra! h3
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_comm.1 h1) ha, mul_nonneg h2 ht]

/-- **The growth of the solution along a line of zeros**: both parts of the spinor grow like the
square root of the distance from zero. -/
theorem IsPotential.exists_bounds (hm : m ≠ 0) (h : IsPotential κ c m g) : ∃ C, 0 < C ∧ ∀ z,
    (1 + ‖z‖) * exp (2 * g z) ≤ C ∧
      ‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z)) ≤ C * (1 + ‖z‖) ∧
        1 + ‖z‖ ≤ C * (‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z))) := by
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hg := h.contDiff.continuous
  have he : Continuous fun z => exp (2 * g z) := (continuous_const.mul hg).rexp
  have he' : Continuous fun z => exp (-(2 * g z)) := (continuous_const.mul hg).neg.rexp
  have hs : Continuous fun z => ‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z)) :=
    ((continuous_norm.pow 2).mul he).add (continuous_const.mul he')
  have h1 : ∀ᶠ z in cocompact ℂ, 1 ≤ ‖z‖ ∧
      |‖z‖ ^ 2 * exp (2 * g z) - ‖m‖ ^ 2 * exp (-(2 * g z))| ≤ |c| + 1 :=
    (tendsto_norm_cocompact_atTop.eventually_ge_atTop 1).and
      (h.tendsto.abs.eventually_le_const (lt_add_one _))
  have h2 (z : ℂ) : (‖z‖ ^ 2 * exp (2 * g z)) * (‖m‖ ^ 2 * exp (-(2 * g z))) =
      (‖m‖ * ‖z‖) ^ 2 := by
    rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero]
    ring
  have hle {z : ℂ} (hz : |‖z‖ ^ 2 * exp (2 * g z) - ‖m‖ ^ 2 * exp (-(2 * g z))| ≤ |c| + 1) :
      ‖z‖ ^ 2 * exp (2 * g z) ≤ |c| + 1 + ‖m‖ * ‖z‖ ∧
        ‖m‖ ^ 2 * exp (-(2 * g z)) ≤ |c| + 1 + ‖m‖ * ‖z‖ :=
    ⟨le_add_of_mul_eq_sq (by positivity) (by positivity) (h2 z) hz,
      le_add_of_mul_eq_sq (by positivity) (by positivity) ((mul_comm _ _).trans (h2 z))
        ((abs_sub_comm _ _).trans_le hz)⟩
  obtain ⟨C₁, hC₁, h3⟩ := exists_le_mul (f := fun z => (1 + ‖z‖) * exp (2 * g z)) (h := fun _ => 1)
    (C := 2 * (|c| + 1 + ‖m‖)) ((continuous_const.add continuous_norm).mul he) continuous_const
    (fun _ => one_pos) (h1.mono fun z hz => by
      have h3 := (hle hz.2).1
      have h4 := exp_pos (2 * g z)
      have h5 : ‖z‖ * (‖z‖ * exp (2 * g z)) ≤ ‖z‖ * (|c| + 1 + ‖m‖) := by
        nlinarith [abs_nonneg c, hz.1]
      have h6 := le_of_mul_le_mul_left h5 (by linarith [hz.1])
      nlinarith [hz.1])
  obtain ⟨C₂, hC₂, h4⟩ := exists_le_mul (h := fun z => 1 + ‖z‖) (C := 2 * (|c| + 1 + ‖m‖)) hs
    (continuous_const.add continuous_norm) (fun z => by positivity) (h1.mono fun z hz => by
      have h4 := hle hz.2
      nlinarith [mul_nonneg (abs_nonneg c) (norm_nonneg z), norm_nonneg z])
  obtain ⟨C₃, hC₃, h5⟩ := exists_le_mul (f := fun z => 1 + ‖z‖) (C := ‖m‖⁻¹)
    (continuous_const.add continuous_norm) hs (fun z => by positivity) (h1.mono fun z hz => by
      rw [inv_mul_eq_div, le_div_iff₀ hμ]
      refine (?_ : _ ≤ 2 * (‖m‖ * ‖z‖)).trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      · nlinarith [hz.1]
      · nlinarith [h2 z, sq_nonneg (‖z‖ ^ 2 * exp (2 * g z) - ‖m‖ ^ 2 * exp (-(2 * g z)))])
  refine ⟨max C₁ (max C₂ C₃), by positivity, fun z => ⟨?_, ?_, ?_⟩⟩
  · exact (h3 z).trans ((mul_one C₁).trans_le (le_max_left _ _))
  · exact (h4 z).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity))
  · exact (h5 z).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity))

/-- **A barrier** for the linearised equation. -/
theorem IsPotential.exists_barrier (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) :
    ∃ b : ℂ → ℝ, ContDiff ℝ ∞ b ∧ (∀ z, 0 < b z) ∧ Tendsto b (cocompact ℂ) (𝓝 0) ∧
      (∃ C, ∀ z, (1 + ‖z‖) * b z ≤ C) ∧ ∀ z, 1 ≤
        κ * (‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z))) * b z - Δ b z := by
  obtain ⟨C, hC, hz⟩ := h.exists_bounds hm
  set σ := 1 + 2 * C / κ with hσ
  have h0 : 0 < 2 * C / κ := by positivity
  have hσ1 : 1 ≤ σ := by linarith
  have hσ2 : 2 * C ≤ κ * σ ^ 2 := by
    have h1 : 2 * C / κ ≤ σ ^ 2 := (le_self_pow₀ hσ1 two_ne_zero).trans' (by linarith)
    rwa [div_le_iff₀' hκ] at h1
  obtain ⟨q, hq, hlim, hqz⟩ := exists_profile (zero_lt_one.trans_le hσ1)
  have hK : 0 < 2 * C * σ / κ := by positivity
  refine ⟨(2 * C * σ / κ) • q, contDiff_const.smul hq, fun z => mul_pos hK (hqz z).1,
    (mul_zero (2 * C * σ / κ)) ▸ hlim.const_mul _, ⟨2 * C * σ / κ * 2, fun z => ?_⟩, fun z => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hqz z
    have h3 : q z ≤ 1 := (sq_le_one_iff₀ h1.le).1 (by
      nlinarith [mul_nonneg (sq_nonneg (q z)) (sq_nonneg ‖z‖),
        mul_le_mul_of_nonneg_left (one_le_pow₀ hσ1 : 1 ≤ σ ^ 2) (sq_nonneg (q z))])
    have h4 : ‖z‖ * q z ≤ 1 := (sq_le_one_iff₀ (by positivity)).1 (by
      nlinarith [mul_nonneg (sq_nonneg (q z)) (sq_nonneg σ)])
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    gcongr
    linarith
  · obtain ⟨h1, h2, -, h3, -⟩ := hqz z
    rw [laplacian_smul _ (contDiff_infty.1 hq 2).contDiffAt, h3, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    set S := ‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z))
    have h4 : 1 ≤ σ * ((1 + ‖z‖) * q z) := by
      refine (one_le_sq_iff₀ (by positivity)).1 (h2.symm.trans_le ?_)
      have h5 : σ ^ 2 + ‖z‖ ^ 2 ≤ σ ^ 2 * (1 + ‖z‖) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 (one_le_pow₀ hσ1 : 1 ≤ σ ^ 2)) (sq_nonneg ‖z‖),
          mul_nonneg (sq_nonneg σ) (norm_nonneg z)]
      exact (mul_le_mul_of_nonneg_left h5 (sq_nonneg (q z))).trans_eq (by ring)
    have h5 : 2 * C * q z ^ 3 ≤ κ * ((1 + ‖z‖) * q z) := by
      have h6 : σ ^ 2 * q z ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (q z)) (sq_nonneg ‖z‖)]
      calc _ = 2 * C * q z ^ 2 * q z := by ring
        _ ≤ κ * σ ^ 2 * q z ^ 2 * q z := by gcongr
        _ = κ * (σ ^ 2 * q z ^ 2 * q z) := by ring
        _ ≤ _ := by gcongr; linarith [norm_nonneg z]
    have h6 : (1 + ‖z‖) * q z ≤ C * S * q z := mul_le_mul_of_nonneg_right (hz z).2.2 h1.le
    have h7 : 0 ≤ 2 * C * σ / κ * (3 * σ ^ 2 * q z ^ 5) := by positivity
    have h8 : 2 * C * σ / κ * (κ * S * q z) = σ * (2 * (C * S * q z)) := by field_simp
    have h9 : 2 * C * σ / κ * q z ^ 3 = σ / κ * (2 * C * q z ^ 3) := by ring
    have h10 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ σ / κ by positivity)
    have h11 : σ / κ * (κ * ((1 + ‖z‖) * q z)) = σ * ((1 + ‖z‖) * q z) := by field_simp
    have h12 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ σ by positivity)
    linarith

/-- The difference of two potentials vanishes at infinity. -/
theorem IsPotential.tendsto_sub (hm : m ≠ 0) (h : IsPotential κ c m g)
    (h' : IsPotential κ c' m g') {τ : ℂ} {ε : ℝ}
    (hx : ∀ z, |(‖z + τ‖ ^ 2 - ‖z‖ ^ 2) * exp (2 * g z)| ≤ ε) :
    Tendsto (fun z => g' (z + τ) - g z) (cocompact ℂ) (𝓝 0) := by
  have hμ : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hτ : Tendsto (fun z => z + τ) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.addRight τ).isClosedEmbedding.tendsto_cocompact
  have hn : Tendsto (fun z => ‖z + τ‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop.comp hτ
  have h1 := (h'.tendsto.comp hτ).abs.eventually_le_const (lt_add_one _)
  have h2 := h.tendsto.abs.eventually_le_const (lt_add_one _)
  refine squeeze_zero_norm' ?_ (hn.const_div_atTop ((|c'| + 1 + (|c| + 1) + ε) / (4 * ‖m‖)))
  filter_upwards [h1, h2, hn.eventually_gt_atTop 0] with z h1 h2 hz
  have h3 := four_mul_mul_abs_sub_le ‖z + τ‖ ‖m‖ (g z) (g' (z + τ))
  have h4 : ‖z + τ‖ ^ 2 * exp (2 * g z) - ‖m‖ ^ 2 * exp (-(2 * g z)) =
      ‖z‖ ^ 2 * exp (2 * g z) - ‖m‖ ^ 2 * exp (-(2 * g z)) +
        (‖z + τ‖ ^ 2 - ‖z‖ ^ 2) * exp (2 * g z) := by ring
  rw [norm_eq_abs, div_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by ring)) (h3.trans ((abs_sub _ _).trans (add_le_add h1 ?_) |>.trans_eq
    (add_assoc _ _ _).symm))
  rw [h4]
  exact (abs_add_le _ _).trans (add_le_add h2 (hx z))

/-- A lower bound of the right side of the equation. -/
private theorem le_exp_sub_exp {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    a - b + (a + b) * t ≤ a * exp (2 * t) - b * exp (-(2 * t)) := by
  have h2 := add_one_le_exp (2 * t)
  have h3 : exp (-(2 * t)) ≤ 1 - t := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h3 hb, mul_nonneg ha h0]

/-- **Comparison** of the potentials for two values of the constant, after a translation. -/
theorem IsPotential.abs_sub_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (h' : IsPotential κ c' m g') {τ : ℂ} {ε : ℝ}
    (hx : ∀ z, |(‖z + τ‖ ^ 2 - ‖z‖ ^ 2) * exp (2 * g z)| ≤ ε) (hc : |c' - c| ≤ ε) {b : ℂ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ z, 0 < b z) (hlim : Tendsto b (cocompact ℂ) (𝓝 0))
    (hbar : ∀ z, 1 ≤ κ * (‖z‖ ^ 2 * exp (2 * g z) + ‖m‖ ^ 2 * exp (-(2 * g z))) * b z - Δ b z)
    (hε : ∀ z, 3 * κ * ε * b z ≤ 1 / 2) (z : ℂ) : |g' (z + τ) - g z| ≤ 3 * κ * ε * b z := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hc
  set v : ℂ → ℝ := fun z => g' (z + τ) - g z
  have hg2 : ContDiff ℝ 2 g := contDiff_infty.1 h.contDiff 2
  have hg2' : ContDiff ℝ 2 fun z => g' (z + τ) :=
    (contDiff_infty.1 h'.contDiff 2).comp (contDiff_id.add contDiff_const)
  have hv : ContDiff ℝ 2 v := hg2'.sub hg2
  have hb2 : ContDiff ℝ 2 ((3 * κ * ε) • b) := contDiff_const.smul (contDiff_infty.1 hb 2)
  have hv0 : Tendsto v (cocompact ℂ) (𝓝 0) := h.tendsto_sub hm h' hx
  have hb0' : Tendsto ((3 * κ * ε) • b) (cocompact ℂ) (𝓝 0) :=
    (mul_zero (3 * κ * ε)) ▸ hlim.const_mul _
  have hΔ (z : ℂ) : Δ v z =
      κ * (‖z + τ‖ ^ 2 * exp (2 * g' (z + τ)) - ‖m‖ ^ 2 * exp (-(2 * g' (z + τ))) - c') -
        κ * (‖z‖ ^ 2 * exp (2 * g z) - ‖m‖ ^ 2 * exp (-(2 * g z)) - c) := by
    have h1 : Δ (fun z => g' (z + τ)) z = Δ g' (z + τ) := by
      simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_right]
    rw [← h'.laplacian_eq, ← h.laplacian_eq, ← h1]
    exact hg2'.contDiffAt.laplacian_sub hg2.contDiffAt
  have hΔb (z : ℂ) : Δ ((3 * κ * ε) • b) z = 3 * κ * ε * Δ b z :=
    laplacian_smul _ (contDiff_infty.1 hb 2).contDiffAt
  have hv' : ContDiff ℝ 2 (-v) := hv.neg
  have hv0' : Tendsto (-v) (cocompact ℂ) (𝓝 0) := (neg_zero (G := ℝ)) ▸ hv0.neg
  have hc' := abs_le.1 hc
  -- the barrier against the change of the equation
  have key (w : ℂ) : κ * ((‖w‖ ^ 2 * exp (2 * g w) + ‖m‖ ^ 2 * exp (-(2 * g w))) *
      (3 * κ * ε * b w)) - 3 * κ * ε * Δ b w ≥ 3 * κ * ε := by
    refine (mul_one (3 * κ * ε)).symm.trans_le ((mul_le_mul_of_nonneg_left (hbar w)
      (by positivity)).trans_eq ?_)
    ring
  refine abs_le'.2 ⟨?_, ?_⟩
  · refine sub_nonpos.1 (nonpos_of_laplacian_nonneg (d := v - (3 * κ * ε) • b) (hv.sub hb2)
      ((sub_zero (0 : ℝ)) ▸ hv0.sub hb0') (fun w hw => ?_) z)
    rw [hv.contDiffAt.laplacian_sub hb2.contDiffAt, hΔ, hΔb]
    have h0 := key w
    have h1 := hε w
    have h2 : 0 ≤ 3 * κ * ε * b w := mul_nonneg (by positivity) (hb0 w).le
    have h3 : g w + 3 * κ * ε * b w ≤ g' (w + τ) := (lt_sub_iff_add_lt'.1 (sub_pos.1 hw)).le
    generalize 3 * κ * ε * b w = t at *
    have h4 := (mul_nonneg (by positivity) (sub_nonneg.2 h3)).trans
      (four_mul_mul_sub_le ‖w + τ‖ ‖m‖ h3)
    have h5 := le_exp_sub_exp (a := ‖w + τ‖ ^ 2 * exp (2 * g w)) (b := ‖m‖ ^ 2 * exp (-(2 * g w)))
      (by positivity) (by positivity) h2 h1
    rw [mul_add 2 (g w), neg_add, exp_add, exp_add, ← mul_assoc, ← mul_assoc] at h4
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hκ.le
    have h8 := abs_le.1 (hx w)
    have h10 : 0 ≤ κ * ((‖w + τ‖ ^ 2 - ‖w‖ ^ 2) * exp (2 * g w) * (1 + t) - (c' - c) + 3 * ε) :=
      mul_nonneg hκ.le (by nlinarith)
    linarith
  · refine sub_nonpos.1 (nonpos_of_laplacian_nonneg (d := -v - (3 * κ * ε) • b) (hv'.sub hb2)
      ((sub_zero (0 : ℝ)) ▸ hv0'.sub hb0') (fun w hw => ?_) z)
    rw [hv'.contDiffAt.laplacian_sub hb2.contDiffAt, laplacian_neg, Pi.neg_apply, hΔ, hΔb]
    have h0 := key w
    have h1 := hε w
    have h2 : 0 ≤ 3 * κ * ε * b w := mul_nonneg (by positivity) (hb0 w).le
    have h3 : g' (w + τ) ≤ g w - 3 * κ * ε * b w := by
      have h3 : 3 * κ * ε * b w < -(g' (w + τ) - g w) := sub_pos.1 hw
      linarith
    generalize 3 * κ * ε * b w = t at *
    have h4 := (mul_nonneg (by positivity) (sub_nonneg.2 h3)).trans
      (four_mul_mul_sub_le ‖w + τ‖ ‖m‖ h3)
    have h5 := le_exp_sub_exp (a := ‖m‖ ^ 2 * exp (-(2 * g w))) (b := ‖w + τ‖ ^ 2 * exp (2 * g w))
      (by positivity) (by positivity) h2 h1
    rw [mul_sub 2 (g w), neg_sub, sub_eq_add_neg (2 * g w), sub_eq_neg_add (2 * t), exp_add,
      exp_add, ← mul_assoc, ← mul_assoc] at h4
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hκ.le
    have h8 := abs_le.1 (hx w)
    have h10 : 0 ≤ κ * (-((‖w + τ‖ ^ 2 - ‖w‖ ^ 2) * exp (2 * g w) * (1 - t)) + (c' - c) + 3 * ε) :=
      mul_nonneg hκ.le (by nlinarith)
    linarith

end SeibergWitten.ZeroLine
