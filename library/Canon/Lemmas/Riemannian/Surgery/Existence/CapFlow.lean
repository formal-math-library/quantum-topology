/-
Surgery caps of small quality in coordinates.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapExhaustion

/-!
# Caps of vanishing quality

In the coordinates of a cap of quality `δ` the rescaled metric is a form within `δ` of the standard
cap in weighted norms. So it is positive for `δ < 1`, and as `δ → 0` these forms converge to the
standard cap with all derivatives.

* `Riemannian.Surgery.tendstoUniformlyOn_of_close_capCoord`: caps of vanishing quality converge
  to the standard cap with all derivatives.
* `Riemannian.Surgery.IsSurgeryCap.injective_mfderiv`: a cap is immersed.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space Form)
open StandardCap (capCoord isMetricOn_capCoord)

universe u

/-- A form close to the cap in the weighted norm of surgery caps is positive. -/
theorem pos_of_norm_sub_capCoord_le {A : Form 3} {δ : ℝ} {x : Space 3} (hδ : δ < 1)
    (h : (1 + ‖x‖) ^ 2 * ‖A - capCoord x‖ ≤ δ) {v : Space 3} (hv : v ≠ 0) : 0 < A v v := by
  have h1 := StandardCap.two_div_mul_le_capCoord x v
  have h2 := (A - capCoord x).le_opNorm₂ v v
  rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs] at h2
  have h3 : (1 + ‖x‖ ^ 2) * ‖A - capCoord x‖ ≤ δ :=
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x])
      (norm_nonneg (A - capCoord x))).trans h
  have hp : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have h4 : (1 + ‖x‖ ^ 2) * |A v v - capCoord x v v| ≤ δ * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 hp.le
    nlinarith [mul_le_mul_of_nonneg_right h3 hv2.le]
  have h5 : 2 * ‖v‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) * capCoord x v v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h1
    linarith
  refine pos_of_mul_pos_right (a := 1 + ‖x‖ ^ 2) ?_ hp.le
  nlinarith [neg_abs_le (A v v - capCoord x v v), mul_lt_mul_of_pos_right hδ hv2]

/-- A surgery cap of quality less than `1` is immersed. -/
theorem IsSurgeryCap.injective_mfderiv {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {δ Q : ℝ} {ψ : Space 3 → M} (h : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ < 1)
    {x : Space 3} (hx : x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ x) := by
  intro v w hvw
  by_contra hne
  have h0 := h.close 0 (by exact_mod_cast (inv_pos.2 hδ).le) x hx
  rw [norm_iteratedFDeriv_zero, add_zero] at h0
  have hp := pos_of_norm_sub_capCoord_le hδ1 h0 (sub_ne_zero.2 hne)
  have hz : pullback g ψ x (v - w) (v - w) = 0 := by
    have e : mfderiv (𝓡 3) (𝓡 3) ψ x (v - w) = 0 := (map_sub _ _ _).trans (sub_eq_zero.2 hvw)
    show g.inner (ψ x) (mfderiv (𝓡 3) (𝓡 3) ψ x (v - w)) (mfderiv (𝓡 3) (𝓡 3) ψ x (v - w)) = 0
    rw [e]
    simp
  rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul] at hp
  exact hp.ne' (mul_eq_zero_of_right Q hz)

/-- Forms within `δ k → 0` of the cap, in the weighted norms of surgery caps, converge to it with
all derivatives. -/
theorem tendstoUniformlyOn_of_close_capCoord {F : ℕ → Space 3 → Form 3} {δ R : ℕ → ℝ}
    (hδ0 : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hF : ∀ r : ℝ, ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) (Metric.ball 0 r))
    (hclose : ∀ k, ∀ j : ℕ, (j : ℝ) ≤ (δ k)⁻¹ →
      ∀ x ∈ Metric.ball (0 : Space 3) (R k),
      (1 + ‖x‖) ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => F k z - capCoord z) x‖ ≤ δ k)
    {K : Set (Space 3)} (hK : IsCompact K) (l : ℕ) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (F k))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop K := by
  obtain ⟨r, hKr⟩ := hK.isBounded.subset_ball 0
  have hinv : Tendsto (fun k => (δ k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hδ, Eventually.of_forall hδ0⟩)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hF r, hinv.eventually_ge_atTop (l : ℝ),
    hR.eventually_ge_atTop r, hδ.eventually (gt_mem_nhds hε)]
    with k hk hl hr hε' x hx
  have hxR := hKr hx
  have h1 := hclose k l hl x (Metric.ball_subset_ball hr hxR)
  have h2 : ‖iteratedFDeriv ℝ l (F k - capCoord) x‖ ≤ δ k :=
    le_trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by linarith [norm_nonneg x]))) h1
  rw [iteratedFDeriv_sub_apply
    ((hk.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)).of_le (by exact_mod_cast le_top))
    ((contDiffOn_univ.1 isMetricOn_capCoord.contDiffOn).contDiffAt.of_le
      (by exact_mod_cast le_top))] at h2
  rw [dist_eq_norm, norm_sub_rev]
  exact h2.trans_lt hε'

end Riemannian.Surgery
