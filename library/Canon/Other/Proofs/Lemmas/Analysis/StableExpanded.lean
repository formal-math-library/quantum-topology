import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Maps that expand a set near its points

`IsExpandedNear g K p` says that `g` is bi-Lipschitz from below on `K` near `p`: this is the
differential-free form of an injective differential along a submanifold. It survives a
displacement of `K` with small Lipschitz constant, with a uniform neighbourhood and constant.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology NNReal

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} {K : Set E} {p : E}

/-- Near `p` points of `K` are no further apart than a multiple of the distance of their values. -/
def IsExpandedNear (g : E → G) (K : Set E) (p : E) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ κ : ℝ≥0, ∀ q ∈ K ∩ U, ∀ q' ∈ K ∩ U, ‖q - q'‖ ≤ κ * ‖g q - g q'‖

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
/-- An expanding map is injective near the point. -/
theorem IsExpandedNear.exists_injOn (h : IsExpandedNear g K p) : ∃ U ∈ 𝓝 p, InjOn g (K ∩ U) := by
  obtain ⟨U, hU, κ, hκ⟩ := h
  refine ⟨U, hU, fun q hq q' hq' e => sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  simpa [e] using hκ q hq q' hq'

/-- Expansion bounds the vectors of the tangent cone by their images. -/
theorem IsExpandedNear.exists_norm_le {g' : E →L[ℝ] G} (h : IsExpandedNear g K p) (hp : p ∈ K)
    (hg : HasFDerivAt g g' p) : ∃ κ : ℝ≥0, ∀ v ∈ tangentConeAt ℝ K p, ‖v‖ ≤ κ * ‖g' v‖ := by
  obtain ⟨U, hU, κ, hκ⟩ := h
  refine ⟨κ, fun v hv => ?_⟩
  obtain ⟨ι, l, hl, c, d, hd₀, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hin : ∀ᶠ i in l, p + d i ∈ K ∩ U := by
    have h1 : Tendsto (fun i => p + d i) l (𝓝 p) := by simpa using hd₀.const_add p
    filter_upwards [hd, h1.eventually hU] with i h2 h3 using ⟨h2, h3⟩
  have hlim : Tendsto (fun i => c i • (g (p + d i) - g p)) l (𝓝 (g' v)) :=
    (hg.hasFDerivWithinAt (s := univ)).lim hd₀ (Eventually.of_forall fun _ => mem_univ _) hcd
  refine le_of_tendsto_of_tendsto hcd.norm (hlim.norm.const_mul (κ : ℝ)) ?_
  filter_upwards [hin] with i hi
  have := hκ (p + d i) hi p ⟨hp, mem_of_mem_nhds hU⟩
  rw [add_sub_cancel_left] at this
  rw [norm_smul, norm_smul, ← mul_assoc, mul_comm (κ : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

/-- Near a point of expansion every small displacement keeps expansion, with one neighbourhood
and one constant. -/
theorem IsExpandedNear.exists_displaced (h : IsExpandedNear g K p) (hg : ContDiff ℝ 1 g) :
    ∃ r > 0, ∃ κ : ℝ≥0, ∃ ε > 0, ∀ w : E → E, (∀ q, ‖w q‖ ≤ ε) →
      (∀ q q', ‖w q - w q'‖ ≤ ε * ‖q - q'‖) → ∀ q ∈ K ∩ ball p r, ∀ q' ∈ K ∩ ball p r,
        ‖(q + w q) - (q' + w q')‖ ≤ κ * ‖g (q + w q) - g (q' + w q')‖ := by
  obtain ⟨U, hU, κ, hκ⟩ := h
  set L := fderiv ℝ g p
  set η : ℝ := (8 * ((κ : ℝ) + 1))⁻¹ with hη
  have hη0 : 0 < η := by positivity
  have hst : HasStrictFDerivAt g L p := hg.contDiffAt.hasStrictFDerivAt one_ne_zero
  obtain ⟨r₀, hr₀, hball⟩ : ∃ r₀ > 0, ∀ x ∈ ball p r₀, ∀ y ∈ ball p r₀,
      ‖g x - g y - L (x - y)‖ ≤ η * ‖x - y‖ ∧ x ∈ U := by
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 ((hst.isLittleO.def hη0))
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx y hy =>
      ⟨h₁ (x, y) ?_, h₂ (ball_subset_ball (min_le_right _ _) hx)⟩⟩
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) hx, ball_subset_ball (min_le_left _ _) hy⟩
  refine ⟨r₀ / 2, by linarith, 4 * κ + 1, min (min 1 (r₀ / 2)) (η / (‖L‖ + 1)),
    lt_min (lt_min one_pos (by linarith)) (by positivity), fun w hw0 hw q hq q' hq' => ?_⟩
  set ε := min (min 1 (r₀ / 2)) (η / (‖L‖ + 1))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεL : ε * ‖L‖ ≤ η := by
    calc ε * ‖L‖ ≤ η / (‖L‖ + 1) * (‖L‖ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = η := by field_simp
  have hmem : ∀ x ∈ ball p (r₀ / 2), x + w x ∈ ball p r₀ ∧ x ∈ ball p r₀ := fun x hx => by
    rw [mem_ball_iff_norm] at hx
    refine ⟨mem_ball_iff_norm.2 ?_, mem_ball_iff_norm.2 (by linarith)⟩
    calc ‖x + w x - p‖ ≤ ‖x - p‖ + ‖w x‖ := by
          rw [show x + w x - p = (x - p) + w x by abel]; exact norm_add_le _ _
      _ < r₀ := by linarith [hw0 x]
  obtain ⟨ha, ha'⟩ := hmem q hq.2
  obtain ⟨hb, hb'⟩ := hmem q' hq'.2
  obtain ⟨e₁, hqU⟩ := hball q ha' q' hb'
  have e₂ := (hball _ ha _ hb).1
  have hd : ‖(q + w q) - (q' + w q')‖ ≤ 2 * ‖q - q'‖ := by
    rw [show q + w q - (q' + w q') = (q - q') + (w q - w q') by abel]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hw q q', norm_nonneg (q - q')]
  have hκ' := hκ q ⟨hq.1, hqU⟩ q' ⟨hq'.1, (hball q' hb' q ha').2⟩
  have hlow : ‖g q - g q'‖ ≤ ‖g (q + w q) - g (q' + w q')‖ + 4 * η * ‖q - q'‖ := by
    have hsplit : g q - g q' = (g (q + w q) - g (q' + w q')) + (g q - g q' - L (q - q')) -
        (g (q + w q) - g (q' + w q') - L (q + w q - (q' + w q'))) - L (w q - w q') := by
      simp only [map_sub, map_add]; abel
    have hLw : ‖L (w q - w q')‖ ≤ η * ‖q - q'‖ := by
      refine (L.le_opNorm _).trans ?_
      calc ‖L‖ * ‖w q - w q'‖ ≤ ‖L‖ * (ε * ‖q - q'‖) :=
            mul_le_mul_of_nonneg_left (hw q q') (norm_nonneg _)
        _ = ε * ‖L‖ * ‖q - q'‖ := by ring
        _ ≤ η * ‖q - q'‖ := mul_le_mul_of_nonneg_right hεL (norm_nonneg _)
    rw [hsplit]
    refine (norm_sub_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) ?_)
    have := mul_le_mul_of_nonneg_left hd hη0.le
    linarith
  have hκη : (κ : ℝ) * (4 * η) ≤ 1 / 2 := by
    rw [hη]
    field_simp
    linarith [κ.coe_nonneg]
  have hN := norm_nonneg (g (q + w q) - g (q' + w q'))
  have : ‖q - q'‖ ≤ 2 * κ * ‖g (q + w q) - g (q' + w q')‖ := by
    have := hκ'.trans (mul_le_mul_of_nonneg_left hlow κ.coe_nonneg)
    nlinarith [norm_nonneg (q - q')]
  push_cast
  nlinarith

end Canon
