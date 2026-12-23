/-
Homeomorphisms of the plane through given univalent maps.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Interpolation
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Homeomorphisms of the plane through univalent maps

A holomorphic map uniformly near the identity on an open set is, on a compact part, a
diffeomorphism of the plane of small dilatation equal to the identity far away.  Likewise a
coordinate change vanishing at zero is, on a small disc, a homeomorphism of the plane which is
linear outside twice the disc.

## Main results

* `StableMappingClass.Moduli.exists_interpolation`
* `StableMappingClass.Moduli.eventually_exists_homeomorph_disc`
* `StableMappingClass.Moduli.eventually_exists_homeomorph_round`
-/

open Set Function Metric Filter Topology
open scoped ContDiff UniformConvergence

noncomputable section

namespace StableMappingClass.Moduli

/-- **Interpolation of one map near the identity.**  A holomorphic map close enough to the identity
on an open set `O` is, where the cut-off is `1`, a `C¹` diffeomorphism of the plane of small
dilatation, near the identity and equal to it where the cut-off vanishes. -/
theorem exists_interpolation {O : Set ℂ} (hO : IsOpen O) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ O) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g O → (∀ v ∈ O, ‖g v - v‖ ≤ δ) →
      ∃ G : ℂ ≃ₜ ℂ, ContDiff ℝ 1 G ∧ (∀ v, χ v = 1 → G v = g v) ∧ (∀ v, χ v = 0 → G v = v) ∧
        (∀ v, ‖G v - v‖ ≤ η) ∧ HasDilatationLE G univ ε := by
  let W := {f : ℂ →ᵤ[{O}] ℂ // DifferentiableOn ℂ (UniformOnFun.toFun _ f) O}
  let w₀ : W := ⟨UniformOnFun.ofFun _ id, differentiableOn_id⟩
  have hnhds : ∀ δ > 0, {f : W | ∀ v ∈ O, dist v (UniformOnFun.toFun _ f.1 v) < δ} ∈ 𝓝 w₀ := by
    intro δ hδ
    have ht : Tendsto (fun f : W => f.1) (𝓝 w₀) (𝓝 w₀.1) := continuous_subtype_val.tendsto w₀
    exact Metric.tendstoUniformlyOn_iff.1
      (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 ht O rfl) δ hδ
  have hcont : ∀ v ∈ O, ContinuousAt
      (uncurry fun (f : W) v => UniformOnFun.toFun _ f.1 v) (w₀, v) := by
    intro v hv
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (hnhds (δ / 2) (half_pos hδ))
      (inter_mem (hO.mem_nhds hv) (ball_mem_nhds v (half_pos hδ)))] with ⟨f, u⟩ ⟨hf, hu, hu'⟩
    change dist (UniformOnFun.toFun _ f.1 u) v < δ
    have h := hf u hu
    rw [dist_comm] at h
    linarith [dist_triangle (UniformOnFun.toFun _ f.1 u) u v, mem_ball.1 hu']
  have hev := eventually_interpolation (w₀ := w₀) hO
    (Eventually.of_forall fun f : W => f.2) hcont (fun v _ => rfl) hχ hc hsub hε hη
  obtain ⟨V, hV, hVsub⟩ := (mem_nhds_subtype _ w₀ _).1 hev
  obtain ⟨⟨S, δ⟩, ⟨hS, hδ⟩, hsubV⟩ := (UniformOnFun.hasBasis_nhds_of_basis _ _ _ _
    (singleton_nonempty O) (directedOn_singleton _) uniformity_basis_dist).mem_iff.1 hV
  refine ⟨δ / 2, half_pos hδ, fun g hg hle => hVsub (show (⟨UniformOnFun.ofFun _ g, hg⟩ : W) ∈
    Subtype.val ⁻¹' V from hsubV ?_)⟩
  intro v hv
  obtain rfl : S = O := hS
  change dist (g v) v < δ
  rw [dist_eq_norm]
  exact (hle v hv).trans_lt (half_lt_self hδ)

/-- **A coordinate change on a small disc is a homeomorphism of the plane.**  For `ψ` holomorphic
near zero with `ψ 0 = 0` and non-zero derivative `c`, and all small `t`, some homeomorphism is
`ψ (t v) / t` on the closed unit disc and `c v` outside twice that disc. -/
theorem eventually_exists_homeomorph_disc {ψ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hψ : DifferentiableOn ℂ ψ (ball 0 R)) (h0 : ψ 0 = 0) (hd : deriv ψ 0 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G : ℂ ≃ₜ ℂ, G 0 = 0 ∧
      (∀ v, ‖v‖ ≤ 1 → G v = ψ (t * v) / t) ∧ ∀ v, 2 ≤ ‖v‖ → G v = deriv ψ 0 * v := by
  set c := deriv ψ 0
  have hslope : DifferentiableOn ℂ (dslope ψ 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hψ
  let g : ℝ → ℂ → ℂ := fun t v => v * dslope ψ 0 (t * v) / c
  have hg0 : ∀ v, g 0 v = v := fun v => by
    change v * dslope ψ 0 ((0 : ℝ) * v) / c = v
    rw [Complex.ofReal_zero, zero_mul, dslope_same, mul_div_cancel_right₀ v hd]
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableOn ℂ (g t) (ball 0 3) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < R / 3)] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_div_iff₀ (by norm_num)] at ht
    refine (differentiableOn_id.mul (hslope.comp (differentiableOn_id.const_mul _) ?_)).div_const c
    intro v hv
    simp only [mem_ball_zero_iff] at hv
    change (t : ℂ) * v ∈ ball 0 R
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg v, abs_nonneg t]
  have hcont : ∀ v ∈ ball (0 : ℂ) 3, ContinuousAt (uncurry g) ((0 : ℝ), v) := by
    intro v _
    have h1 : ContinuousAt (dslope ψ 0) (((0 : ℝ) : ℂ) * v) := by
      rw [Complex.ofReal_zero, zero_mul]
      exact (hslope.differentiableAt (ball_mem_nhds 0 hR)).continuousAt
    exact (continuousAt_snd.mul (h1.comp (x := ((0 : ℝ), v))
      (f := fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) (by fun_prop))).div_const c
  let B : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hev := eventually_interpolation (w₀ := (0 : ℝ)) isOpen_ball hdiff hcont (fun v _ => hg0 v)
    B.contDiff B.hasCompactSupport
    (B.tsupport_eq.subset.trans (closedBall_subset_ball (show (2 : ℝ) < 3 by norm_num)))
    (ε := 1) (η := 1) one_pos one_pos
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hG ht
  obtain ⟨G, -, h1, h2, -⟩ := hG
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
  have hin : ∀ v, ‖v‖ ≤ 1 → c * G v = ψ (t * v) / t := fun v hv => by
    rw [h1 v (B.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv))]
    have h := sub_smul_dslope ψ 0 (t * v : ℂ)
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at h
    change c * (v * dslope ψ 0 (t * v) / c) = _
    rw [← h]
    field_simp
  refine ⟨G.trans (Homeomorph.mulLeft₀ c hd), ?_, hin, fun v hv => ?_⟩
  · change c * G 0 = 0
    rw [hin 0 (by simp), mul_zero, h0, zero_div]
  · change c * G v = c * v
    rw [h2 v (B.zero_of_le_dist (by rw [dist_zero_right]; exact hv))]

end StableMappingClass.Moduli

namespace StableMappingClass.Moduli

/-- **A small disc is a round one.**  For `q` holomorphic near zero with `q 0 = 0` and non-zero
derivative and all small `r`, some homeomorphism of the plane fixing zero is `q` after scaling by
`r` on the closed unit disc and carries a larger round disc onto the unit disc, linearly outside. -/
theorem eventually_exists_homeomorph_round {q : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hq : DifferentiableOn ℂ q (ball 0 R)) (h0 : q 0 = 0) (hd : deriv q 0 ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ (Φ : ℂ ≃ₜ ℂ) (a : ℝ) (c : ℂ), 1 < a ∧ c ≠ 0 ∧ Φ 0 = 0 ∧
      (∀ v, ‖v‖ ≤ 1 → Φ v = q (r * v)) ∧ (∀ v, a ≤ ‖v‖ → Φ v = c * v) ∧ ‖c‖ * a = 1 := by
  have hpos : 0 < ‖deriv q 0‖ := norm_pos_iff.2 hd
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (1 / (2 * ‖deriv q 0‖)) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [eventually_exists_homeomorph_disc hR hq h0 hd, hsmall] with r ⟨G, hG0, h1, h2⟩ hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  have hrc : r * ‖deriv q 0‖ < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity)).1 hr.2
    linarith
  have hrc0 : 0 < r * ‖deriv q 0‖ := mul_pos hr.1 hpos
  refine ⟨G.trans (Homeomorph.mulLeft₀ (r : ℂ) hr0), (r * ‖deriv q 0‖)⁻¹, r * deriv q 0, ?_,
    mul_ne_zero hr0 hd, ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [one_lt_inv₀ hrc0]
    linarith
  · change (r : ℂ) * G 0 = 0
    rw [hG0, mul_zero]
  · change (r : ℂ) * G v = _
    rw [h1 v hv]
    field_simp
  · change (r : ℂ) * G v = _
    rw [h2 v (le_trans ?_ hv), mul_assoc]
    rw [le_inv_comm₀ two_pos hrc0]
    linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_inv_cancel₀ hrc0.ne'

end StableMappingClass.Moduli
