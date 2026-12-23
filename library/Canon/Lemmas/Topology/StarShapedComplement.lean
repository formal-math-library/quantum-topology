/-
The closed ball without a closed star-shaped set is the product of a part of the sphere and an
interval.
-/
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The complement of a star-shaped set in the closed ball

Let `K` be a closed subset of a real normed space, star-shaped about the origin, which it
contains.  With `d` the distance to `K`, the function `d p / (d p + 1 - ‖p‖)`
vanishes on `K` in the open ball, is `1` on the sphere off `K` and increases along each ray that
leaves `K`.  Together with the direction of `p` it shows that the closed ball without `K` is the
unit sphere without `K` times `[0, 1)`.

## Main results

* `StarConvex.exists_homeomorph_closedBall_sdiff'`: the homeomorphism, the
  sphere being the level `0`.
* `StarConvex.exists_homeomorph_closedBall_sdiff`: the case of a set in the open ball.
-/

open Metric Set Topology Filter

noncomputable section

namespace StarConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The distance to a set that is star-shaped about the origin grows along rays. -/
theorem infDist_smul_le (hs : StarConvex ℝ 0 K) (hne : K.Nonempty) (v : E) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : infDist (a • v) K ≤ infDist (b • v) K := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
  · rw [show a = b by linarith]
  refine (le_infDist hne).2 fun y hy => ?_
  have hy' : (a / b) • y ∈ K :=
    hs.smul_mem hy (div_nonneg ha hb.le) ((div_le_one hb).2 hab)
  refine (infDist_le_dist_of_mem hy').trans ?_
  have h : a • v = (a / b) • (b • v) := by rw [smul_smul, div_mul_cancel₀ a hb.ne']
  rw [h, dist_smul₀, Real.norm_of_nonneg (div_nonneg ha hb.le)]
  exact mul_le_of_le_one_left dist_nonneg ((div_le_one hb).2 hab)

variable (K) in
/-- The height of a point over `K`: `0` on `K` in the open ball, `1` on the sphere off `K`. -/
def height (p : E) : ℝ :=
  infDist p K / (infDist p K + (1 - ‖p‖))

omit [NormedSpace ℝ E] in
/-- The height is continuous where its denominator is positive. -/
theorem continuousAt_height {p : E} (h : 0 < infDist p K + (1 - ‖p‖)) :
    ContinuousAt (height K) p :=
  (continuous_infDist_pt K).continuousAt.div
    ((continuous_infDist_pt K).add (continuous_const.sub continuous_norm)).continuousAt h.ne'

/-- The denominator of the height is positive on the rays to the sphere off `K`. -/
theorem denom_pos (hK : IsClosed K) (hne : K.Nonempty) {v : E} (hv : ‖v‖ = 1) (hvK : v ∉ K)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 < infDist (c • v) K + (1 - ‖c • v‖) := by
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hc.1]
  rcases lt_or_eq_of_le hc.2 with h | h
  · linarith [infDist_nonneg (x := c • v) (s := K)]
  · subst h
    rw [one_smul]
    linarith [(hK.notMem_iff_infDist_pos hne).1 hvK]

/-- The height grows along a ray to the sphere off `K`, strictly off `K`. -/
theorem height_smul_mono (hs : StarConvex ℝ 0 K) (hK : IsClosed K) (hne : K.Nonempty) {v : E}
    (hv : ‖v‖ = 1) (hvK : v ∉ K) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    height K (a • v) ≤ height K (b • v) ∧
      (a < b → b • v ∉ K → height K (a • v) < height K (b • v)) := by
  have h1 := infDist_smul_le hs hne v ha.1 hab
  have h3 := denom_pos hK hne hv hvK ha
  have h4 := denom_pos hK hne hv hvK hb
  have h5 := infDist_nonneg (x := b • v) (s := K)
  simp only [height]
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ha.1] at h3 ⊢
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hb.1] at h4 ⊢
  have h6 := mul_le_mul_of_nonneg_right h1 (by linarith [hb.2] : (0 : ℝ) ≤ 1 - b)
  refine ⟨?_, fun hlt hbK => ?_⟩
  · rw [div_le_div_iff₀ h3 h4]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) - b ≤ 1 - a) h5]
  · rw [div_lt_div_iff₀ h3 h4]
    nlinarith [mul_lt_mul_of_pos_left (by linarith : (1 : ℝ) - b < 1 - a)
      ((hK.notMem_iff_infDist_pos hne).1 hbK)]

/-- On a ray to the sphere off `K` each positive height up to `1` is taken off `K`. -/
theorem exists_height_eq (hK : IsClosed K) (h0 : (0 : E) ∈ K) {v : E} (hv : ‖v‖ = 1)
    (hvK : v ∉ K) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    ∃ c ∈ Icc (0 : ℝ) 1, c • v ∉ K ∧ height K (c • v) = y := by
  have hne : K.Nonempty := ⟨0, h0⟩
  have hcont : ContinuousOn (fun c : ℝ => height K (c • v)) (Icc 0 1) := fun c hc =>
    (ContinuousAt.comp (g := height K) (f := fun c : ℝ => c • v)
      (continuousAt_height (denom_pos hK hne hv hvK hc))
      (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  have hb0 : height K ((0 : ℝ) • v) = 0 := by simp [height, infDist_zero_of_mem h0]
  have hb1 : height K ((1 : ℝ) • v) = 1 := by
    simp only [height, one_smul, hv, sub_self, add_zero,
      div_self ((hK.notMem_iff_infDist_pos hne).1 hvK).ne']
  obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc zero_le_one hcont
    (show y ∈ Icc (height K ((0 : ℝ) • v)) (height K ((1 : ℝ) • v)) by
      rw [hb0, hb1]; exact ⟨hy.1.le, hy.2⟩)
  refine ⟨c, hc, fun h => ?_, hcy⟩
  have : height K (c • v) = 0 := by simp [height, infDist_zero_of_mem h]
  linarith [hy.1, hcy.symm.trans this]

/-- The direction of a point of the closed ball off `K` is a point of the sphere off `K`. -/
theorem direction_mem (hs : StarConvex ℝ 0 K) (h0 : (0 : E) ∈ K)
    (p : ↥(closedBall (0 : E) 1 \ K)) : ‖p.1‖⁻¹ • p.1 ∈ sphere (0 : E) 1 \ K := by
  have hp0 : p.1 ≠ 0 := fun h => p.2.2 (by rw [h]; exact h0)
  refine ⟨mem_sphere_zero_iff_norm.2 <| (norm_smul _ _).trans <| by
    rw [norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)], fun h => p.2.2 ?_⟩
  have := hs.smul_mem h (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.1)
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.2 hp0)] at this

/-- The closed unit ball without a closed star-shaped set in it is the unit sphere without the
set times `[0, 1)`, the sphere being the level `0`. -/
theorem exists_homeomorph_closedBall_sdiff' (hs : StarConvex ℝ 0 K)
    (hK : IsClosed K) (h0 : (0 : E) ∈ K) :
    ∃ h : ↥(closedBall (0 : E) 1 \ K) ≃ₜ ↥(sphere (0 : E) 1 \ K) × ↥(Ico (0 : ℝ) 1),
      ∀ (x : ↥(sphere (0 : E) 1 \ K)) (hx : x.1 ∈ closedBall (0 : E) 1 \ K),
        h ⟨x.1, hx⟩ = (x, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hne : K.Nonempty := ⟨0, h0⟩
  have hnorm : ∀ z : ↥(sphere (0 : E) 1 \ K), ‖z.1‖ = 1 := fun z =>
    mem_sphere_zero_iff_norm.1 z.2.1
  have hp0 : ∀ p : ↥(closedBall (0 : E) 1 \ K), ‖p.1‖ ≠ 0 := fun p h =>
    p.2.2 (by rw [norm_eq_zero.1 h]; exact h0)
  have hp1 : ∀ p : ↥(closedBall (0 : E) 1 \ K), ‖p.1‖ ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 p.2.1⟩
  have hpd : ∀ p : ↥(closedBall (0 : E) 1 \ K), 0 < infDist p.1 K + (1 - ‖p.1‖) := fun p => by
    linarith [(hK.notMem_iff_infDist_pos hne).1 p.2.2, (hp1 p).2]
  have hlevel : ∀ p : ↥(closedBall (0 : E) 1 \ K), 1 - height K p.1 ∈ Ico (0 : ℝ) 1 := fun p => by
    have h2 := (hK.notMem_iff_infDist_pos hne).1 p.2.2
    refine ⟨sub_nonneg.2 ((div_le_one (hpd p)).2 ?_), ?_⟩
    · linarith [(hp1 p).2]
    · have : 0 < height K p.1 := div_pos h2 (hpd p)
      linarith
  choose c hc hcK hcG using fun z : ↥(sphere (0 : E) 1 \ K) × ↥(Ico (0 : ℝ) 1) =>
    exists_height_eq hK h0 (hnorm z.1) z.1.2.2 (y := 1 - z.2.1)
      ⟨by linarith [z.2.2.2], by linarith [z.2.2.1]⟩
  have hnc : ∀ z, ‖c z • z.1.1‖ = c z := fun z => by
    rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg (hc z).1]
  have hc0 : ∀ z, c z ≠ 0 := fun z h => hcK z (by rw [h, _root_.zero_smul]; exact h0)
  have hmono := fun (z : ↥(sphere (0 : E) 1 \ K)) {a b : ℝ} =>
    height_smul_mono (a := a) (b := b) hs hK hne (hnorm z) z.2.2
  have hcc : Continuous c := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    have hG₀ : ∀ a ∈ Icc (0 : ℝ) 1, ContinuousAt
        (fun z : ↥(sphere (0 : E) 1 \ K) × ↥(Ico (0 : ℝ) 1) =>
          height K (a • z.1.1) - (1 - z.2.1)) z₀ := fun a ha =>
      (ContinuousAt.comp (g := height K)
        (f := fun z : ↥(sphere (0 : E) 1 \ K) × ↥(Ico (0 : ℝ) 1) => a • z.1.1)
        (continuousAt_height (denom_pos hK hne (hnorm z₀.1) z₀.1.2.2 ha))
        ((continuous_subtype_val.comp continuous_fst).const_smul a).continuousAt).sub
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousAt
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases lt_or_ge a 0 with h | h
      · exact Eventually.of_forall fun z => h.trans_le (hc z).1
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨h, ha.le.trans (hc z₀).2⟩
      have hlt : height K (a • z₀.1.1) - (1 - z₀.2.1) < 0 := by
        linarith [hcG z₀, (hmono z₀.1 haI (hc z₀) ha.le).2 ha (hcK z₀)]
      filter_upwards [(hG₀ a haI).eventually (gt_mem_nhds hlt)] with z hz
      by_contra hcon
      linarith [hcG z, (hmono z.1 (hc z) haI (not_lt.1 hcon)).1]
    · rcases lt_or_ge 1 b with h | h
      · exact Eventually.of_forall fun z => (hc z).2.trans_lt h
      have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨(hc z₀).1.trans hb.le, h⟩
      have hbK : b • z₀.1.1 ∉ K := fun hK' => hcK z₀ <| by
        have hb0 : 0 < b := (hc z₀).1.trans_lt hb
        have := hs.smul_mem hK' (div_nonneg (hc z₀).1 hb0.le) ((div_le_one hb0).2 hb.le)
        rwa [smul_smul, div_mul_cancel₀ _ hb0.ne'] at this
      have hlt : 0 < height K (b • z₀.1.1) - (1 - z₀.2.1) := by
        linarith [hcG z₀, (hmono z₀.1 (hc z₀) hbI hb.le).2 hb hbK]
      filter_upwards [(hG₀ b hbI).eventually (lt_mem_nhds hlt)] with z hz
      by_contra hcon
      linarith [hcG z, (hmono z.1 hbI (hc z) (not_lt.1 hcon)).1]
  let e : ↥(closedBall (0 : E) 1 \ K) ≃ ↥(sphere (0 : E) 1 \ K) × ↥(Ico (0 : ℝ) 1) :=
    { toFun := fun p => (⟨_, direction_mem hs h0 p⟩, ⟨_, hlevel p⟩)
      invFun := fun z => ⟨c z • z.1.1, mem_closedBall_zero_iff.2 ((hnc z).trans_le (hc z).2), hcK z⟩
      left_inv := fun p => by
        refine Subtype.ext ?_
        let z : ↥(sphere (0 : E) 1 \ K) × ↥(Ico (0 : ℝ) 1) :=
          (⟨_, direction_mem hs h0 p⟩, ⟨_, hlevel p⟩)
        have hp : ‖p.1‖ • z.1.1 = p.1 := smul_inv_smul₀ (hp0 p) _
        have hG : height K (c z • z.1.1) = height K (‖p.1‖ • z.1.1) := by
          rw [hp]
          exact (hcG z).trans (sub_sub_cancel _ _)
        show c z • z.1.1 = p.1
        rcases lt_trichotomy (c z) ‖p.1‖ with h | h | h
        · exact absurd hG ((hmono z.1 (hc z) (hp1 p) h.le).2 h (by rw [hp]; exact p.2.2)).ne
        · rw [h, hp]
        · exact absurd hG ((hmono z.1 (hp1 p) (hc z) h.le).2 h (hcK z)).ne'
      right_inv := fun z => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show ‖c z • z.1.1‖⁻¹ • c z • z.1.1 = z.1.1
          rw [hnc, inv_smul_smul₀ (hc0 z)]
        · show 1 - height K (c z • z.1.1) = z.2.1
          rw [hcG, sub_sub_cancel] }
  refine ⟨⟨e, ?_, (hcc.smul (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩,
    fun x hx => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · refine Continuous.prodMk ?_ ?_
    · exact ((continuous_subtype_val.norm.inv₀ hp0).smul continuous_subtype_val).subtype_mk _
    · exact (continuous_const.sub (continuous_iff_continuousAt.2 fun p =>
        ContinuousAt.comp (g := height K) (f := Subtype.val) (continuousAt_height (hpd p))
          continuous_subtype_val.continuousAt)).subtype_mk _
  · show ‖x.1‖⁻¹ • x.1 = x.1
    rw [hnorm x, inv_one, one_smul]
  · show 1 - height K x.1 = 0
    simp only [height, hnorm x, sub_self, add_zero,
      div_self ((hK.notMem_iff_infDist_pos hne).1 x.2.2).ne']

/-- The closed unit ball without a closed star-shaped set in the open ball is the unit sphere
times `[0, 1)`, the sphere being the level `0`. -/
theorem exists_homeomorph_closedBall_sdiff (hs : StarConvex ℝ 0 K) (hK : IsClosed K)
    (h0 : (0 : E) ∈ K) (hb : K ⊆ ball (0 : E) 1) :
    ∃ h : ↥(closedBall (0 : E) 1 \ K) ≃ₜ ↥(sphere (0 : E) 1) × ↥(Ico (0 : ℝ) 1),
      ∀ (x : ↥(sphere (0 : E) 1)) (hx : x.1 ∈ closedBall (0 : E) 1 \ K),
        h ⟨x.1, hx⟩ = (x, ⟨0, le_rfl, zero_lt_one⟩) := by
  obtain ⟨h, hh⟩ := hs.exists_homeomorph_closedBall_sdiff' hK h0
  have hdisj : sphere (0 : E) 1 \ K = sphere (0 : E) 1 :=
    sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hxK =>
      absurd (mem_sphere_zero_iff_norm.1 hx) (mem_ball_zero_iff.1 (hb hxK)).ne)
  refine ⟨h.trans ((Homeomorph.setCongr hdisj).prodCongr (Homeomorph.refl _)), fun x hx => ?_⟩
  have := hh ⟨x.1, x.2, hx.2⟩ hx
  simp [this, Homeomorph.setCongr]

end StarConvex

end
