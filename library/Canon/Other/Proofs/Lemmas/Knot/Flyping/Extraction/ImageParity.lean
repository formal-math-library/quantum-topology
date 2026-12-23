import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CellsRefine
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripGerm

/-!
# The parity of moved cells next to a point of the link

A homeomorphism that fixes a point and differs from the identity by a map with a small Lipschitz
constant moves the points near the point by little against their distance from it. So where
cells and their images both keep off a side of an affine function next to a point of the link,
the parity of the images is there that of the cells.

## Main results

* `Canon.Flyping.symm_add_smul_lt`: the point pushed to a side comes from that side.
* `Canon.Flyping.FrameCells.IsImage.eventually_parity_eq`
-/

noncomputable section

namespace Canon.Flyping

open Filter Topology PLDisc
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E ≃ₜ E} {x w : E}

/-- **A near identity keeps a direction to its side.** The point that is carried to one pushed from
a fixed point to the negative side of an affine function is on that side. -/
theorem symm_add_smul_lt {ε : ℝ≥0} (hG : LipschitzWith ε fun y => G y - y) (hx : G x = x)
    {ν : E →ᴬ[ℝ] ℝ}
    (hε : (ε : ℝ) * (‖ν.contLinear‖ * ‖w‖ - ν.contLinear w) < -ν.contLinear w)
    {t : ℝ} (ht : 0 < t) : ν (G.symm (x + t • w)) < ν x := by
  set z := G.symm (x + t • w) with hz
  set δ := G z - z
  have hle : ‖δ‖ ≤ ε * ‖z - x‖ := by
    simpa [δ, hx, dist_eq_norm] using hG.dist_le_mul z x
  have hzx : z - x = t • w - δ := by
    simp only [δ, hz, G.apply_symm_apply]
    abel
  have hnorm : ‖z - x‖ ≤ t * ‖w‖ + ‖δ‖ := by
    rw [hzx]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg ht.le]
  have hν : ν z - ν x = t * ν.contLinear w - ν.contLinear δ := by
    rw [← affine_contLinear_sub, hzx]
    simp
  have hopδ : -ν.contLinear δ ≤ ‖ν.contLinear‖ * ‖δ‖ :=
    ((neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm).trans (ν.contLinear.le_opNorm δ)
  have hε0 : (0 : ℝ) ≤ ε := ε.coe_nonneg
  have hneg : ν.contLinear w < 0 := by
    by_contra h
    have := mul_nonneg hε0 (sub_nonneg.2 ((le_abs_self _).trans_eq
      (Real.norm_eq_abs _).symm |>.trans (ν.contLinear.le_opNorm w)))
    linarith
  have hε1 : (ε : ℝ) < 1 := by
    by_contra h
    nlinarith [mul_nonneg (norm_nonneg ν.contLinear) (norm_nonneg w)]
  have hδ : (1 - ε) * ‖δ‖ ≤ ε * (t * ‖w‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hnorm hε0]
  have h := mul_le_mul_of_nonneg_left hδ (norm_nonneg ν.contLinear)
  have h' := mul_le_mul_of_nonneg_left hopδ (sub_nonneg.2 hε1.le)
  have hkey := mul_lt_mul_of_pos_left hε ht
  by_contra hge
  nlinarith [mul_nonneg (sub_nonneg.2 hε1.le) (sub_nonneg.2 (not_lt.1 hge))]

namespace FrameCells

variable [DecidableEq E] {C : Type*} {F : Frame C} {S S' : FrameCells F E}

/-- **The parity of the images next to a point of the link.** -/
theorem IsImage.eventually_parity_eq (himg : IsImage G S S') (hfix : Set.EqOn G id S.linkSet)
    {ν : E →ᴬ[ℝ] ℝ} {c : ZMod 2} (hνx : ν x = 0) (hw : ν.contLinear w < 0)
    (hxl : x ∈ S.linkSet) (hback : ∀ᶠ t in 𝓝[>] (0 : ℝ), ν (G.symm (x + t • w)) < 0)
    (hlink : ∀ᶠ z in 𝓝 x, z ∈ S.linkSet → ν z = 0)
    (hparity : ∀ᶠ z in 𝓝 x, ν z ≤ 0 → z ∉ S.linkSet → S.parity z = c)
    (hfree : MeetsOnlyIn S'.space {z | ν z ≤ 0} S.linkSet x) :
    ∀ᶠ y in 𝓝 x, ν y ≤ 0 → y ∉ S'.space → S'.parity y = c := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hlink.and hfree)
  have htend : Tendsto (fun t : ℝ => G.symm (x + t • w)) (𝓝[>] 0) (𝓝 x) := by
    refine ((G.symm.continuous.comp (show Continuous fun t : ℝ => x + t • w by fun_prop)).tendsto'
      0 x ?_).mono_left nhdsWithin_le_nhds
    simp only [Function.comp_apply, zero_smul, add_zero]
    exact G.symm_apply_eq.2 (hfix hxl).symm
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t • w‖ < r / 2 :=
    (((show Continuous fun t : ℝ => ‖t • w‖ by fun_prop).tendsto' 0 0 (by simp)).eventually_lt_const
      (half_pos hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨hback', hpar', hlink'⟩, hsmall'⟩, ht⟩ :=
    (((hback.and ((htend.eventually hparity).and (htend.eventually hlink))).and hsmall).and
      self_mem_nhdsWithin).exists
  replace ht : (0 : ℝ) < t := ht
  have hlow : ∀ {z}, z ∈ Metric.ball x r → ν z < 0 → z ∉ S'.space := fun {z} hz hneg hzs =>
    hneg.ne ((hball z hz).1 ((hball z hz).2 hzs hneg.le))
  have hxw : ν (x + t • w) < 0 ∧ x + t • w ∈ Metric.ball x r := by
    rw [affine_apply_add_smul, hνx, zero_add, mem_ball_iff_norm, add_sub_cancel_left]
    exact ⟨mul_neg_of_pos_of_neg ht hw, by linarith⟩
  have hbase : S'.parity (x + t • w) = c := by
    rw [← G.apply_symm_apply (x + t • w), himg.parity_apply]
    exact hpar' hback'.le fun h => hback'.ne (hlink' h)
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy hyν hys
  rw [mem_ball_iff_norm] at hy
  have hyw : ν (y + t • w) < 0 ∧ y + t • w ∈ Metric.ball x r := by
    rw [affine_apply_add_smul, mem_ball_iff_norm]
    refine ⟨add_neg_of_nonpos_of_neg hyν (mul_neg_of_pos_of_neg ht hw), ?_⟩
    calc ‖y + t • w - x‖ = ‖(y - x) + t • w‖ := by rw [add_sub_right_comm]
      _ ≤ ‖y - x‖ + ‖t • w‖ := norm_add_le _ _
      _ < r := by linarith
  have hconst : ∀ B : Set E, IsPreconnected B → Disjoint B S'.space →
      ∀ u ∈ B, ∀ v ∈ B, S'.parity u = S'.parity v := fun B hB hd =>
    S'.parity_eq B hB fun τ hτ => hd.mono_right fun z hz => Set.mem_biUnion hτ hz
  have hseg₁ : Disjoint (segment ℝ y (y + t • w)) S'.space := by
    refine Set.disjoint_left.2 fun z hz => ?_
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    simp only [add_sub_cancel_left, smul_smul]
    rcases hθ.1.eq_or_lt with rfl | hθ0
    · simpa using hys
    · refine hlow ?_ ?_
      · rw [mem_ball_iff_norm]
        calc ‖y + (θ * t) • w - x‖ = ‖(y - x) + θ • t • w‖ := by
              rw [add_sub_right_comm, smul_smul]
          _ ≤ ‖y - x‖ + ‖θ • t • w‖ := norm_add_le _ _
          _ ≤ ‖y - x‖ + ‖t • w‖ := by
              rw [norm_smul θ, Real.norm_of_nonneg hθ.1]
              exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hθ.2)
          _ < r := by linarith
      · rw [affine_apply_add_smul]
        exact add_neg_of_nonpos_of_neg hyν (mul_neg_of_pos_of_neg (mul_pos hθ0 ht) hw)
  have hseg₂ : Disjoint (segment ℝ (y + t • w) (x + t • w)) S'.space :=
    Set.disjoint_left.2 fun z hz => hlow ((convex_ball x r).segment_subset hyw.2 hxw.2 hz)
      (((convex_Iio (0 : ℝ)).affine_preimage (ν : E →ᵃ[ℝ] ℝ)).segment_subset hyw.1 hxw.1 hz)
  rw [hconst _ (convex_segment _ _).isPreconnected hseg₁ y (left_mem_segment ℝ _ _) (y + t • w)
      (right_mem_segment ℝ _ _),
    hconst _ (convex_segment _ _).isPreconnected hseg₂ (y + t • w) (left_mem_segment ℝ _ _)
      (x + t • w) (right_mem_segment ℝ _ _), hbase]

end FrameCells

end Canon.Flyping
