/-
The changed pictures of a sink next to a source in the box and their rays at the vertices.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorHorseFrames

/-!
# The changed pictures in the box

In the box the changed picture of a sink next to a source consists of the legs, and that of a
braid of its strands.  Close to a centre the picture consists of the rays of the legs there, which
are directed away from the source and towards the sink.

## Main results

* `Skein.SLnCounit.boxFrame_image_sinkSource`, `Skein.SLnCounit.boxFrame_image_braid`: the
  pictures in the box.
* `Skein.SLnCounit.exists_ray_of_mem_pairFrames`: the rays at the centres.
-/

open Set Real Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable (n : ℕ)

/-- **The sink next to the source in the box.** -/
theorem boxFrame_image_sinkSource {r : ℝ} (hr : 0 < r) :
    boxFrame r '' (tangentPairMap (J' := 𝓡 3) (pictureMap n) '' WebPicture.sinkSource n ∩
        pairsOver standardBall) = pairFrames n r := by
  have hdom : ∀ (right : Bool) (i : Fin n),
      {t ∈ (if right then Ici (1 / 2 : ℝ) else Iic (-1 / 2)) |
        turnLift (pairPath n right i t) 0 ∈ standardBall} = pairDomain right := by
    intro right i
    ext t
    simp only [mem_ofPred_eq, turnLift_mem_standardBall_iff]
    constructor
    · rintro ⟨ht, ⟨h1, -⟩, -⟩
      by_contra hd
      have h3 : 3 < |t| := by
        cases right <;>
          simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc, mem_Iic, mem_Ici,
            not_and, not_le] at ht hd
        · exact lt_abs.2 (Or.inr (by by_contra h; linarith [hd (by linarith)]))
        · exact lt_abs.2 (Or.inl (hd ht))
      have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
      have e : ∀ y : ℝ, twistPlane 1 (t, y) = (t, y) := fun y => by
        refine twistPlane_of_ge _ ?_ ?_ <;> rcases lt_abs.1 h3 with h | h <;>
          nlinarith [sq_nonneg y]
      rw [pairPath, e] at h1
      exact (lt_irrefl _) (h3.trans_le h1)
    · intro ht
      obtain ⟨f1, f2, f3, -⟩ := pairPath_facts right i ht
      refine ⟨?_, ⟨?_, f1.trans (by norm_num)⟩, by norm_num⟩
      · cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true] at ht ⊢
        exacts [ht.2, ht.1]
      · by_cases h2 : |t| ≤ 2
        · exact (f2 h2).trans (by norm_num)
        · rw [f3 (by linarith [not_le.1 h2])]
          cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true] at ht <;>
            exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [tangentPairMap_pictureMap_sinkSource, union_inter_distrib_right, image_union, iUnion_inter,
    iUnion_inter, image_iUnion, image_iUnion, union_comm, pairFrames]
  refine (congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun i => ?_)).trans
    (iSup_bool_eq (f := fun right => ⋃ i, framedSet (pairDomain right) (pairBox n r right i)
      (deriv (pairBox n r right i)) fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))).symm
  · rw [← hdom true i, if_pos rfl]
    exact boxFrame_image_framedPoints hr (contDiff_pairBox n r true i).1 contDiff_const
      (uniqueDiffOn_Ici _)
  · rw [← hdom false i, if_neg Bool.false_ne_true]
    exact boxFrame_image_framedPoints hr (contDiff_pairBox n r false i).1 contDiff_const
      (uniqueDiffOn_Iic _)

/-- **A braid in the box.** -/
theorem boxFrame_image_braid {r : ℝ} (hr : 0 < r) (σ : Equiv.Perm (Fin n)) :
    boxFrame r '' (tangentPairMap (J' := 𝓡 3) (pictureMap n) '' WebPicture.braid σ ∩
        pairsOver standardBall) = braidFrames n r σ := by
  rw [tangentPairMap_pictureMap_braid, iUnion_inter, image_iUnion, braidFrames]
  refine iUnion_congr fun i => ?_
  obtain ⟨c1, c2, -⟩ := contDiff_braidBox n r σ i
  rw [boxFrame_image_framedPoints hr c1 c2 uniqueDiffOn_univ]
  refine congrArg (fun K => framedSet K (braidBox n r σ i) (deriv (braidBox n r σ i))
    fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (Set.ext fun b => ?_)
  obtain ⟨h1, h2, h3⟩ := braidPoint_facts σ i b
  obtain ⟨e1, e2, e3⟩ := twistPlane_small b (y := (braidPoint n σ i b).2) h1
  have he : braidPoint n σ i b = (b, (braidPoint n σ i b).2) := rfl
  simp only [mem_ofPred_eq, mem_univ, true_and, turnLift_mem_standardBall_iff, mem_Icc]
  rw [he]
  refine ⟨fun h => ?_, fun h => ⟨⟨?_, e1.trans (by norm_num)⟩, h2.trans (by norm_num)⟩⟩
  · by_cases hb : 1 ≤ |b|
    · rw [e3 hb] at h
      exact abs_le.1 h.1.1
    · exact abs_le.1 ((not_le.1 hb).le.trans (by norm_num))
  · by_cases hb : |b| ≤ 2
    · exact (e2 hb).trans (by norm_num)
    · rw [e3 (by linarith [not_le.1 hb])]
      exact abs_le.2 h

/-- Near one centre the inverse of the twists keeps the distance from it. -/
theorem sq_dist_untwistPlane (side : Bool) {q : ℝ × ℝ}
    (hq : (q.1 - (pairCentre side).1) ^ 2 + q.2 ^ 2 < twistScale) :
    ((untwistPlane 1 q).1 - (pairCentre side).1) ^ 2 + (untwistPlane 1 q).2 ^ 2 =
      (q.1 - (pairCentre side).1) ^ 2 + q.2 ^ 2 := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have ht : twistScale < squashScale := scaleBelow_lt squashScale_pos
  cases side
  · simp only [pairCentre, Bool.false_eq_true, if_false] at hq ⊢
    have e : twistAt (1 / 2) (1 * (π / 2)) q = q := twistAt_of_ge (by
      nlinarith [sq_nonneg (q.1 - -1 / 2 + 1 / 5), sq_nonneg q.2])
    rw [untwistPlane, e, sq_dist_twistAt]
  · simp only [pairCentre, if_true] at hq ⊢
    set p := twistAt (1 / 2) (1 * (π / 2)) q
    have hd : (p.1 - 1 / 2) ^ 2 + p.2 ^ 2 = (q.1 - 1 / 2) ^ 2 + q.2 ^ 2 :=
      sq_dist_twistAt _ _ _
    have e : twistAt (-1 / 2) (-(1 * (π / 2))) p = p := twistAt_of_ge (by
      nlinarith [sq_nonneg (p.1 - 1 / 2 + 1 / 5), sq_nonneg p.2])
    rw [untwistPlane, e, hd]

/-- The centres are in the interior of the box. -/
theorem boxPoint_pairCentre_mem_interior_box {r : ℝ} (hr : 0 < r) (side : Bool) :
    boxPoint r (pairCentre side) 0 ∈ interior (box r) := by
  have hc : |(pairCentre side).1| = 1 / 2 := by cases side <;> norm_num [pairCentre]
  by_contra h
  have hmem : boxPoint r (pairCentre side) 0 ∈ box r := by
    rw [mem_box_iff hr]
    simp only [boxPoint, pairCentre, mul_zero, add_zero, sub_self, abs_zero, add_sub_cancel_left,
      abs_mul, abs_of_pos hr]
    refine ⟨by positivity, ?_, by positivity⟩
    simp only [pairCentre] at hc
    rw [hc]
    linarith
  have := le_abs_of_mem_frontier_box hr
    (show boxPoint r (pairCentre side) 0 ∈ frontier (box r) from ⟨subset_closure hmem, h⟩)
  simp only [boxPoint, pairCentre, mul_zero, add_zero, sub_self, abs_zero, add_sub_cancel_left,
    abs_mul, abs_of_pos hr] at this
  simp only [pairCentre] at hc
  rw [hc] at this
  rcases this with h | h | h <;> linarith

/-- **Close to a centre the sink next to the source consists of rays**, directed towards the
sink and away from the source. -/
theorem exists_ray_of_mem_pairFrames {r : ℝ} (hr : 0 < r)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hz : z ∈ pairFrames n r) (side : Bool)
    (hd : dist z.1 (boxPoint r (pairCentre side) 0) < r * twistScale) :
    ∃ k, ∃ s a : ℝ, 0 ≤ s ∧ z.1 = boxPoint r (pairCentre side) 0 +
        s • (0, Real.cos (spiderAngle (spiderSlope n k)),
          Real.sin (spiderAngle (spiderSlope n k))) ∧ 0 < a ∧
      z.2.1 = ((if side then 1 else -1) * a) • (0, Real.cos (spiderAngle (spiderSlope n k)),
        Real.sin (spiderAngle (spiderSlope n k))) := by
  have hts : twistScale < 1 / 100 :=
    (scaleBelow_lt squashScale_pos).trans (scaleBelow_lt (by norm_num))
  have hts0 := twistScale_pos
  simp only [pairFrames, mem_iUnion] at hz
  obtain ⟨right, i, b, hb, hp, α, β, e, hα, -, hv, -⟩ := hz
  rw [hp] at hd
  simp only [pairBox, boxPoint, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, abs_of_pos hr, mul_lt_mul_iff_right₀ hr] at hd
  obtain ⟨-, hd1, hd2⟩ := hd
  set q := pairPath n right i b with hq
  rw [show (pairCentre side).2 = 0 from rfl, sub_zero] at hd2
  have hsq : (q.1 - (pairCentre side).1) ^ 2 + q.2 ^ 2 < twistScale / 2 := by
    nlinarith [abs_lt.1 hd1, abs_lt.1 hd2, sq_abs (q.1 - (pairCentre side).1), sq_abs q.2,
      abs_nonneg (q.1 - (pairCentre side).1), abs_nonneg q.2]
  have hdist := sq_dist_untwistPlane side (hsq.trans (by linarith))
  rw [hq, (pairPath_facts right i hb).2.2.2, ← hq] at hdist
  have hb2 : (b - (pairCentre side).1) ^ 2 < twistScale / 2 := by
    simp only at hdist
    nlinarith [sq_nonneg (stretch n b * (WebPicture.strandPos n i *
      WebPicture.fan (if right then b - 1 / 2 else -1 / 2 - b)))]
  obtain rfl : right = side := by
    cases right <;> cases side <;>
      simp only [pairDomain, pairCentre, Bool.false_eq_true, if_false, if_true, mem_Icc]
        at hb hb2 ⊢ <;> nlinarith
  set u := if right then b - 1 / 2 else -1 / 2 - b with hu
  have hb' : b = if right then 1 / 2 + u else -1 / 2 - u := by cases right <;> simp [hu]
  have hu2 : 2 * u ^ 2 < twistScale := by
    cases right <;> simp only [hu, pairCentre, Bool.false_eq_true, if_false, if_true] at hb2 ⊢ <;>
      nlinarith
  have hu0 : 0 ≤ u := by
    cases right <;>
      simp only [hu, pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc] at hb ⊢ <;>
      linarith [hb.1, hb.2]
  set k := pairIndex n right i
  set w : ℝ × ℝ × ℝ := (0, Real.cos (spiderAngle (spiderSlope n k)),
    Real.sin (spiderAngle (spiderSlope n k))) with hw
  have harm := spiderArm_pos (spiderSlope n k)
  set sgn : ℝ := if right then 1 else -1 with hsgn
  have hnear : pairBox n r right i =ᶠ[𝓝 b] fun x => boxPoint r (pairCentre right) 0 +
      (r * (sgn * (x - (pairCentre right).1)) / 2 * spiderArm (spiderSlope n k)) • w := by
    have hopen : ∀ᶠ x in 𝓝 b, 2 * (sgn * (x - (pairCentre right).1)) ^ 2 < twistScale := by
      refine Filter.Tendsto.eventually_lt_const ?_ (Continuous.tendsto (by fun_prop) b)
      cases right <;> simp only [hsgn, hu, pairCentre, Bool.false_eq_true, if_false, if_true]
        at hu2 ⊢ <;>
        nlinarith
    filter_upwards [hopen] with x hx
    have e := pairBox_ray r right i hx.le
    cases right <;> simp only [hsgn, pairCentre, Bool.false_eq_true, if_false, if_true] at e ⊢ <;>
      convert e using 3 <;> ring
  have hderiv : deriv (pairBox n r right i) b =
      (r * sgn / 2 * spiderArm (spiderSlope n k)) • w := by
    rw [hnear.deriv_eq]
    have h1 : HasDerivAt (fun x => r * (sgn * (x - (pairCentre right).1)) / 2 *
        spiderArm (spiderSlope n k)) (r * sgn / 2 * spiderArm (spiderSlope n k)) b := by
      refine ((((((hasDerivAt_id b).sub_const _).const_mul sgn).const_mul r).div_const 2).mul_const
        _).congr_deriv ?_
      ring
    exact ((h1.smul_const w).const_add _).deriv
  refine ⟨k, r * u / 2 * spiderArm (spiderSlope n k), α * (r / 2 * spiderArm (spiderSlope n k)),
    by positivity, ?_, by positivity, ?_⟩
  · rw [hp, hb']
    exact pairBox_ray r right i hu2.le
  · rw [hv, hderiv, smul_smul]
    congr 1
    ring

end Skein.SLnCounit

end
