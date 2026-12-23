import Canon.Other.Proofs.Lemmas.Analysis.DiscThreePoints
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.StraightFace

/-!
# Straightened faces with prescribed corners

The straightened parametrisation of a face by the disc runs along the first side anticlockwise,
so an automorphism of the disc brings the preimages of the three corners to `-1`, `1` and `i`.

## Main results

* `Canon.IdealTriangulation.exists_normalisedFace`
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology ContDiff

namespace Canon

/-- The place on the line of a point of the circle under the Cayley map at `P`. -/
def circleToLine (P ζ : ℂ) : ℝ := (I * (P + ζ) / (P - ζ)).re

/-- The place on the line is taken back to the point. -/
lemma lineToCircle_circleToLine {P ζ : ℂ} (hP : ‖P‖ = 1) (hζ : ‖ζ‖ = 1) (hne : ζ ≠ P) :
    lineToCircle P (circleToLine P ζ) = ζ := by
  obtain ⟨x, hx⟩ := exists_lineToCircle_eq hP hζ hne
  have h0 : (x : ℂ) + I ≠ 0 := add_I_ne_zero (by simp)
  have h1 : P * ((x : ℂ) - I) = ζ * ((x : ℂ) + I) := (div_eq_iff h0).1 hx
  have h2 : I * (P + ζ) / (P - ζ) = (x : ℂ) := by
    rw [div_eq_iff (sub_ne_zero.2 hne.symm)]
    linear_combination -h1
  rw [circleToLine, h2, ofReal_re]
  exact hx

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A continuous injective map of a compact disc has a continuous inverse on the image. -/
lemma continuousOn_invFunOn_closedBall {F : ℂ → EuclideanSpace ℝ (Fin 2)}
    (hF : ContinuousOn F (closedBall 0 1)) (hFi : InjOn F (closedBall 0 1)) :
    ContinuousOn (invFunOn F (closedBall 0 1)) (F '' closedBall 0 1) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨F '' (closedBall 0 1 ∩ C),
    (((isCompact_closedBall (0 : ℂ) 1).inter_right hC).image_of_continuousOn
      (hF.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨_, ⟨invFunOn_mem hys, hy⟩, invFunOn_eq hys⟩, hys⟩
  · rintro ⟨⟨z, ⟨hz, hzC⟩, rfl⟩, hys⟩
    exact ⟨by rw [mem_preimage, hFi.leftInvOn_invFunOn hz]; exact hzC, hys⟩

/-- A half band read in a parametrisation of the triangle by the disc that is smooth with positive
Jacobian inside has coordinates with positive determinant at the rim. -/
lemma det_fderiv_pos_of_lift_eq {p : Fin T.numFaces × Fin 3} (B : T.HalfBand p)
    {F : ℂ → EuclideanSpace ℝ (Fin 2)}
    (hFi : MapsTo F (ball 0 1) stdTriangleInterior)
    (hFp : ∀ z ∈ ball (0 : ℂ) 1,
      0 < fderiv ℝ F z 1 0 * fderiv ℝ F z I 1 - fderiv ℝ F z I 0 * fderiv ℝ F z 1 1)
    {G : ℂ → ℝ × ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hG : ContDiffAt ℝ ∞ G ζ)
    (hGb : Bijective (fderiv ℝ G ζ))
    (hev : ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ B.lift (G w) = F w) :
    0 < (fderiv ℝ G ζ 1).1 * (fderiv ℝ G ζ I).2 -
      (fderiv ℝ G ζ I).1 * (fderiv ℝ G ζ 1).2 := by
  set d : ℂ → ℝ := fun z => (fderiv ℝ G z 1).1 * (fderiv ℝ G z I).2 -
    (fderiv ℝ G z I).1 * (fderiv ℝ G z 1).2
  have hdc : ContinuousAt d ζ := by
    have hc : ContinuousAt (fderiv ℝ G) ζ := (hG.fderiv_right (m := 0) (by simp)).continuousAt
    exact ((hc.clm_apply continuousAt_const).fst.mul (hc.clm_apply continuousAt_const).snd).sub
      ((hc.clm_apply continuousAt_const).fst.mul (hc.clm_apply continuousAt_const).snd)
  have hne : d ζ ≠ 0 := by
    intro h0
    set L := fderiv ℝ G ζ
    have hk : ∀ a b : ℝ, L ((a : ℂ) + b * I) = a • L 1 + b • L I := fun a b => by
      rw [← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one]
    have h0' : (L 1).1 * (L I).2 - (L I).1 * (L 1).2 = 0 := h0
    have h₁ := hGb.1 (a₁ := ((L I).2 : ℂ) + (-(L 1).2 : ℝ) * I) (a₂ := 0) (by
      rw [hk, map_zero]
      exact Prod.ext (by simp; linarith) (by simp; ring))
    have h₂ := hGb.1 (a₁ := (((L I).1 : ℝ) : ℂ) + (-(L 1).1 : ℝ) * I) (a₂ := 0) (by
      rw [hk, map_zero]
      exact Prod.ext (by simp; ring) (by simp; linarith))
    have e₁ := congrArg Complex.im h₁
    have e₂ := congrArg Complex.im h₂
    simp at e₁ e₂
    have : L 1 = 0 := Prod.ext e₂ e₁
    exact one_ne_zero (hGb.1 (this.trans (map_zero L).symm))
  refine lt_of_le_of_ne ?_ (Ne.symm hne)
  by_contra hneg
  obtain ⟨O, hO, hζO, hOs⟩ := mem_nhdsWithin.1 hev
  have hnear : ∀ᶠ w in 𝓝 ζ, w ∈ O ∧ d w < 0 ∧ ContDiffAt ℝ 1 G w :=
    (hO.eventually_mem hζO).and ((hdc.eventually_lt_const (not_le.1 hneg)).and
      ((hG.of_le (by simp)).eventually (by simp)))
  obtain ⟨z, hz, hzb⟩ := mem_closure_iff_nhds.1 (show ζ ∈ closure (ball (0 : ℂ) 1) by
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, hζ]) _ hnear
  obtain ⟨hzO, hdz, hGz⟩ := hz
  have hzN : O ∩ ball 0 1 ∈ 𝓝 z := (hO.inter isOpen_ball).mem_nhds ⟨hzO, hzb⟩
  obtain ⟨hz0, hzl⟩ := hOs ⟨hzO, ball_subset_closedBall hzb⟩
  have hpos : 0 < (G z).2 := hz0.lt_of_ne fun h0 => by
    have hs := B.lift_mem_side (G z).1
    rw [show ((G z).1, (0 : ℝ)) = G z from Prod.ext rfl h0, hzl] at hs
    exact (stdTriangleSide_subset_boundary _ hs).2 (hFi hzb)
  obtain ⟨hls, hlp⟩ := B.contDiffAt_lift hpos
  have hd : HasFDerivAt F ((fderiv ℝ B.lift (G z)).comp (fderiv ℝ G z)) z :=
    ((hls.differentiableAt (by simp)).hasFDerivAt.comp z
      (hGz.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem hzN fun w hw => (hOs ⟨hw.1, ball_subset_closedBall hw.2⟩).2.symm)
  have hp := hFp z hzb
  rw [hd.fderiv] at hp
  set A := fderiv ℝ B.lift (G z)
  set K := fderiv ℝ G z
  have hA : ∀ v : ℝ × ℝ, A v = v.1 • A (1, 0) + v.2 • A (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  simp only [ContinuousLinearMap.comp_apply, hA (K 1), hA (K I), PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp
  nlinarith [mul_neg_of_neg_of_pos (show d z < 0 from hdz) hlp]

/-- A face has a parametrisation of its triangle by the disc, smooth with positive Jacobian inside
and, in the coordinates of given half bands, up to the open sides, which takes `-1`, `1`, `i` to
the corners. -/
theorem exists_normalisedFace (f : Fin T.numFaces) (B : ∀ m : Fin 3, T.HalfBand (f, m)) :
    ∃ F : ℂ → EuclideanSpace ℝ (Fin 2), ContinuousOn F (closedBall 0 1) ∧
      InjOn F (closedBall 0 1) ∧ F '' ball 0 1 = stdTriangleInterior ∧
      F '' closedBall 0 1 = stdTriangle ∧ F (-1) = stdTriangleVertex 0 ∧
      F 1 = stdTriangleVertex 1 ∧ F I = stdTriangleVertex 2 ∧ ContDiffOn ℝ ∞ F (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Bijective (fderiv ℝ F z) ∧
        0 < fderiv ℝ F z 1 0 * fderiv ℝ F z I 1 - fderiv ℝ F z I 0 * fderiv ℝ F z 1 1) ∧
      ∀ m s ζ, ‖ζ‖ = 1 → F ζ = (B m).lift (s, 0) →
        ∃ G : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ G ζ ∧ G ζ = (s, 0) ∧ Bijective (fderiv ℝ G ζ) ∧
          ∀ᶠ w in 𝓝[closedBall 0 1] ζ, 0 ≤ (G w).2 ∧ (B m).lift (G w) = F w := by
  obtain ⟨F₀, hc, hi, him, hcl, hd, hdet, hG⟩ := T.exists_straightFace f B
  set Φ := invFunOn F₀ (closedBall (0 : ℂ) 1)
  have hΦc : ContinuousOn Φ stdTriangle := hcl ▸ continuousOn_invFunOn_closedBall hc hi
  have hΦ : ∀ y ∈ stdTriangle, Φ y ∈ closedBall (0 : ℂ) 1 ∧ F₀ (Φ y) = y := fun y hy => by
    rw [← hcl] at hy
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hFi : MapsTo F₀ (ball 0 1) stdTriangleInterior := fun z hz => him ▸ mem_image_of_mem _ hz
  have hrim : ∀ y ∈ stdTriangle \ stdTriangleInterior, ‖Φ y‖ = 1 := fun y hy =>
    le_antisymm (mem_closedBall_zero_iff.1 (hΦ y hy.1).1) (not_lt.1 fun h =>
      hy.2 ((hΦ y hy.1).2 ▸ hFi (mem_ball_zero_iff.2 h)))
  set P := Φ (stdTriangleVertex 2)
  have hP : ‖P‖ = 1 := hrim _ (stdTriangleVertex_mem_boundary 2)
  have hneP : ∀ y ∈ stdTriangle, y ≠ stdTriangleVertex 2 → Φ y ≠ P := fun y hy hne e =>
    hne (by rw [← (hΦ y hy).2, e, (hΦ _ (stdTriangleVertex_mem 2)).2])
  -- the place on the line of the first side
  obtain ⟨θ, hθc, hθm, hθr, hθe⟩ := (B 0).exists_lift_line
  have hside : ∀ s, (B 0).lift (s, 0) ∈ stdTriangle \ stdTriangleInterior ∧
      (B 0).lift (s, 0) ≠ stdTriangleVertex 2 := fun s =>
    ⟨stdTriangleSide_subset_boundary _ ((B 0).lift_mem_side s),
      fun e => stdTriangleVertex_notMem_side _ _ (e ▸ (B 0).lift_mem_side s)⟩
  set ζ : ℝ → ℂ := fun s => Φ ((B 0).lift (s, 0))
  have hζn : ∀ s, ‖ζ s‖ = 1 := fun s => hrim _ (hside s).1
  have hζP : ∀ s, ζ s ≠ P := fun s => hneP _ (hside s).1.1 (hside s).2
  have hζc : Continuous ζ := hΦc.comp_continuous
    ((B 0).continuousOn_lift.comp_continuous (by fun_prop) fun s => (le_refl (0 : ℝ) :))
    fun s => (hside s).1.1
  have hline : ∀ z : ℂ, ‖z‖ = 1 → z ≠ P → lineToCircle P (circleToLine P z) = z :=
    fun z hz hne => lineToCircle_circleToLine hP hz hne
  have hcirc : ∀ z : ℂ, z ≠ P → ContinuousAt (circleToLine P) z := fun z hne =>
    continuous_re.continuousAt.comp ((continuousAt_const.mul
      (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.2 hne.symm))
  set x : ℝ → ℝ := fun s => circleToLine P (ζ s)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun s =>
    (hcirc _ (hζP s)).comp hζc.continuousAt
  have hxi : Injective x := fun s t h => by
    have e : ζ s = ζ t := by
      rw [← hline _ (hζn s) (hζP s), ← hline _ (hζn t) (hζP t)]
      exact congrArg (fun r : ℝ => lineToCircle P r) h
    have e' := congrArg F₀ e
    rw [(hΦ _ (hside s).1.1).2, (hΦ _ (hside t).1.1).2] at e'
    exact congrArg Prod.fst ((B 0).injOn_lift
      (show ((s, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
      (show ((t, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :)) e')
  have hmono : StrictMono x := by
    refine (hxc.strictMono_of_inj hxi).resolve_right fun hanti => ?_
    obtain ⟨G, hGev, hG0, hGb, hev⟩ := hG 0 0 (ζ 0) (hζn 0) (hΦ _ (hside 0).1.1).2
    have hGs := hGev.self_of_nhds
    have hLdet := det_fderiv_pos_of_lift_eq (B 0) hFi (fun z hz => (hdet z hz).2) (hζn 0)
      hGs hGb hev
    set L := fderiv ℝ G (ζ 0)
    set y₀ := x 0
    have hy₀ : lineToCircle P (y₀ : ℂ) = ζ 0 := hline _ (hζn 0) (hζP 0)
    obtain ⟨d, hd0, hdd⟩ := hasDerivAt_lineToCircle hP (u := (y₀ : ℂ)) (by simp)
    have hcayley : ∀ (v : ℂ) (t : ℝ), t = 0 →
        HasDerivAt (fun t : ℝ => G (lineToCircle P ((y₀ : ℂ) + t * v))) (L (v * d)) t := by
      rintro v _ rfl
      have h1 : HasDerivAt (fun t : ℝ => (y₀ : ℂ) + t * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (y₀ : ℂ)
      have h2 : HasDerivAt (fun t : ℝ => lineToCircle P ((y₀ : ℂ) + t * v)) (v * d) 0 := by
        have h := (show HasDerivAt (lineToCircle P) d ((y₀ : ℂ) + ((0 : ℝ) : ℂ) * v) by
          simpa using hdd).scomp (0 : ℝ) h1
        simpa [Function.comp_def, smul_eq_mul] using h
      exact HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ)
        (by simpa [hy₀] using (hGs.differentiableAt (by simp)).hasFDerivAt) h2
    have hclose : ∀ v : ℂ, Tendsto (fun t : ℝ => lineToCircle P ((y₀ : ℂ) + t * v)) (𝓝 0)
        (𝓝 (ζ 0)) := fun v => by
      have h1 : Tendsto (fun t : ℝ => (y₀ : ℂ) + t * v) (𝓝 0) (𝓝 (y₀ : ℂ)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      rw [← hy₀]
      exact hdd.continuousAt.tendsto.comp h1
    have htan : (L d).2 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (G (lineToCircle P ((y₀ : ℂ) + t * 1))).2)
          (L (1 * d)).2 0 :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hcayley 1 0 rfl)
      have h2 : (fun t : ℝ => (G (lineToCircle P ((y₀ : ℂ) + t * 1))).2) =ᶠ[𝓝 0]
          fun _ => (0 : ℝ) := by
        have hmem : ∀ t : ℝ, ‖lineToCircle P ((y₀ : ℂ) + t * 1)‖ = 1 := fun t =>
          (norm_lineToCircle hP (u := (y₀ : ℂ) + t * 1) (by simp)).2 (by simp)
        filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hclose 1, Eventually.of_forall fun t =>
          mem_closedBall_zero_iff.2 (hmem t).le⟩).eventually hev] with t ⟨h0, hl⟩
        by_contra hne
        have h' := ((B 0).lift_mem_sector (lt_of_le_of_ne h0 (Ne.symm hne))).1
        rw [hl, ← him] at h'
        obtain ⟨z, hz, hze⟩ := h'
        rw [hi (ball_subset_closedBall hz) (mem_closedBall_zero_iff.2 (hmem t).le) hze,
          mem_ball_zero_iff, hmem t] at hz
        exact hz.false
      simpa using (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hnor : 0 ≤ (L (I * d)).2 := by
      refine ge_of_tendsto (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hcayley I 0 rfl)).hasDerivWithinAt (s := Ioi 0) |> fun h =>
          (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h) ?_
      have hcl' : Tendsto (fun t : ℝ => lineToCircle P ((y₀ : ℂ) + t * I)) (𝓝[>] 0)
          (𝓝[closedBall 0 1] (ζ 0)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hclose I).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => mem_closedBall_zero_iff.2
            ((norm_lineToCircle hP (u := (y₀ : ℂ) + t * I) (by simp [ht.le])).1 (by simp [ht])).le⟩
      filter_upwards [hcl'.eventually hev, self_mem_nhdsWithin] with t h0 ht
      have h00 : (G (lineToCircle P ((y₀ : ℂ) + ((0 : ℝ) : ℂ) * I))).2 = 0 := by
        simp [hy₀, hG0]
      simp only [slope_def_field, Function.comp_apply, ContinuousLinearMap.coe_snd', sub_zero, h00]
      exact div_nonneg h0.1 (le_of_lt ht)
    have hdetd : 0 < (L d).1 * (L (I * d)).2 - (L (I * d)).1 * (L d).2 := by
      have hk : ∀ z : ℂ, L z = z.re • L 1 + z.im • L I := fun z => by
        rw [← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one, re_add_im]
      rw [hk d, hk (I * d)]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_re,
        mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
      nlinarith [mul_pos (normSq_pos.2 hd0) hLdet, normSq_apply d]
    have hLd : 0 < (L d).1 := by
      rw [htan, mul_zero, sub_zero] at hdetd
      exact (pos_iff_pos_of_mul_pos hdetd).2 (hnor.lt_of_ne fun h => by
        rw [← h, mul_zero] at hdetd; exact hdetd.false)
    have hslope := hasDerivAt_iff_tendsto_slope.1
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hcayley 1 0 rfl))
    have hback : ∀ᶠ s in 𝓝 0, G (ζ s) = (s, 0) := by
      filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hζc.tendsto 0, Eventually.of_forall fun s =>
        mem_closedBall_zero_iff.2 (hζn s).le⟩).eventually hev] with s ⟨h0, hl⟩
      exact (B 0).injOn_lift h0 (show ((s, 0) : ℝ × ℝ) ∈ {z | 0 ≤ z.2} from (le_refl (0 : ℝ) :))
        (hl.trans (hΦ _ (hside s).1.1).2)
    have hxlim : Tendsto (fun s => x s - y₀) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs =>
        sub_ne_zero.2 fun e => (show (0 : ℝ) < s from hs).ne' (hxi e)⟩
      exact (tendsto_sub_nhds_zero_iff.2 (hxc.tendsto 0)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := (((hxlim.eventually (hslope.eventually_const_lt
      (show (0 : ℝ) < (L (1 * d)).1 by simpa using hLd))).and
      (hback.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    have hs0' : (0 : ℝ) < s := hs0
    have e1 : lineToCircle P ((y₀ : ℂ) + ((x s - y₀ : ℝ) : ℂ) * 1) = ζ s := by
      rw [mul_one, ofReal_sub, add_sub_cancel]
      exact hline _ (hζn s) (hζP s)
    have e0 : lineToCircle P ((y₀ : ℂ) + ((0 : ℝ) : ℂ) * 1) = ζ 0 := by simp [hy₀]
    simp only [slope_def_field, Function.comp_apply, ContinuousLinearMap.coe_fst', e1, e0, hs2,
      hG0, sub_zero] at hs1
    have hlt : x s - y₀ < 0 := sub_neg.2 (hanti hs0')
    exact (div_neg_of_pos_of_neg hs0' hlt).not_gt hs1
  -- the corners of the first side
  have hlim : ∀ {l : Filter ℝ} {k : Fin 3},
      Tendsto (fun s => (B 0).lift (s, 0)) l (𝓝 (stdTriangleVertex k)) → k ≠ 2 →
      Tendsto x l (𝓝 (circleToLine P (Φ (stdTriangleVertex k)))) := fun {l k} h hk =>
    (hcirc _ (hneP _ (stdTriangleVertex_mem k) fun e => hk (injective_stdTriangleVertex e))).tendsto
      |>.comp ((hΦc _ (stdTriangleVertex_mem k)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun s => (hside s).1.1⟩))
  have haxis : ∀ l : Filter ℝ, Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) l (l ×ˢ 𝓟 (Ici (0 : ℝ))) :=
    fun l => tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => le_refl (0 : ℝ)))
  have hx0 := hlim (k := 0) ((B 0).tendsto_lift.1.comp (haxis atBot)) (by decide)
  have hx1 := hlim (k := 1) ((B 0).tendsto_lift.2.comp (haxis atTop)) (by decide)
  have hlt : circleToLine P (Φ (stdTriangleVertex 0)) <
      circleToLine P (Φ (stdTriangleVertex 1)) :=
    (hmono.monotone.le_of_tendsto hx0 (-1)).trans_lt
      ((hmono (by norm_num : (-1 : ℝ) < 1)).trans_le (hmono.monotone.ge_of_tendsto hx1 1))
  obtain ⟨M, hMb, hMi, hMs, hM0, hM1, hM2, hMd⟩ := exists_discAutomorphism hP hlt
  have hvert : ∀ k : Fin 3, k ≠ 2 →
      lineToCircle P (circleToLine P (Φ (stdTriangleVertex k))) = Φ (stdTriangleVertex k) :=
    fun k hk => hline _ (hrim _ (stdTriangleVertex_mem_boundary k))
      (hneP _ (stdTriangleVertex_mem k) fun e => hk (injective_stdTriangleVertex e))
  have hMball : M '' ball (0 : ℂ) 1 = ball 0 1 := by
    refine subset_antisymm hMi.image_subset fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hMb.surjOn (ball_subset_closedBall hy)
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => ?_), rfl⟩
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 (hMs (mem_sphere_zero_iff_norm.2 e))] at hy
    exact hy.false
  refine ⟨F₀ ∘ M, hc.comp (fun z hz => (hMd z hz).1.continuousAt.continuousWithinAt) hMb.mapsTo,
    hi.comp hMb.injOn hMb.mapsTo, by rw [image_comp, hMball, him],
    by rw [image_comp, hMb.image_eq, hcl], ?_, ?_, ?_, ?_, fun z hz => ?_, fun m s z hz hzF => ?_⟩
  · rw [comp_apply, hM0, hvert 0 (by decide), (hΦ _ (stdTriangleVertex_mem 0)).2]
  · rw [comp_apply, hM1, hvert 1 (by decide), (hΦ _ (stdTriangleVertex_mem 1)).2]
  · rw [comp_apply, hM2, (hΦ _ (stdTriangleVertex_mem 2)).2]
  · exact hd.comp (fun z hz => (hMd z (ball_subset_closedBall hz)).1.contDiffWithinAt) hMi
  · obtain ⟨hbi, hp⟩ := hdet (M z) (hMi hz)
    obtain ⟨-, d, hd0, hdd⟩ := hMd z (ball_subset_closedBall hz)
    set A := fderiv ℝ F₀ (M z)
    have hchain : HasFDerivAt (F₀ ∘ M)
        (A.comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)) z :=
      ((hd.contDiffAt (isOpen_ball.mem_nhds (hMi hz))).differentiableAt
        (by simp)).hasFDerivAt.comp z (hdd.hasFDerivAt.restrictScalars ℝ)
    rw [hchain.fderiv]
    refine ⟨hbi.comp ⟨fun u v h => mul_right_cancel₀ hd0 (by simpa using h),
      fun v => ⟨v / d, by simp [hd0]⟩⟩, ?_⟩
    have hk : ∀ v : ℂ, A v = v.re • A 1 + v.im • A I := fun v => by
      rw [← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one, re_add_im]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    rw [hk d, hk (I * d)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_re, mul_im, I_re, I_im, zero_mul,
      one_mul, zero_sub, zero_add]
    nlinarith [mul_pos (normSq_pos.2 hd0) hp, normSq_apply d]
  · have hzm : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨G, hGev, hGζ, hGb, hev⟩ := hG m s (M z)
      (mem_sphere_zero_iff_norm.1 (hMs (mem_sphere_zero_iff_norm.2 hz))) hzF
    have hGs := hGev.self_of_nhds
    obtain ⟨hMc, d, hd0, hdd⟩ := hMd z hzm
    refine ⟨G ∘ M, hGs.comp z hMc, hGζ, ?_, ?_⟩
    · rw [((hGs.differentiableAt (by simp)).hasFDerivAt.comp z
        (hdd.hasFDerivAt.restrictScalars ℝ)).fderiv]
      exact hGb.comp ⟨fun u v h => mul_right_cancel₀ hd0 (by simpa using h),
        fun v => ⟨v / d, by simp [hd0]⟩⟩
    · exact (tendsto_nhdsWithin_iff.2 ⟨hMc.continuousAt.continuousWithinAt.tendsto,
        eventually_nhdsWithin_of_forall fun w hw => hMb.mapsTo hw⟩).eventually hev

end IdealTriangulation

end Canon

end
