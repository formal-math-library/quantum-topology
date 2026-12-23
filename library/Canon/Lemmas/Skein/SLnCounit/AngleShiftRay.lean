/-
Pictures of legs on rays from the vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftPolar

/-!
# Ray pictures

Rays from the vertex through points of the bottom side of a rectangle below it, turned to the
directions of the half edges between the distances `4` and `5`, form a good picture.  All of them
give the value of the resolved drawing.

## Main definitions

* `Skein.SLnCounit.turnTo`: an angle turned to a direction between the times `4` and `5`.
* `Skein.SLnCounit.rayPicture`, `Skein.SLnCounit.IsRayData`: the pictures and their conditions.

## Main results

* `Skein.SLnCounit.bentVal_rayPicture`: the value bent by a ray picture.
-/

open CategoryTheory Real Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The angle of the ray through the point `(c, -d)`. -/
def rayAngle (c d : ℝ) : ℝ :=
  -(π / 2) + arctan (c / d)

/-- The ray goes through the point. -/
theorem polarPoint_rayAngle {d : ℝ} (hd : 0 < d) (c : ℝ) :
    polarPoint √(c ^ 2 + d ^ 2) (rayAngle c d) = (c, -d) := by
  have h : √(c ^ 2 + d ^ 2) = d * √(1 + (c / d) ^ 2) := by
    rw [show c ^ 2 + d ^ 2 = d ^ 2 * (1 + (c / d) ^ 2) by field_simp; ring,
      sqrt_mul (sq_nonneg d), sqrt_sq hd.le]
  have h0 : (0 : ℝ) < √(1 + (c / d) ^ 2) := sqrt_pos.2 (by positivity)
  refine Prod.ext ?_ ?_
  · simp only [polarPoint, rayAngle, cos_add, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two,
      sin_arctan, h]
    field_simp
    ring
  · simp only [polarPoint, rayAngle, sin_add, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two,
      cos_arctan, h]
    field_simp
    ring

/-- The angle of a ray below the vertex lies in the lower half turn. -/
theorem rayAngle_mem (c d : ℝ) : rayAngle c d ∈ Ioo (-π) 0 := by
  have h := arctan_mem_Ioo (c / d)
  constructor <;> simp only [rayAngle] <;> linarith [h.1, h.2]

/-- The angles of the rays increase with the points. -/
theorem rayAngle_lt {c c' d : ℝ} (hd : 0 < d) (h : c < c') : rayAngle c d < rayAngle c' d :=
  add_lt_add_right (arctan_strictMono (div_lt_div_of_pos_right h hd)) _

/-- The angle `T` turned to `θ` between the times `4` and `5`. -/
def turnTo (θ T s : ℝ) : ℝ :=
  (1 - smoothStep 4 5 s) * T + smoothStep 4 5 s * θ

/-- Up to the time `4` it is not turned. -/
theorem turnTo_of_le (θ T : ℝ) {s : ℝ} (h : s ≤ 4) : turnTo θ T s = T := by
  simp [turnTo, smoothStep_of_le (show (4 : ℝ) < 5 by norm_num) h]

/-- From the time `5` on it is turned. -/
theorem turnTo_of_ge (θ T : ℝ) {s : ℝ} (h : 5 ≤ s) : turnTo θ T s = θ := by
  simp [turnTo, smoothStep_of_ge (show (4 : ℝ) < 5 by norm_num) h]

/-- Combinations keep the order within one turn. -/
theorem combination_lt_turn {t a a' b b' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a < a' ∧ a' < a + 2 * π) (hb : b < b' ∧ b' < b + 2 * π) :
    (1 - t) * a + t * b < (1 - t) * a' + t * b' ∧
      (1 - t) * a' + t * b' < (1 - t) * a + t * b + 2 * π := by
  have h1 := combination_pos (sub_pos.2 ha.1) (sub_pos.2 hb.1) ht
  have h2 := combination_pos (sub_pos.2 ha.2) (sub_pos.2 hb.2) ht
  constructor <;> linarith

/-- Turning keeps the order within one turn. -/
theorem turnTo_lt {θ θ' T T' s : ℝ} (hθ : θ < θ' ∧ θ' < θ + 2 * π)
    (hT : T < T' ∧ T' < T + 2 * π) :
    turnTo θ T s < turnTo θ' T' s ∧ turnTo θ' T' s < turnTo θ T s + 2 * π :=
  combination_lt_turn ⟨smoothStep_nonneg 4 5 s, smoothStep_le_one 4 5 s⟩ hT hθ

/-- A turned angle is smooth. -/
theorem contDiffOn_turnTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℝ)
    {T R : E → ℝ} {A : Set E} (hT : ContDiffOn ℝ ∞ T A) (hR : ContDiffOn ℝ ∞ R A) :
    ContDiffOn ℝ ∞ (fun x => turnTo θ (T x) (R x)) A :=
  ((contDiffOn_const.sub ((contDiff_smoothStep 4 5).comp_contDiffOn hR)).mul hT).add
    (((contDiff_smoothStep 4 5).comp_contDiffOn hR).mul contDiffOn_const)

variable {n : ℕ}

/-- The picture of the rays through the points `c` of the bottom side of the rectangle with the
lower left corner `p` and the sides `w` and `h`. -/
def rayPicture (θ : Fin n → ℝ) (p : ℝ × ℝ) (w h : ℝ) (c : Fin n → ℝ) : LegPicture n where
  corner := p
  width := w
  height := h
  place k := (c k - p.1) / w
  start k := √(c k ^ 2 + p.2 ^ 2)
  curve k s := polarPoint s (turnTo (θ k) (rayAngle (c k) (-p.2)) s)

/-- The rectangle lies below the vertex, at bounded distance, and the points increase. -/
structure IsRayData (p : ℝ × ℝ) (w h : ℝ) (c : Fin n → ℝ) : Prop where
  width_pos : 0 < w
  height_pos : 0 < h
  top : p.2 + h ≤ 0
  bottom : -2 ≤ p.2
  left : -1 ≤ p.1
  right : p.1 + w ≤ 1
  slot_mem : ∀ k, c k ∈ Ioo p.1 (p.1 + w)
  slot_mono : StrictMono c

namespace IsRayData

variable {p : ℝ × ℝ} {w h : ℝ} {c : Fin n → ℝ} (hd : IsRayData p w h c)
include hd

/-- The bottom side is below the vertex. -/
theorem depth_pos : 0 < -p.2 := by linarith [hd.top, hd.height_pos]

/-- The rays start within the distance `3`. -/
theorem start_lt (k : Fin n) : √(c k ^ 2 + p.2 ^ 2) < 3 := by
  have := hd.slot_mem k
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith [this.1, this.2, hd.left, hd.right, hd.bottom, hd.depth_pos]

/-- Convex combinations of data are data. -/
theorem combination {p' : ℝ × ℝ} {w' h' : ℝ} {c' : Fin n → ℝ} (hd' : IsRayData p' w' h' c')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRayData ((1 - t) * p.1 + t * p'.1, (1 - t) * p.2 + t * p'.2) ((1 - t) * w + t * w')
      ((1 - t) * h + t * h') (fun k => (1 - t) * c k + t * c' k) := by
  have h0 := ht.1
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have pos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := fun _ _ ha hb =>
    combination_pos ha hb ht
  have nonneg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ (1 - t) * a + t * b := fun a b ha hb =>
    add_nonneg (mul_nonneg h1 ha) (mul_nonneg h0 hb)
  refine ⟨pos _ _ hd.width_pos hd'.width_pos, pos _ _ hd.height_pos hd'.height_pos, ?_, ?_, ?_,
    ?_, fun k => ⟨?_, ?_⟩, fun k l hkl => ?_⟩
  · dsimp only
    linarith [nonneg _ _ (sub_nonneg.2 hd.top) (sub_nonneg.2 hd'.top)]
  · dsimp only
    linarith [nonneg _ _ (sub_nonneg.2 hd.bottom) (sub_nonneg.2 hd'.bottom)]
  · dsimp only
    linarith [nonneg _ _ (sub_nonneg.2 hd.left) (sub_nonneg.2 hd'.left)]
  · dsimp only
    linarith [nonneg _ _ (sub_nonneg.2 hd.right) (sub_nonneg.2 hd'.right)]
  · dsimp only
    linarith [pos _ _ (sub_pos.2 (hd.slot_mem k).1) (sub_pos.2 (hd'.slot_mem k).1)]
  · dsimp only
    linarith [pos _ _ (sub_pos.2 (hd.slot_mem k).2) (sub_pos.2 (hd'.slot_mem k).2)]
  · linarith [pos _ _ (sub_pos.2 (hd.slot_mono hkl)) (sub_pos.2 (hd'.slot_mono hkl))]

/-- **Ray pictures are good.** -/
theorem isGood {θ : Fin n → ℝ} (hθ : StrictMono θ) (hθ' : ∀ k l, θ l < θ k + 2 * π) :
    (rayPicture θ p w h c).IsGood θ := by
  have hd0 := hd.depth_pos
  have hpt : ∀ k, polarPoint √(c k ^ 2 + p.2 ^ 2) (rayAngle (c k) (-p.2)) = (c k, p.2) :=
    fun k => by simpa using polarPoint_rayAngle hd0 (c k)
  have hsin : ∀ k, sin (rayAngle (c k) (-p.2)) < 0 := fun k => by
    by_contra hle
    have e : √(c k ^ 2 + p.2 ^ 2) * sin (rayAngle (c k) (-p.2)) = p.2 :=
      congrArg Prod.snd (hpt k)
    nlinarith [sqrt_nonneg (c k ^ 2 + p.2 ^ 2)]
  have hbox : ∀ q ∈ unitSquare, -1 ≤ ((rayPicture θ p w h c).box q).1 ∧
      ((rayPicture θ p w h c).box q).1 ≤ 1 ∧ p.2 ≤ ((rayPicture θ p w h c).box q).2 ∧
      ((rayPicture θ p w h c).box q).2 ≤ 0 := by
    rintro q ⟨hq1, hq2⟩
    simp only [LegPicture.box, rayPicture]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [hq1.1, hq1.2, hq2.1, hq2.2, hd.left, hd.right, hd.top, hd.width_pos,
        hd.height_pos]
  refine isGood_of_polar (R := fun _ s => s)
    (T := fun k => turnTo (θ k) (rayAngle (c k) (-p.2))) hd.width_pos hd.height_pos
    (fun k => ?_) (fun k l hkl => ?_) (fun k => ?_) (fun k s => rfl)
    (fun k => ⟨contDiff_id, contDiffOn_univ.1 (contDiffOn_turnTo _ contDiffOn_const contDiffOn_id)⟩) (fun k => ?_) (fun k => ?_)
    (fun k s hs => ⟨rfl, 0, by simp [turnTo_of_ge _ _ hs]⟩) (fun k s hs => ⟨?_, by simp⟩)
    (fun k l s t hkl hs ht e => ?_) (fun k s q hs hq e => ?_) (fun q hq => ?_)
  · have := hd.slot_mem k
    constructor
    · exact div_pos (by linarith [this.1]) hd.width_pos
    · exact (div_lt_one hd.width_pos).2 (by linarith [this.2])
  · exact div_lt_div_of_pos_right (by linarith [hd.slot_mono hkl]) hd.width_pos
  · simp only [rayPicture]
    rw [abs_of_nonneg (sqrt_nonneg _)]
    linarith [hd.start_lt k]
  · simp only [rayPicture, LegPicture.box,
      turnTo_of_le _ _ (show √(c k ^ 2 + p.2 ^ 2) ≤ 4 by linarith [hd.start_lt k]), hpt]
    field_simp [hd.width_pos.ne']
    ring_nf
  · have hev : (fun s => polarPoint s (turnTo (θ k) (rayAngle (c k) (-p.2)) s))
        =ᶠ[𝓝 √(c k ^ 2 + p.2 ^ 2)] fun s => polarPoint s (rayAngle (c k) (-p.2)) := by
      filter_upwards [eventually_lt_nhds (show √(c k ^ 2 + p.2 ^ 2) < 4 by
        linarith [hd.start_lt k])] with s hs
      rw [turnTo_of_le _ _ hs.le]
    simp only [rayPicture]
    rw [hev.deriv_eq,
      (hasDerivAt_polarPoint (R := fun s => s) (hasDerivAt_id _) (hasDerivAt_const _ _)).deriv]
    simpa using hsin k
  · exact lt_of_lt_of_le (sqrt_pos.2 (by nlinarith [sq_nonneg (c k)])) hs
  · obtain rfl : s = t := e
    refine turnTo_lt ⟨hθ hkl, hθ' k l⟩ ⟨rayAngle_lt hd0 (hd.slot_mono hkl), ?_⟩
    linarith [(rayAngle_mem (c k) (-p.2)).1, (rayAngle_mem (c l) (-p.2)).2, pi_pos]
  · obtain ⟨b1, b2, b3, b4⟩ := hbox q hq
    rw [← e] at b1 b2 b3 b4
    simp only [rayPicture] at hs b1 b2 b3 b4 ⊢
    set T := turnTo (θ k) (rayAngle (c k) (-p.2)) s with hT
    have h2 := sq_add_sq_polarPoint s T
    have hs4 : s < 4 := by
      nlinarith [hd.bottom]
    rw [hT, turnTo_of_le _ _ hs4.le] at b3
    refine le_antisymm ?_ hs
    have e' : √(c k ^ 2 + p.2 ^ 2) * sin (rayAngle (c k) (-p.2)) = p.2 :=
      congrArg Prod.snd (hpt k)
    simp only [polarPoint] at b3
    nlinarith [hsin k]
  · obtain ⟨b1, b2, b3, b4⟩ := hbox q hq
    rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith [hd.bottom], by linarith⟩)

end IsRayData

variable {N : Net n} {D : Drawing N} {C : Choice N}

/-- The directions of the legs increase. -/
theorem strictMono_legDirection (hC : C.IsAdapted D) (c : Fin N.vertices) :
    StrictMono (C.legDirection c) := fun k l h =>
  (C.monotone_angle_legOrder c h.le).lt_of_ne
    (hC.window _ _ c (C.legOrder c k).2 (C.legOrder c l).2
      fun e => h.ne ((C.legOrder c).injective (Subtype.ext e))).1

/-- The directions of the legs lie in one turn. -/
theorem legDirection_lt_add (hC : C.IsAdapted D) (c : Fin N.vertices) (k l : Fin n) :
    C.legDirection c l < C.legDirection c k + 2 * π := by
  rcases eq_or_ne k l with rfl | h
  · linarith [pi_pos]
  · have := (hC.window _ _ c (C.legOrder c l).2 (C.legOrder c k).2
      fun e => h.symm ((C.legOrder c).injective (Subtype.ext e))).2
    simp only [Choice.legDirection]
    linarith [(abs_lt.1 this).2]

/-- The picture of a spider is a ray picture. -/
theorem rayPicture_spiderSlope (θ : Fin n → ℝ) :
    rayPicture θ (-1 / 2, -2) 1 1 (spiderSlope n) = spiderPicture θ := by
  simp only [rayPicture, spiderPicture, LegPicture.mk.injEq]
  refine ⟨trivial, trivial, trivial, funext fun k => by ring, funext fun k => ?_,
    funext fun k => funext fun s => ?_⟩
  · rw [spiderArm]
    norm_num
  · rw [turnTo, spiderTurn, rayAngle, spiderAngle, smoothStep]
    norm_num
    ring_nf

/-- The spider's rectangle and points are data. -/
theorem isRayData_spiderSlope :
    IsRayData ((-1 / 2, -2) : ℝ × ℝ) 1 1 (spiderSlope n) := by
  refine ⟨one_pos, one_pos, ?_, le_rfl, ?_, ?_, fun k => ?_, strictMono_spiderSlope n⟩
  · norm_num
  · norm_num
  · norm_num
  · exact ⟨(spiderSlope_mem n k).1, by linarith [(spiderSlope_mem n k).2]⟩

variable {R : Type u} [CommRing R] [NeZero n] (v : Rˣ) {η δ : ℝ} {c : Fin N.vertices}
  {r : Fin N.vertices → ℝ}

/-- **Every ray picture gives the value of the resolved drawing.** -/
theorem bentVal_rayPicture (hB : BentFits D C η c δ r) {p : ℝ × ℝ} {w h : ℝ} {cs : Fin n → ℝ}
    (hd : IsRayData p w h cs) :
    bentVal v D C η c (rayPicture (C.legDirection c) p w h cs) 1 = shapeVal v D C η := by
  have hC := hB.fits.adapted
  let P : ℝ → LegPicture n := fun t => rayPicture (C.legDirection c)
    ((1 - t) * (-1 / 2) + t * p.1, (1 - t) * -2 + t * p.2) ((1 - t) * 1 + t * w)
    ((1 - t) * 1 + t * h) (fun k => (1 - t) * spiderSlope n k + t * cs k)
  have hP : IsSmoothPictureFamily P := by
    have hdata : ∀ t ∈ Icc (0 : ℝ) 1, 0 < -((1 - t) * -2 + t * p.2) := fun t ht =>
      (isRayData_spiderSlope.combination hd ht).depth_pos
    refine ⟨show ContDiffOn ℝ ∞ (fun t : ℝ => ((1 - t) * (-1 / 2) + t * p.1,
      (1 - t) * -2 + t * p.2)) _ by fun_prop,
      show ContDiffOn ℝ ∞ (fun t : ℝ => (1 - t) * 1 + t * w) _ by fun_prop,
      show ContDiffOn ℝ ∞ (fun t : ℝ => (1 - t) * 1 + t * h) _ by fun_prop,
      fun k => ?_, fun k => ?_⟩
    · refine ContDiffOn.sqrt (by fun_prop) fun t ht => ?_
      have := hdata t ht
      nlinarith [sq_nonneg ((1 - t) * spiderSlope n k + t * cs k)]
    · set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
      have hdiv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((1 - q.1) * spiderSlope n k + q.1 * cs k) /
          -((1 - q.1) * -2 + q.1 * p.2)) S :=
        (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          (1 - q.1) * spiderSlope n k + q.1 * cs k).contDiffOn.div (by fun_prop)
            fun q hq => (hdata q.1 hq.1).ne'
      have hang := contDiff_arctan.comp_contDiffOn hdiv
      have hT := contDiffOn_turnTo (C.legDirection c k)
        (contDiffOn_const (c := -(π / 2)).add hang) (contDiff_snd.contDiffOn (s := S))
      exact (contDiff_snd.contDiffOn.mul (contDiff_cos.comp_contDiffOn hT)).prodMk
        (contDiff_snd.contDiffOn.mul (contDiff_sin.comp_contDiffOn hT))
  have key := hB.bentVal_eq_of_family v hP (μ := id) contDiff_id fun t ht =>
    ⟨(isRayData_spiderSlope.combination hd ht).isGood (strictMono_legDirection hC c)
      (legDirection_lt_add hC c), ht⟩
  have h0 : P 0 = spiderPicture (C.legDirection c) := by
    rw [← rayPicture_spiderSlope]
    simp [P]
  have h1 : P 1 = rayPicture (C.legDirection c) p w h cs := by simp [P]
  rw [h0, h1, id, id] at key
  exact key.symm.trans (bentVal_spiderPicture v hB)

end Skein.SLnCounit

end
