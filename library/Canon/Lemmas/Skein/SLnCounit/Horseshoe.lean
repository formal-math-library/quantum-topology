/-
The bent cube of the relation of a sink next to a source.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.Skein.SLnCounit.InteriorScales

/-!
# The horseshoe

A profile bends the strip along the first axis of the plane into a horseshoe: both ends of the
axis go downwards, and the line at the height `t` goes to the verticals `±(1 + t/4)` outside
`(-1, 1)`. The inverse map, in a small box, is an embedded cube of the thickened square through
whose bottom the horizontal lines of the box leave vertically.

## Main definitions

* `Skein.SLnCounit.BendProfile`: profiles, closed under mixing.
* `Skein.SLnCounit.flatProfile`, `Skein.SLnCounit.turnProfile`: the one that is flat at the
  vertices `±1/2`, and the one of turns.
* `Skein.SLnCounit.bend`: the horseshoe, with an amount `s` of forgetting the heights.
* `Skein.SLnCounit.horseCube`: the cube.

## Main results

* `Skein.SLnCounit.BendProfile.eq_of_bend_eq`: the horseshoe is injective.
* `Skein.SLnCounit.isSurfaceCube_horseCube`, `Skein.SLnCounit.bend_horseMap`: the cube.
-/

open Set Real RibbonGraphB TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-! ### Profiles -/

/-- The profile of a horseshoe: the first coordinate `side` and the drop `drop`, functions of the
first coordinate, equal to the sign and to the absolute value outside `(-1, 1)`. -/
structure BendProfile where
  /-- The side. -/
  side : ℝ → ℝ
  /-- The drop. -/
  drop : ℝ → ℝ
  contDiff_side : ContDiff ℝ ∞ side
  contDiff_drop : ContDiff ℝ ∞ drop
  side_zero : side 0 = 0
  side_pos : ∀ b, 0 < b → 0 < side b
  side_neg : ∀ b, b < 0 → side b < 0
  deriv_side_nonneg : ∀ b, 0 ≤ deriv side b
  drop_zero : drop 0 = 0
  mul_deriv_drop_nonneg : ∀ b, 0 ≤ b * deriv drop b
  strict : ∀ b, 0 < deriv side b ∨ 0 < b * deriv drop b
  of_one_le : ∀ b, 1 ≤ b → side b = 1 ∧ drop b = b
  of_le_neg_one : ∀ b, b ≤ -1 → side b = -1 ∧ drop b = -b

namespace BendProfile

variable (P : BendProfile)

/-- To the right the drop increases. -/
theorem monotoneOn_drop : MonotoneOn P.drop (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) P.contDiff_drop.continuous.continuousOn
    (P.contDiff_drop.differentiable (by simp)).differentiableOn fun b hb => by
      rw [interior_Ici] at hb
      exact nonneg_of_mul_nonneg_right (P.mul_deriv_drop_nonneg b) hb

/-- To the left the drop decreases. -/
theorem antitoneOn_drop : AntitoneOn P.drop (Iic 0) :=
  antitoneOn_of_deriv_nonpos (convex_Iic 0) P.contDiff_drop.continuous.continuousOn
    (P.contDiff_drop.differentiable (by simp)).differentiableOn fun b hb => by
      rw [interior_Iic] at hb
      exact nonpos_of_mul_nonneg_right (P.mul_deriv_drop_nonneg b) hb
where
  nonpos_of_mul_nonneg_right {a x : ℝ} (h : 0 ≤ a * x) (ha : a < 0) : x ≤ 0 := by
    by_contra hx
    nlinarith [mul_neg_of_neg_of_pos ha (not_le.1 hx)]

/-- The drop is not negative. -/
theorem drop_nonneg (b : ℝ) : 0 ≤ P.drop b := by
  rcases le_total 0 b with h | h
  · exact P.drop_zero ▸ P.monotoneOn_drop self_mem_Ici h h
  · exact P.drop_zero ▸ P.antitoneOn_drop h self_mem_Iic h

/-- The drop is at most `1` or the absolute value. -/
theorem drop_le (b : ℝ) : P.drop b ≤ max 1 |b| := by
  rcases le_or_gt 1 b with h | h
  · rw [(P.of_one_le b h).2]
    exact (le_abs_self b).trans (le_max_right _ _)
  rcases le_or_gt b (-1) with h' | h'
  · rw [(P.of_le_neg_one b h').2]
    exact (neg_le_abs b).trans (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  rcases le_total 0 b with h0 | h0
  · exact (P.monotoneOn_drop h0 (show (0 : ℝ) ≤ 1 by norm_num) h.le).trans
      (P.of_one_le 1 le_rfl).2.le
  · refine (P.antitoneOn_drop (show (-1 : ℝ) ≤ 0 by norm_num) h0 h'.le).trans ?_
    rw [(P.of_le_neg_one (-1) le_rfl).2, neg_neg]

/-- The side increases. -/
theorem monotone_side : Monotone P.side :=
  monotone_of_deriv_nonneg (P.contDiff_side.differentiable (by simp)) P.deriv_side_nonneg

/-- The side lies in `[-1, 1]`. -/
theorem abs_side_le (b : ℝ) : |P.side b| ≤ 1 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have := P.monotone_side (min_le_left b (-1))
    rwa [(P.of_le_neg_one _ (min_le_right _ _)).1] at this
  · have := P.monotone_side (le_max_left b 1)
    rwa [(P.of_one_le _ (le_max_right _ _)).1] at this

/-- The side and the derivative of the drop have one sign. -/
theorem side_mul_deriv_drop (b : ℝ) : 0 ≤ P.side b * deriv P.drop b ∧
    (0 < b * deriv P.drop b → 0 < P.side b * deriv P.drop b) := by
  have h := P.mul_deriv_drop_nonneg b
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hs := P.side_neg b hb
    exact ⟨mul_nonneg_of_nonpos_of_nonpos hs.le (antitoneOn_drop.nonpos_of_mul_nonneg_right h hb),
      fun h' => mul_pos_of_neg_of_neg hs (neg_of_mul_pos_right h' hb.le)⟩
  · simp [P.side_zero]
  · have hs := P.side_pos b hb
    exact ⟨mul_nonneg hs.le (nonneg_of_mul_nonneg_right h hb),
      fun h' => mul_pos hs (pos_of_mul_pos_right h' hb.le)⟩

/-- **Mixing profiles.** -/
def mix (Q : BendProfile) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : BendProfile where
  side b := (1 - s) * P.side b + s * Q.side b
  drop b := (1 - s) * P.drop b + s * Q.drop b
  contDiff_side := (contDiff_const.mul P.contDiff_side).add (contDiff_const.mul Q.contDiff_side)
  contDiff_drop := (contDiff_const.mul P.contDiff_drop).add (contDiff_const.mul Q.contDiff_drop)
  side_zero := by simp [P.side_zero, Q.side_zero]
  side_pos b hb := by
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · simpa using P.side_pos b hb
    · nlinarith [mul_pos h (Q.side_pos b hb), mul_nonneg (sub_nonneg.2 hs.2) (P.side_pos b hb).le]
  side_neg b hb := by
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · simpa using P.side_neg b hb
    · nlinarith [mul_neg_of_pos_of_neg h (Q.side_neg b hb),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) (P.side_neg b hb).le]
  deriv_side_nonneg b := by
    rw [(hderiv P.contDiff_side Q.contDiff_side s b).deriv]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (P.deriv_side_nonneg b))
      (mul_nonneg hs.1 (Q.deriv_side_nonneg b))
  drop_zero := by simp [P.drop_zero, Q.drop_zero]
  mul_deriv_drop_nonneg b := by
    rw [(hderiv P.contDiff_drop Q.contDiff_drop s b).deriv, mul_add, mul_left_comm b, mul_left_comm b]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (P.mul_deriv_drop_nonneg b))
      (mul_nonneg hs.1 (Q.mul_deriv_drop_nonneg b))
  strict b := by
    rw [(hderiv P.contDiff_side Q.contDiff_side s b).deriv,
      (hderiv P.contDiff_drop Q.contDiff_drop s b).deriv, mul_add, mul_left_comm b,
      mul_left_comm b]
    have hP1 := mul_nonneg (sub_nonneg.2 hs.2) (P.deriv_side_nonneg b)
    have hQ1 := mul_nonneg hs.1 (Q.deriv_side_nonneg b)
    have hP2 := mul_nonneg (sub_nonneg.2 hs.2) (P.mul_deriv_drop_nonneg b)
    have hQ2 := mul_nonneg hs.1 (Q.mul_deriv_drop_nonneg b)
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · simpa using P.strict b
    · rcases Q.strict b with h' | h'
      · exact Or.inl (by linarith [mul_pos h h'])
      · exact Or.inr (by linarith [mul_pos h h'])
  of_one_le b hb := by
    simp only [(P.of_one_le b hb).1, (P.of_one_le b hb).2, (Q.of_one_le b hb).1,
      (Q.of_one_le b hb).2]
    constructor <;> ring
  of_le_neg_one b hb := by
    simp only [(P.of_le_neg_one b hb).1, (P.of_le_neg_one b hb).2, (Q.of_le_neg_one b hb).1,
      (Q.of_le_neg_one b hb).2]
    constructor <;> ring
where
  hderiv {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s b : ℝ) :
      HasDerivAt (fun b => (1 - s) * f b + s * g b) ((1 - s) * deriv f b + s * deriv g b) b :=
    ((hf.differentiable (by simp) b).hasDerivAt.const_mul _).add
      ((hg.differentiable (by simp) b).hasDerivAt.const_mul _)

end BendProfile

/-- The side of width `w`: an odd increasing step from `-1` to `1`. -/
def bendSide (w b : ℝ) : ℝ :=
  2 * smoothStep (-w) w b - 1

/-- The derivative of a side. -/
theorem hasDerivAt_bendSide (w b : ℝ) :
    HasDerivAt (bendSide w) (2 * deriv (smoothStep (-w) w) b) b :=
  ((((contDiff_smoothStep _ _).differentiable (by simp) b).hasDerivAt).const_mul 2).sub_const 1

/-- A side is smooth. -/
theorem contDiff_bendSide (w : ℝ) : ContDiff ℝ ∞ (bendSide w) :=
  (contDiff_const.mul (contDiff_smoothStep _ _)).sub contDiff_const

/-- A side is strictly increasing where it moves. -/
theorem deriv_bendSide_pos {w b : ℝ} (hb : |b| < w) : 0 < deriv (bendSide w) b := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hb
  rw [(hasDerivAt_bendSide w b).deriv]
  refine mul_pos two_pos ?_
  have hd : HasDerivAt (smoothStep (-w) w)
      (deriv smoothTransition ((b - -w) / (w - -w)) * (1 / (w - -w))) b :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp b
      (((hasDerivAt_id b).sub_const (-w)).div_const (w - -w))
  rw [hd.deriv]
  exact mul_pos (deriv_smoothTransition_pos ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩) (div_pos one_pos (by linarith))

/-- A side is not decreasing. -/
theorem deriv_bendSide_nonneg {w : ℝ} (hw : 0 < w) (b : ℝ) : 0 ≤ deriv (bendSide w) b := by
  rw [(hasDerivAt_bendSide w b).deriv]
  exact mul_nonneg two_pos.le (deriv_smoothStep_nonneg (by linarith) b)

/-- The middle and the signs of a side. -/
theorem bendSide_sign {w : ℝ} (hw : 0 < w) : bendSide w 0 = 0 ∧
    (∀ b, 0 < b → 0 < bendSide w b) ∧ ∀ b, b < 0 → bendSide w b < 0 := by
  have h0 : bendSide w 0 = 0 := by
    have := smoothTransition_half
    simp only [bendSide, smoothStep]
    rw [show (0 - -w) / (w - -w) = 1 / 2 by field_simp; ring, this]
    norm_num
  have hmono : StrictMonoOn (bendSide w) (Icc (-w) w) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_bendSide w).continuous.continuousOn
      fun b hb => by
        rw [interior_Icc] at hb
        exact deriv_bendSide_pos (abs_lt.2 hb)
  have hm : Monotone (bendSide w) :=
    monotone_of_deriv_nonneg ((contDiff_bendSide w).differentiable (by simp))
      (deriv_bendSide_nonneg hw)
  refine ⟨h0, fun b hb => ?_, fun b hb => ?_⟩
  · have := hmono ⟨by linarith, hw.le⟩ ⟨by linarith [lt_min hb hw], min_le_right b w⟩
      (lt_min hb hw)
    exact (h0 ▸ this).trans_le (hm (min_le_left _ _))
  · have := hmono ⟨le_max_right b (-w), by linarith [max_lt hb (neg_lt_zero.2 hw)]⟩
      ⟨by linarith, hw.le⟩ (max_lt hb (neg_lt_zero.2 hw))
    exact (hm (le_max_left _ _)).trans_lt (h0 ▸ this)
where
  smoothTransition_half : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    field_simp
    ring

/-- From its width on a side is `1`. -/
theorem bendSide_of_le {w b : ℝ} (hw : 0 < w) (hb : w ≤ b) : bendSide w b = 1 := by
  norm_num [bendSide, smoothStep_of_ge (show -w < w by linarith) hb]

/-- Up to minus its width a side is `-1`. -/
theorem bendSide_of_le_neg {w b : ℝ} (hw : 0 < w) (hb : b ≤ -w) : bendSide w b = -1 := by
  norm_num [bendSide, smoothStep_of_le (show -w < w by linarith) hb]

/-- The drop of a turn is `b * side`, with derivative of the sign of `b`. -/
theorem deriv_turnDrop {w : ℝ} (hw : 0 < w) (b : ℝ) :
    HasDerivAt (fun b => b * bendSide w b) (bendSide w b + b * deriv (bendSide w) b) b ∧
      0 ≤ b * (bendSide w b + b * deriv (bendSide w) b) ∧
      (b ≠ 0 → 0 < b * (bendSide w b + b * deriv (bendSide w) b)) := by
  refine ⟨((hasDerivAt_id b).mul ((contDiff_bendSide w).differentiable (by simp) b).hasDerivAt
    ).congr_deriv (by simp), ?_⟩
  have h2 : 0 ≤ b ^ 2 * deriv (bendSide w) b :=
    mul_nonneg (sq_nonneg b) (deriv_bendSide_nonneg hw b)
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have := mul_pos_of_neg_of_neg hb ((bendSide_sign hw).2.2 b hb)
    exact ⟨by nlinarith, fun _ => by nlinarith⟩
  · simp
  · have := mul_pos hb ((bendSide_sign hw).2.1 b hb)
    exact ⟨by nlinarith, fun _ => by nlinarith⟩

/-- **The profile of turns** of the width `1/8`. -/
def turnProfile : BendProfile where
  side := bendSide (1 / 8)
  drop b := b * bendSide (1 / 8) b
  contDiff_side := contDiff_bendSide _
  contDiff_drop := contDiff_id.mul (contDiff_bendSide _)
  side_zero := (bendSide_sign (by norm_num)).1
  side_pos := (bendSide_sign (by norm_num)).2.1
  side_neg := (bendSide_sign (by norm_num)).2.2
  deriv_side_nonneg := deriv_bendSide_nonneg (by norm_num)
  drop_zero := zero_mul _
  mul_deriv_drop_nonneg b := by
    rw [(deriv_turnDrop (by norm_num) b).1.deriv]
    exact (deriv_turnDrop (by norm_num) b).2.1
  strict b := by
    rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inl (deriv_bendSide_pos (by norm_num))
    · rw [(deriv_turnDrop (by norm_num) b).1.deriv]
      exact Or.inr ((deriv_turnDrop (by norm_num) b).2.2 hb)
  of_one_le b hb := by
    rw [bendSide_of_le (by norm_num) (by linarith)]
    simp
  of_le_neg_one b hb := by
    rw [bendSide_of_le_neg (by norm_num) (by linarith)]
    simp

/-- The scale of the flattening: it has ended well inside the rigid part of the twist. -/
def flatScale : ℝ :=
  scaleBelow (twistScale / 16)

/-- The scale of the flattening is positive. -/
theorem flatScale_pos : 0 < flatScale :=
  scaleBelow_pos (div_pos twistScale_pos (by norm_num))

/-- The correction of the drop at the distance `u` behind a vertex. -/
def flatPart (u : ℝ) : ℝ :=
  u * (1 - slowStep flatScale (u ^ 2))

/-- Where the correction ends. -/
theorem twistScale_div_lt : twistScale / 16 < 1 / 100 := by
  have h1 : twistScale < squashScale := scaleBelow_lt squashScale_pos
  have h2 : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  linarith [twistScale_pos]

/-- Away from the vertex there is no correction. -/
theorem flatPart_of_le {u : ℝ} (hu : 1 / 10 ≤ |u|) : flatPart u = 0 := by
  have h : 1 / 100 ≤ u ^ 2 := by nlinarith [sq_abs u]
  simp [flatPart, flatScale, slowStep_scaleBelow_of_ge (div_pos twistScale_pos
    (show (0 : ℝ) < 16 by norm_num)) (twistScale_div_lt.le.trans h)]

/-- The derivative of the correction is at most `1` and at least `-1/16`. -/
theorem deriv_flatPart_mem (u : ℝ) :
    ∃ d ∈ Icc (-(1 / 16) : ℝ) 1, HasDerivAt flatPart d u := by
  have hS := hasDerivAt_slowStep (ε := flatScale) (x := u ^ 2)
    (by linarith [sq_nonneg u, flatScale_pos])
  have hd : HasDerivAt flatPart
      (1 - slowStep flatScale (u ^ 2) - 2 * (u ^ 2 * deriv (slowStep flatScale) (u ^ 2))) u := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    refine ((hasDerivAt_id u).mul ((hS.comp (h := fun u : ℝ => u ^ 2) u hsq).const_sub 1)).congr_deriv ?_
    rw [hS.deriv]
    simp
    ring
  refine ⟨_, ?_, hd⟩
  have h1 := abs_le.1 (abs_mul_deriv_slowStep_le flatScale_pos (sq_nonneg u))
  have h2 : 0 ≤ u ^ 2 * deriv (slowStep flatScale) (u ^ 2) := by
    refine mul_nonneg (sq_nonneg u) ?_
    rw [hS.deriv]
    exact div_nonneg (deriv_smoothStep_nonneg (lt_add_of_pos_right _ slowWidth_pos) _)
      (by linarith [sq_nonneg u, flatScale_pos])
  constructor <;> linarith [slowStep_nonneg flatScale (u ^ 2), slowStep_le_one flatScale (u ^ 2)]

/-- Near the vertex the correction is the variable. -/
theorem flatPart_of_sq_le {u : ℝ} (hu : u ^ 2 ≤ flatScale) : flatPart u = u := by
  simp [flatPart, slowStep_of_le flatScale_pos (sq_nonneg u) hu]

/-- The drop that is flat at the vertices. -/
def flatDrop (b : ℝ) : ℝ :=
  b * bendSide (1 / 8) b - flatPart (b - 1 / 2) - flatPart (-b - 1 / 2)

/-- The derivative of the flat drop: between `0` and `17/16` times the sign, away from the
middle. -/
theorem deriv_flatDrop (b : ℝ) : 0 ≤ b * deriv flatDrop b ∧
    (1 / 4 ≤ b → deriv flatDrop b ∈ Icc (0 : ℝ) (17 / 16)) ∧
    (b ≤ -(1 / 4) → deriv flatDrop b ∈ Icc (-(17 / 16) : ℝ) 0) ∧
    (7 / 10 ≤ |b| → b * deriv flatDrop b = |b|) := by
  obtain ⟨dR, hdR, hR⟩ := deriv_flatPart_mem (b - 1 / 2)
  obtain ⟨dL, hdL, hL⟩ := deriv_flatPart_mem (-b - 1 / 2)
  obtain ⟨hT, hT0, -⟩ := deriv_turnDrop (w := 1 / 8) (by norm_num) b
  set τ := bendSide (1 / 8) b + b * deriv (bendSide (1 / 8)) b
  have hd : HasDerivAt flatDrop (τ - dR + dL) b := by
    refine ((hT.sub (hR.comp b ((hasDerivAt_id b).sub_const _))).sub
      (hL.comp b ((hasDerivAt_id b).neg.sub_const _))).congr_deriv ?_
    ring
  have zero : ∀ {u d : ℝ}, 1 / 10 < |u| → HasDerivAt flatPart d u → d = 0 := fun {u d} hu h => by
    refine h.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_)
    exact Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hu)
      fun x hx => flatPart_of_le (le_of_lt hx)
  have hone : ∀ {w : ℝ}, 1 / 8 < |b| → (0 < b → w = 1) → (b < 0 → w = -1) →
      bendSide (1 / 8) b = w ∧ deriv (bendSide (1 / 8)) b = 0 := fun {w} hb h1 h2 => by
    rcases lt_abs.1 hb with h | h
    · rw [h1 (by linarith)]
      refine ⟨bendSide_of_le (by norm_num) h.le, ?_⟩
      rw [(hasDerivAt_bendSide _ b).deriv, deriv_smoothStep_of_gt (by norm_num) h, mul_zero]
    · rw [h2 (by linarith)]
      refine ⟨bendSide_of_le_neg (by norm_num) (by linarith), ?_⟩
      rw [(hasDerivAt_bendSide _ b).deriv, deriv_smoothStep_of_lt (by norm_num) (by linarith),
        mul_zero]
  rw [hd.deriv]
  rcases le_or_gt (1 / 4) b with hb | hb
  · have e1 := zero (by rw [abs_of_neg (by linarith)]; linarith) hL
    obtain ⟨e2, e3⟩ := hone (w := 1) (by rw [abs_of_pos (by linarith)]; linarith) (fun _ => rfl)
      fun h => by linarith
    have hτ : τ = 1 := by simp only [τ, e2, e3]; ring
    rw [hτ, e1, add_zero]
    refine ⟨mul_nonneg (by linarith) (by linarith [hdR.2]), fun _ =>
      ⟨by linarith [hdR.2], by linarith [hdR.1]⟩, fun h => by linarith, fun h => ?_⟩
    rw [abs_of_pos (by linarith)] at h ⊢
    rw [zero (by rw [abs_of_pos (by linarith)]; linarith) hR, sub_zero, mul_one]
  rcases le_or_gt b (-(1 / 4)) with hb' | hb'
  · have e1 := zero (by rw [abs_of_neg (by linarith)]; linarith) hR
    obtain ⟨e2, e3⟩ := hone (w := -1) (by rw [abs_of_neg (by linarith)]; linarith)
      (fun h => by linarith) fun _ => rfl
    have hτ : τ = -1 := by simp only [τ, e2, e3]; ring
    rw [hτ, e1, sub_zero]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hdL.2]),
      fun h => by linarith, fun _ => ⟨by linarith [hdL.1], by linarith [hdL.2]⟩, fun h => ?_⟩
    rw [abs_of_neg (by linarith)] at h ⊢
    rw [zero (by rw [abs_of_pos (by linarith)]; linarith) hL, add_zero, mul_neg_one]
  · rw [zero (by rw [abs_of_neg (by linarith)]; linarith) hR,
      zero (by rw [abs_of_neg (by linarith)]; linarith) hL]
    refine ⟨by simpa using hT0, fun h => by linarith, fun h => by linarith, fun h => ?_⟩
    rcases le_abs.1 h with h | h <;> linarith

/-- **The profile that is flat at the vertices.** -/
def flatProfile : BendProfile where
  side := bendSide 1
  drop := flatDrop
  contDiff_side := contDiff_bendSide _
  contDiff_drop := by
    have hp : ContDiff ℝ ∞ flatPart := contDiff_id.mul (contDiff_const.sub
      (contDiff_slowStep_comp flatScale_pos (contDiff_id.pow 2) fun u => sq_nonneg u))
    exact ((contDiff_id.mul (contDiff_bendSide _)).sub
      (hp.comp (contDiff_id.sub contDiff_const))).sub
        (hp.comp (contDiff_id.neg.sub contDiff_const))
  side_zero := (bendSide_sign one_pos).1
  side_pos := (bendSide_sign one_pos).2.1
  side_neg := (bendSide_sign one_pos).2.2
  deriv_side_nonneg := deriv_bendSide_nonneg one_pos
  drop_zero := by
    norm_num [flatDrop, flatPart_of_le]
  mul_deriv_drop_nonneg b := (deriv_flatDrop b).1
  strict b := by
    rcases lt_or_ge |b| 1 with h | h
    · exact Or.inl (deriv_bendSide_pos h)
    · rw [(deriv_flatDrop b).2.2.2 (by linarith)]
      exact Or.inr (by linarith)
  of_one_le b hb := by
    refine ⟨bendSide_of_le one_pos hb, ?_⟩
    rw [flatDrop, flatPart_of_le (by rw [abs_of_pos (by linarith)]; linarith),
      flatPart_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      bendSide_of_le (by norm_num) (by linarith)]
    ring
  of_le_neg_one b hb := by
    refine ⟨bendSide_of_le_neg one_pos hb, ?_⟩
    rw [flatDrop, flatPart_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      flatPart_of_le (by rw [abs_of_pos (by linarith)]; linarith),
      bendSide_of_le_neg (by norm_num) (by linarith)]
    ring

/-- Near the vertices the flat profile is level, at the drop `1/2`. -/
theorem flatDrop_eq_half {b : ℝ} (h : (b - 1 / 2) ^ 2 ≤ flatScale ∨ (b + 1 / 2) ^ 2 ≤ flatScale) :
    flatDrop b = 1 / 2 := by
  have hs : flatScale < 1 / 100 :=
    (scaleBelow_lt (div_pos twistScale_pos (by norm_num))).trans twistScale_div_lt
  rcases h with h | h
  · have hb : 2 / 5 < b := by nlinarith [sq_nonneg (b - 1 / 2)]
    rw [flatDrop, flatPart_of_sq_le h,
      flatPart_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      bendSide_of_le (by norm_num) (by linarith)]
    ring
  · have hb : b < -(2 / 5) := by nlinarith [sq_nonneg (b + 1 / 2)]
    rw [flatDrop, flatPart_of_le (by rw [abs_of_neg (by linarith)]; linarith),
      flatPart_of_sq_le (u := -b - 1 / 2) (by nlinarith [h]),
      bendSide_of_le_neg (by norm_num) (by linarith)]
    ring

/-! ### The horseshoe -/

/-- **The horseshoe** of a profile, forgetting the heights by the amount `s`. -/
def bend (P : BendProfile) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + p.2 / 4) * P.side p.1, (1 - s) * p.2 - P.drop p.1)

namespace BendProfile

variable (P : BendProfile)

/-- Two heights over two points on one side whose horseshoes agree have the point nearer the
middle on the outside: impossible. -/
theorem false_of_bend_eq {e s σ σ' F F' u u' : ℝ} (hu : 0 < 1 + u / 4) (hs : s ≤ 1)
    (hσ' : 0 < e * σ') (hσ : e * σ ≤ e * σ') (hF : F ≤ F') (hs1 : s = 1 → F < F')
    (hF0 : F = F' → e * σ < e * σ') (e1 : (1 + u / 4) * σ = (1 + u' / 4) * σ')
    (e2 : (1 - s) * u - F = (1 - s) * u' - F') : False := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have := hs1 rfl
    linarith
  have e1' : (1 + u / 4) * (e * σ) = (1 + u' / 4) * (e * σ') := by linear_combination e * e1
  rcases eq_or_lt_of_le hF with hF | hF
  · have h : (1 - s) * (u' - u) = 0 := by linarith
    obtain rfl : u' = u := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 hs').ne')
    exact (hF0 hF).ne (mul_left_cancel₀ hu.ne' e1')
  · have h : u < u' := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right (show 1 + u / 4 < 1 + u' / 4 by linarith) hσ',
      mul_le_mul_of_nonneg_left hσ hu.le]

/-- Where the drop is constant the side increases strictly. -/
theorem side_lt_of_drop_eq {x x' : ℝ} (hx : x < x')
    (hF : ∀ w ∈ Icc x x', P.drop w = P.drop x) : P.side x < P.side x' := by
  refine strictMonoOn_of_deriv_pos (convex_Icc x x') P.contDiff_side.continuous.continuousOn
    (fun z hz => ?_) ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  rw [interior_Icc] at hz
  rcases P.strict z with h' | h'
  · exact h'
  have hd : deriv P.drop z = 0 := by
    refine (Filter.EventuallyEq.deriv_eq (f₁ := P.drop) (f := fun _ => P.drop x) ?_).trans
      (deriv_const z _)
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact hF w ⟨hw.1.le, hw.2.le⟩
  rw [hd, mul_zero] at h'
  exact absurd h' (lt_irrefl _)

/-- **The horseshoe is injective** where `-4 < t`, as long as it does not forget all heights; if
it does, two points of it with one image have one first coordinate when the drop increases
strictly away from `0`. -/
theorem eq_of_bend_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ}
    (hstrict : s < 1 ∨ StrictMonoOn P.drop (Ici 0) ∧ StrictAntiOn P.drop (Iic 0))
    (hp : -4 < p.2) (hq : -4 < q.2) (h : bend P s p = bend P s q) :
    p.1 = q.1 ∧ (s < 1 → p = q) ∧ (p.1 ≠ 0 → p = q) := by
  obtain ⟨b, t⟩ := p
  obtain ⟨b', t'⟩ := q
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only at h1 h2 hp hq ⊢
  have hA : 0 < 1 + t / 4 := by linarith
  have hA' : 0 < 1 + t' / 4 := by linarith
  have pos : ∀ {x u : ℝ}, 0 < 1 + u / 4 → (0 < (1 + u / 4) * P.side x ↔ 0 < x) := fun {x u} hu => by
    rw [mul_pos_iff_of_pos_left hu]
    exact ⟨fun hx => not_le.1 fun hle => hle.eq_or_lt.elim (fun e => by simp [e, P.side_zero] at hx)
      fun e => hx.not_gt (P.side_neg x e), P.side_pos x⟩
  have right : ∀ {x x' u u' : ℝ}, 0 < 1 + u / 4 → 0 ≤ x → x < x' →
      (1 + u / 4) * P.side x = (1 + u' / 4) * P.side x' →
      (1 - s) * u - P.drop x = (1 - s) * u' - P.drop x' → False := by
    intro x x' u u' hu hx hxx e1 e2
    have hm := P.monotoneOn_drop
    have hx' : (0 : ℝ) ≤ x' := by linarith
    refine false_of_bend_eq (e := 1) hu hs.2 (by simpa using P.side_pos x' (hx.trans_lt hxx))
      (by simpa using P.monotone_side hxx.le) (hm hx hx' hxx.le)
      (fun e => (hstrict.resolve_left e.not_lt).1 hx hx' hxx) (fun e => ?_) e1 e2
    simpa using P.side_lt_of_drop_eq hxx fun w hw => le_antisymm
      (e ▸ hm (hx.trans hw.1) hx' hw.2) (hm hx (hx.trans hw.1) hw.1)
  have left : ∀ {x x' u u' : ℝ}, 0 < 1 + u / 4 → x ≤ 0 → x' < x →
      (1 + u / 4) * P.side x = (1 + u' / 4) * P.side x' →
      (1 - s) * u - P.drop x = (1 - s) * u' - P.drop x' → False := by
    intro x x' u u' hu hx hxx e1 e2
    have hm := P.antitoneOn_drop
    have hx' : x' ≤ (0 : ℝ) := by linarith
    refine false_of_bend_eq (e := -1) hu hs.2 (by linarith [P.side_neg x' (hxx.trans_le hx)])
      (by linarith [P.monotone_side hxx.le]) (hm hx' hx hxx.le)
      (fun e => (hstrict.resolve_left e.not_lt).2 hx' hx hxx) (fun e => ?_) e1 e2
    have := P.side_lt_of_drop_eq hxx fun w hw => le_antisymm (hm hx' (hw.2.trans hx) hw.1)
      (e.symm ▸ hm (hw.2.trans hx) hx hw.2)
    linarith
  have hsign : 0 < b ↔ 0 < b' := by rw [← pos hA, h1, pos hA']
  have hb : b = b' := by
    by_cases h0 : 0 < b
    · rcases lt_trichotomy b b' with e | e | e
      · exact (right hA h0.le e h1 h2).elim
      · exact e
      · exact (right hA' (hsign.1 h0).le e h1.symm h2.symm).elim
    · have h0' : b' ≤ 0 := not_lt.1 (hsign.not.1 h0)
      rcases lt_trichotomy b b' with e | e | e
      · exact (left hA' h0' e h1.symm h2.symm).elim
      · exact e
      · exact (left hA (not_lt.1 h0) e h1 h2).elim
  subst hb
  refine ⟨rfl, fun hs1 => ?_, fun hb0 => ?_⟩
  · have : (1 - s) * (t - t') = 0 := by linarith
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_pos.2 hs1).ne')]
  · have hσ : P.side b ≠ 0 := by
      rcases lt_or_gt_of_ne hb0 with e | e
      · exact (P.side_neg b e).ne
      · exact (P.side_pos b e).ne'
    have := mul_right_cancel₀ hσ h1
    rw [show t = t' by linarith]

end BendProfile

/-! ### The cube -/

/-- The heights, kept on `[-13/5, 3/5]` and cut off outside. -/
def cutHeight (τ : ℝ) : ℝ :=
  τ * (smoothStep (-27 / 10) (-13 / 5) τ * (1 - smoothStep (3 / 5) (7 / 10) τ))

/-- The cut heights are kept. -/
theorem cutHeight_of_mem {τ : ℝ} (h : τ ∈ Icc (-13 / 5 : ℝ) (3 / 5)) : cutHeight τ = τ := by
  simp [cutHeight, smoothStep_of_ge (show (-27 / 10 : ℝ) < -13 / 5 by norm_num) h.1,
    smoothStep_of_le (show (3 / 5 : ℝ) < 7 / 10 by norm_num) h.2]

/-- The cut heights are bounded below. -/
theorem neg_three_lt_cutHeight (τ : ℝ) : -3 < cutHeight τ := by
  rcases le_or_gt τ (-27 / 10) with h | h
  · simp [cutHeight, smoothStep_of_le (show (-27 / 10 : ℝ) < -13 / 5 by norm_num) h]
  · set k := smoothStep (-27 / 10 : ℝ) (-13 / 5) τ * (1 - smoothStep (3 / 5) (7 / 10) τ)
    have hk0 : 0 ≤ k := mul_nonneg (smoothStep_nonneg _ _ _)
      (sub_nonneg.2 (smoothStep_le_one _ _ _))
    have hk1 : k ≤ 1 := mul_le_one₀ (smoothStep_le_one _ _ _)
      (sub_nonneg.2 (smoothStep_le_one _ _ _)) (by linarith [smoothStep_nonneg (3 / 5 : ℝ) (7 / 10) τ])
    rw [show cutHeight τ = τ * k from rfl]
    rcases le_total 0 τ with h0 | h0 <;> nlinarith

/-- The cut heights are smooth. -/
theorem contDiff_cutHeight : ContDiff ℝ ∞ cutHeight :=
  contDiff_id.mul ((contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _)))

/-- The function that the inverse of the horseshoe inverts on each level. -/
def levelSide (P : BendProfile) (p : ℝ × ℝ) : ℝ :=
  (1 + (cutHeight p.1 + P.drop p.2) / 4) * P.side p.2

/-- The side on a level increases. -/
theorem deriv_levelSide_pos (P : BendProfile) (τ b : ℝ) :
    0 < deriv (fun b => levelSide P (τ, b)) b := by
  have hA : 0 < 1 + (cutHeight τ + P.drop b) / 4 := by
    linarith [neg_three_lt_cutHeight τ, P.drop_nonneg b]
  have hd : HasDerivAt (fun b => levelSide P (τ, b))
      (deriv P.drop b / 4 * P.side b + (1 + (cutHeight τ + P.drop b) / 4) * deriv P.side b) b :=
    (((P.contDiff_drop.differentiable (by simp) b).hasDerivAt.const_add (cutHeight τ)).div_const 4
      |>.const_add 1).mul (P.contDiff_side.differentiable (by simp) b).hasDerivAt
  rw [hd.deriv]
  obtain ⟨h1, h2⟩ := P.side_mul_deriv_drop b
  have h3 := mul_nonneg hA.le (P.deriv_side_nonneg b)
  rcases P.strict b with h | h
  · nlinarith [mul_pos hA h]
  · nlinarith [h2 h]

/-- The side on a level takes every value. -/
theorem surjective_levelSide (P : BendProfile) (τ : ℝ) :
    Function.Surjective fun b => levelSide P (τ, b) := fun y => by
  have hc : Continuous fun b => levelSide P (τ, b) := by
    have := P.contDiff_drop.continuous
    have := P.contDiff_side.continuous
    simp only [levelSide]
    fun_prop
  set M := 4 * |y| + 13 with hM
  have hM1 : 1 ≤ M := by linarith [abs_nonneg y]
  have hτ := neg_three_lt_cutHeight τ
  have e1 : levelSide P (τ, -M) = -(1 + (cutHeight τ + M) / 4) := by
    simp [levelSide, (P.of_le_neg_one (-M) (by linarith)).1, (P.of_le_neg_one (-M) (by linarith)).2]
  have e2 : levelSide P (τ, M) = 1 + (cutHeight τ + M) / 4 := by
    simp [levelSide, (P.of_one_le M hM1).1, (P.of_one_le M hM1).2]
  obtain ⟨b, -, hb⟩ := intermediate_value_Icc (a := -M) (b := M) (by linarith) hc.continuousOn
    (show y ∈ Icc (levelSide P (τ, -M)) (levelSide P (τ, M)) by
      rw [e1, e2]
      exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
  exact ⟨b, hb⟩

/-- The side on a level is smooth. -/
theorem contDiff_levelSide (P : BendProfile) : ContDiff ℝ ∞ (levelSide P) :=
  (contDiff_const.add (((contDiff_cutHeight.comp contDiff_fst).add
    (P.contDiff_drop.comp contDiff_snd)).div_const 4)).mul (P.contDiff_side.comp contDiff_snd)

/-- The first coordinate of the point which the horseshoe sends to a side on a level. -/
def levelPoint (P : BendProfile) : ℝ × ℝ → ℝ :=
  Classical.choose (Real.exists_contDiff_fibrewise_inverse (contDiff_levelSide P)
    (deriv_levelSide_pos P) (surjective_levelSide P))

/-- The point is smooth and inverts the side on a level. -/
theorem levelPoint_spec (P : BendProfile) : ContDiff ℝ ∞ (levelPoint P) ∧
    (∀ τ b, levelPoint P (τ, levelSide P (τ, b)) = b) ∧
    ∀ τ w, levelSide P (τ, levelPoint P (τ, w)) = w :=
  Classical.choose_spec (Real.exists_contDiff_fibrewise_inverse (contDiff_levelSide P)
    (deriv_levelSide_pos P) (surjective_levelSide P))

/-- The inverse of the horseshoe of a profile. -/
def bendInv (P : BendProfile) (p : ℝ × ℝ) : ℝ × ℝ :=
  (levelPoint P (p.2, p.1), cutHeight p.2 + P.drop (levelPoint P (p.2, p.1)))

/-- The inverse is sent back by the horseshoe. -/
theorem bend_bendInv (P : BendProfile) (p : ℝ × ℝ) :
    bend P 0 (bendInv P p) = (p.1, cutHeight p.2) := by
  refine Prod.ext ?_ ?_
  · exact (levelPoint_spec P).2.2 p.2 p.1
  · simp [bend, bendInv]

/-- The inverse of a point of the horseshoe. -/
theorem bendInv_bend (P : BendProfile) {q : ℝ × ℝ}
    (h : (bend P 0 q).2 ∈ Icc (-13 / 5 : ℝ) (3 / 5)) : bendInv P (bend P 0 q) = q := by
  have hc := cutHeight_of_mem h
  have e : levelSide P ((bend P 0 q).2, q.1) = (bend P 0 q).1 := by
    simp only [levelSide, hc]
    simp [bend]
  have e' : levelPoint P ((bend P 0 q).2, (bend P 0 q).1) = q.1 := by
    rw [← e]
    exact (levelPoint_spec P).2.1 _ _
  refine Prod.ext e' ?_
  simp only [bendInv, e', hc]
  simp [bend]

/-- The point of the plane that the horseshoe shows at a point of the face of the cube, whose
coordinates are the side in `[-9/8, 9/8]` and the height in `[-5/2, 1/2]`, both scaled. -/
def horseMap (q : ℝ × ℝ) : ℝ × ℝ :=
  bendInv flatProfile (9 / 4 * q.1 - 9 / 8, 3 * q.2 - 5 / 2)

/-- The heights of the cube are not cut. -/
theorem height_mem {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    3 * z - 5 / 2 ∈ Icc (-13 / 5 : ℝ) (3 / 5) :=
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- **The horseshoe sends the point of the plane to the point of the cube.** -/
theorem bend_horseMap (q : ℝ × ℝ) (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    bend flatProfile 0 (horseMap q) = (9 / 4 * q.1 - 9 / 8, 3 * q.2 - 5 / 2) := by
  rw [horseMap, bend_bendInv, cutHeight_of_mem (height_mem hq)]

/-- The points of the cube lie in the box `[-3, 3]²`. -/
theorem horseMap_mem {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    |(horseMap q).1| ≤ 3 ∧ |(horseMap q).2| ≤ 3 := by
  have hb := bend_horseMap q ⟨hq.1.2, hq.2.2⟩
  have hy : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1, hq.2.1⟩
  have hz : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2, hq.2.2⟩
  set p := horseMap q
  obtain ⟨h1, h2⟩ := Prod.mk.inj hb
  simp only [sub_zero, one_mul] at h2
  have hF := flatProfile.drop_nonneg p.1
  have ht : -5 / 2 ≤ p.2 := by linarith [hz.1]
  rcases le_or_gt 1 |p.1| with hp | hp
  · have habs : |flatProfile.side p.1| = 1 ∧ flatProfile.drop p.1 = |p.1| := by
      rcases le_abs.1 hp with h | h
      · rw [(flatProfile.of_one_le _ h).1, (flatProfile.of_one_le _ h).2,
          abs_of_pos (by linarith : 0 < p.1)]
        simp
      · rw [(flatProfile.of_le_neg_one _ (by linarith)).1,
          (flatProfile.of_le_neg_one _ (by linarith)).2, abs_of_neg (by linarith : p.1 < 0)]
        simp
    have h3 : |(1 + p.2 / 4) * flatProfile.side p.1| ≤ 9 / 8 := by
      rw [h1, abs_le]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [abs_mul, habs.1, mul_one, abs_le] at h3
    rw [habs.2] at h2
    refine ⟨by linarith [hz.1], abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have := flatProfile.drop_le p.1
    rw [max_eq_left hp.le] at this
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith [hz.2]⟩⟩

/-- The map of the cube into space: the first coordinate scaled, the others bent, around the
point `(1/2, 1/2, 1/4)` in the scale `r`. -/
def horseCubeMap (r : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * (6 * x.1 - 3), 1 / 2 + r * (horseMap x.2).1, 1 / 4 + r * (horseMap x.2).2)

/-- **The bent cube.** -/
def horseCube (r : ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  surfacePt (horseCubeMap r x)

/-- The map of the cube is smooth. -/
theorem contDiff_horseCubeMap (r : ℝ) : ContDiff ℝ ∞ (horseCubeMap r) := by
  have hl := (levelPoint_spec flatProfile).1
  have hh := contDiff_cutHeight
  have hF := flatProfile.contDiff_drop
  unfold horseCubeMap horseMap bendInv
  fun_prop

/-- The derivative of the map of the cube has a positive determinant. -/
theorem det3_horseCubeMap_pos {r : ℝ} (hr : 0 < r) {x : ℝ × ℝ × ℝ} (hx : x.2.2 ∈ Icc (0 : ℝ) 1) :
    0 < det3 (fderiv ℝ (horseCubeMap r) x (1, 0, 0)) (fderiv ℝ (horseCubeMap r) x (0, 1, 0))
      (fderiv ℝ (horseCubeMap r) x (0, 0, 1)) := by
  obtain ⟨a, y, z⟩ := x
  set P := flatProfile
  obtain ⟨hG, hGl, hGr⟩ := levelPoint_spec P
  set w := ((3 : ℝ) * z - 5 / 2, (9 : ℝ) / 4 * y - 9 / 8)
  set b := levelPoint P w
  set L := fderiv ℝ (levelPoint P) w
  have hLd : HasFDerivAt (levelPoint P) L w := (hG.differentiable (by simp) w).hasFDerivAt
  have hFd : HasDerivAt P.drop (deriv P.drop b) b :=
    (P.contDiff_drop.differentiable (by simp) b).hasDerivAt
  -- the derivatives along the axes
  have hfd := ((contDiff_horseCubeMap r).differentiable (by simp) (a, y, z)).hasFDerivAt
  have line : ∀ {e : ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ} {d : ℝ × ℝ × ℝ},
      γ t₀ = (a, y, z) → HasDerivAt γ e t₀ → HasDerivAt (fun t => horseCubeMap r (γ t)) d t₀ →
      fderiv ℝ (horseCubeMap r) (a, y, z) e = d := fun {e γ t₀ d} h0 hγ hd => by
    rw [← h0] at hfd
    have := (hfd.comp_hasDerivAt t₀ hγ).unique hd
    rwa [h0] at this
  have d1 : fderiv ℝ (horseCubeMap r) (a, y, z) (1, 0, 0) = (r * 6, 0, 0) := by
    refine line (γ := fun t => (t, y, z)) rfl
      ((hasDerivAt_id a).prodMk ((hasDerivAt_const a y).prodMk (hasDerivAt_const a z))) ?_
    simp only [horseCubeMap]
    exact ((((((hasDerivAt_id a).const_mul 6).sub_const 3).const_mul r).const_add _).prodMk
      ((hasDerivAt_const a _).prodMk (hasDerivAt_const a _))).congr_deriv (by simp)
  have hy : HasDerivAt (fun t : ℝ => levelPoint P (3 * z - 5 / 2, 9 / 4 * t - 9 / 8))
      (9 / 4 * L (0, 1)) y := by
    have hγ : HasDerivAt (fun t : ℝ => ((3 : ℝ) * z - 5 / 2, (9 : ℝ) / 4 * t - 9 / 8))
        ((0 : ℝ), (9 : ℝ) / 4) y :=
      ((hasDerivAt_const y _).prodMk (((hasDerivAt_id y).const_mul (9 / 4 : ℝ)).sub_const _)
        ).congr_deriv (by simp)
    refine (hLd.comp_hasDerivAt y hγ).congr_deriv ?_
    rw [show ((0 : ℝ), (9 : ℝ) / 4) = (9 / 4 : ℝ) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]
  have hz : HasDerivAt (fun t : ℝ => levelPoint P (3 * t - 5 / 2, 9 / 4 * y - 9 / 8))
      (3 * L (1, 0)) z := by
    have hγ : HasDerivAt (fun t : ℝ => ((3 : ℝ) * t - 5 / 2, (9 : ℝ) / 4 * y - 9 / 8))
        ((3 : ℝ), (0 : ℝ)) z :=
      ((((hasDerivAt_id z).const_mul (3 : ℝ)).sub_const _).prodMk (hasDerivAt_const z _)
        ).congr_deriv (by simp)
    refine (hLd.comp_hasDerivAt z hγ).congr_deriv ?_
    rw [show ((3 : ℝ), (0 : ℝ)) = (3 : ℝ) • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]
  have hh : HasDerivAt (fun t : ℝ => cutHeight (3 * t - 5 / 2)) 3 z := by
    refine (((hasDerivAt_id z).const_mul (3 : ℝ)).sub_const (5 / 2)).congr_of_eventuallyEq ?_
      |>.congr_deriv (mul_one _)
    have : ∀ᶠ t in 𝓝 z, 3 * t - 5 / 2 ∈ Icc (-13 / 5 : ℝ) (3 / 5) :=
      Filter.mem_of_superset (Ioo_mem_nhds (a := -1 / 30) (b := 31 / 30) (by linarith [hx.1])
        (by linarith [hx.2])) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact this.mono fun t ht => cutHeight_of_mem ht
  have d2 : fderiv ℝ (horseCubeMap r) (a, y, z) (0, 1, 0) =
      (0, r * (9 / 4 * L (0, 1)), r * (deriv P.drop b * (9 / 4 * L (0, 1)))) := by
    refine line (γ := fun t => (a, t, z)) rfl
      ((hasDerivAt_const y a).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))) ?_
    simp only [horseCubeMap, horseMap, bendInv]
    exact (hasDerivAt_const y _).prodMk (((hy.const_mul r).const_add _).prodMk
      ((((hFd.comp y hy).const_add _).const_mul r).const_add _))
  have d3 : fderiv ℝ (horseCubeMap r) (a, y, z) (0, 0, 1) =
      (0, r * (3 * L (1, 0)), r * (3 + deriv P.drop b * (3 * L (1, 0)))) := by
    refine line (γ := fun t => (a, y, t)) rfl
      ((hasDerivAt_const z a).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))) ?_
    simp only [horseCubeMap, horseMap, bendInv]
    exact (hasDerivAt_const z _).prodMk (((hz.const_mul r).const_add _).prodMk
      (((hh.add (hFd.comp z hz)).const_mul r).const_add _))
  have hpos : 0 < L (0, 1) := by
    have hf := (deriv_levelSide_pos P w.1 b)
    have hd : HasDerivAt (fun t => levelSide P (w.1, levelPoint P (w.1, t)))
        (deriv (fun b => levelSide P (w.1, b)) b * L (0, 1)) w.2 := by
      have hlev : HasDerivAt (fun b => levelSide P (w.1, b))
          (deriv (fun b => levelSide P (w.1, b)) b) b := by
        refine DifferentiableAt.hasDerivAt ?_
        have h1 := P.contDiff_drop.differentiable (by simp) b
        have h2 := P.contDiff_side.differentiable (by simp) b
        simp only [levelSide]
        fun_prop
      refine hlev.comp w.2 (hLd.comp_hasDerivAt w.2 ?_)
      exact (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
    have h1 : deriv (fun b => levelSide P (w.1, b)) b * L (0, 1) = 1 :=
      hd.unique ((hasDerivAt_id w.2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hGr w.1 t))
    exact pos_of_mul_pos_right (show 0 < deriv (fun b => levelSide P (w.1, b)) b * L (0, 1) by
      rw [h1]; exact one_pos) hf.le
  rw [d1, d2, d3]
  simp only [det3]
  have : 0 < r * r * r * (6 * (9 / 4) * 3) * L (0, 1) := by positivity
  linarith

/-- **The bent cube is an embedded cube.** -/
theorem isSurfaceCube_horseCube {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32) {U : Opens (ℝ × ℝ)}
    (hU : openSquare ⊆ U) : IsSurfaceCube U (horseCube r) := by
  have hs := contDiff_horseCubeMap r
  refine ⟨contMDiff_iff_contDiff.2 (hs.fst.prodMk hs.snd.fst), hs.snd.snd, ?_, fun x hx => ?_⟩
  · intro x hx y hy e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (surfacePt_injective e)
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    have h1 : x.1 = y.1 := by
      have := mul_left_cancel₀ hr.ne' (add_left_cancel e1)
      linarith
    have h2 : horseMap x.2 = horseMap y.2 :=
      Prod.ext (mul_left_cancel₀ hr.ne' (add_left_cancel e2))
        (mul_left_cancel₀ hr.ne' (add_left_cancel e3))
    have h3 := congrArg (bend flatProfile 0) h2
    rw [bend_horseMap _ ⟨hx.1.2.2, hx.2.2.2⟩, bend_horseMap _ ⟨hy.1.2.2, hy.2.2.2⟩] at h3
    obtain ⟨a1, a2⟩ := Prod.mk.inj h3
    exact Prod.ext h1 (Prod.ext (by linarith) (by linarith))
  · obtain ⟨hb, ht⟩ := horseMap_mem (q := x.2) ⟨⟨hx.1.2.1, hx.1.2.2⟩, hx.2.2.1, hx.2.2.2⟩
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have ha : 0 ≤ x.1 ∧ x.1 ≤ 1 := ⟨hx.1.1, hx.2.1⟩
    have bound : ∀ {c p : ℝ}, c ∈ Icc (1 / 4 : ℝ) (1 / 2) → -3 ≤ p → p ≤ 3 →
        c + r * p ∈ Ioo (0 : ℝ) 1 := fun {c p} hc h1 h2 =>
      ⟨by nlinarith [hc.1, mul_le_mul_of_nonneg_left h1 hr.le],
        by nlinarith [hc.2, mul_le_mul_of_nonneg_left h2 hr.le]⟩
    obtain ⟨k1, k1'⟩ := bound (c := 1 / 2) (p := 6 * x.1 - 3) ⟨by norm_num, le_rfl⟩
      (by linarith [ha.1]) (by linarith [ha.2])
    obtain ⟨k2, k2'⟩ := bound (c := 1 / 2) ⟨by norm_num, le_rfl⟩ hb1 hb2
    refine ⟨hU ⟨⟨k1, k1'⟩, k2, k2'⟩, Ioo_subset_Icc_self (bound ⟨le_rfl, by norm_num⟩ ht1 ht2),
      ?_⟩
    have hd : ∀ w, spaceDeriv (M := ℝ × ℝ) (horseCube r) x w = fderiv ℝ (horseCubeMap r) x w :=
      fun w => spaceDeriv_plane (hs.differentiable (by simp) x) w
    rw [hd, hd, hd]
    exact det3_horseCubeMap_pos hr ⟨hx.1.2.2, hx.2.2.2⟩

end Skein.SLnCounit

end
