/-
Trapezoidal discs around the crossings of the trefoil diagrams, and the resolutions drawn in them.
-/
import Canon.Lemmas.CurveDiagram.ComponentCount
import Canon.Lemmas.CurveDiagram.ConvexDisc
import Canon.Models.CableModels.TorusKnot
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Resolving the trefoil diagrams

Every crossing `x` lies at distance `2` from the origin.  Around it we take the trapezoid `trap x`:
the part of the sector with axis through `x` and half-angle `π / 6` that lies between the lines
`dot x = 1` and `dot x = 8`.  A torus diagram has two arcs in this disc, and each of them takes up
a parameter interval of length `1 / 12`.  A smoothing replaces them by two other arcs in the disc,
given by the paths `arcPath`.

## Main definitions

* `Khovanov.PlaneDiagram.CableModelsLift.trap`: the disc; `rimPt`: the four points where the
  picture meets its rim.
* `Khovanov.PlaneDiagram.CableModelsLift.arcPath`: the arcs that make up a smoothing.
* `Khovanov.PlaneDiagram.CableModelsLift.resol`: the resolution along a given set of crossings.

## Main results

* `Khovanov.PlaneDiagram.CableModelsLift.torus_isSmoothingAt`: a picture which inside the disc
  consists of the two arcs is the smoothing at that crossing.
* `Khovanov.PlaneDiagram.CableModelsLift.torus_isResolution`: `resol c hc L` is indeed a resolution.
-/

noncomputable section

namespace Khovanov.PlaneDiagram.CableModelsLift

open Set Real

/-! ### Trapezoids around the crossings -/

/-- The linear functional "scalar product with `q`". -/
def dot (q : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ :=
  q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The linear functional sending `z` to the determinant with columns `q` and `z`. -/
def crs (q : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ :=
  q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
    q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- The trapezoid around `q`: the points of the sector with axis through `q` and half-angle `π / 6`
at which `dot q` is between `1` and `8`. -/
def trap (q : ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  dot q ⁻¹' Icc 1 8 ∩
    ((√3 • crs q - dot q) ⁻¹' Iic 0 ∩
      (√3 • crs q + dot q) ⁻¹' Ici 0)

/-- Coordinate formula for `dot`. -/
theorem dot_apply (q z : ℝ × ℝ) :
    dot q z = q.1 * z.1 + q.2 * z.2 := by
  simp [dot]

/-- Coordinate formula for `crs`. -/
theorem crs_apply (q z : ℝ × ℝ) :
    crs q z = q.1 * z.2 - q.2 * z.1 := by
  simp [crs]

/-- Trapezoids are closed sets. -/
theorem isClosed_trap (q : ℝ × ℝ) : IsClosed (trap q) := by
  have hmid := isClosed_Icc (a := (1 : ℝ)) (b := 8) |>.preimage (dot q).continuous
  have hup := isClosed_Iic (a := (0 : ℝ)) |>.preimage (√3 • crs q - dot q).continuous
  have hlow := isClosed_Ici (a := (0 : ℝ)) |>.preimage (√3 • crs q + dot q).continuous
  exact hmid.inter (hup.inter hlow)

/-- Trapezoids are convex sets. -/
theorem convex_trap (q : ℝ × ℝ) : Convex ℝ (trap q) := by
  have hmid := (convex_Icc (𝕜 := ℝ) (1 : ℝ) 8).linear_preimage (dot q).toLinearMap
  have hup := (convex_Iic (𝕜 := ℝ) (0 : ℝ)).linear_preimage (√3 • crs q - dot q).toLinearMap
  have hlow := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (√3 • crs q + dot q).toLinearMap
  exact hmid.inter (hup.inter hlow)

/-- The inequalities that describe the trapezoid. -/
theorem mem_trap {q z : ℝ × ℝ} :
    z ∈ trap q ↔
      (1 ≤ dot q z ∧ dot q z ≤ 8) ∧ |√3 * crs q z| ≤ dot q z := by
  simp only [abs_le, trap, smul_eq_mul, smul_apply, add_apply, sub_apply,
    mem_Ici, mem_Iic, mem_Icc, mem_preimage, mem_inter_iff]
  refine ⟨?_, ?_⟩ <;> rintro ⟨hd, hu, hl⟩ <;> refine ⟨hd, ?_, ?_⟩ <;> linarith

/-- A linear functional with a nonzero value takes every value. -/
theorem surjective_of_apply_ne_zero
    {g : ℝ × ℝ →L[ℝ] ℝ} {w : ℝ × ℝ} (hw : g w ≠ 0) : Function.Surjective g := by
  intro a
  refine ⟨(a / g w) • w, ?_⟩
  simp [hw]

/-- Making the inequalities of the trapezoid strict describes its interior. -/
theorem mem_interior_trap {q z : ℝ × ℝ} (hq : dot q q = 4) :
    z ∈ interior (trap q) ↔
      (1 < dot q z ∧ dot q z < 8) ∧ |√3 * crs q z| < dot q z := by
  have hzero : crs q q = 0 := by
    rw [crs_apply]
    ring
  have key (g : ℝ × ℝ →L[ℝ] ℝ) (hg : g q ≠ 0) (s : Set ℝ) :
      interior (g ⁻¹' s) = g ⁻¹' interior s := by
    have hmap : IsOpenMap g := g.isOpenMap (surjective_of_apply_ne_zero hg)
    exact (hmap.preimage_interior_eq_interior_preimage g.continuous s).symm
  rw [trap, interior_inter, interior_inter, key (dot q) (by simp [hq]),
    key (√3 • crs q - dot q) (by simp [hq, hzero]),
    key (√3 • crs q + dot q) (by simp [hq, hzero]), interior_Icc, interior_Iic, interior_Ici]
  simp only [abs_lt, smul_eq_mul, smul_apply, add_apply, sub_apply,
    mem_Ioi, mem_Iio, mem_Ioo, mem_preimage, mem_inter_iff]
  refine ⟨?_, ?_⟩ <;> rintro ⟨hd, hu, hl⟩ <;> refine ⟨hd, ?_, ?_⟩ <;> linarith

/-- The trapezoid around `q` has `q` in its interior. -/
theorem self_mem_interior_trap {q : ℝ × ℝ} (hq : dot q q = 4) :
    q ∈ interior (trap q) := by
  have hzero : crs q q = 0 := by
    rw [crs_apply]
    ring
  rw [mem_interior_trap hq, hq, hzero]
  norm_num

/-- If `q` has distance `2` from the origin, its trapezoid is a closed disc. -/
theorem isClosedDisc_trap {q : ℝ × ℝ}
    (hq : dot q q = 4) : CurveDiagram.IsClosedDisc (ℝ × ℝ) (trap q) := by
  have hnorm : q.1 * q.1 + q.2 * q.2 = 4 := by rw [← dot_apply, hq]
  have hcoord : ∀ u : ℝ, u ^ 2 ≤ 32 → |u| ≤ 8 := fun u hu =>
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hball : trap q ⊆ Metric.closedBall 0 8 := by
    intro z hz
    obtain ⟨⟨hone, height⟩, hsec⟩ := mem_trap.1 hz
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg 3)] at hsec
    have hroot : 1 ≤ √3 := one_le_sqrt.2 (by norm_num)
    have hle : |crs q z| ≤ dot q z :=
      (le_mul_of_one_le_left (abs_nonneg _) hroot).trans hsec
    have hcsq : crs q z ^ 2 ≤ dot q z ^ 2 := sq_le_sq' (abs_le.1 hle).1 (abs_le.1 hle).2
    have hdsq : dot q z ^ 2 ≤ 64 := by nlinarith
    have hlagrange : 4 * (z.1 ^ 2 + z.2 ^ 2) = dot q z ^ 2 + crs q z ^ 2 := by
      rw [dot_apply, crs_apply]
      linear_combination (-(z.1 ^ 2 + z.2 ^ 2)) * hnorm
    have hsum : z.1 ^ 2 + z.2 ^ 2 ≤ 32 := by linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨hcoord z.1 (by linarith [sq_nonneg z.2]), hcoord z.2 (by linarith [sq_nonneg z.1])⟩
  have hcompact : IsCompact (trap q) :=
    (isCompact_closedBall 0 8).of_isClosed_subset (isClosed_trap q) hball
  -- Carry the trapezoid over to the complex plane, where convex bodies are known to be discs.
  let E := Complex.equivRealProdCLM
  have hmem : E (E.symm q) ∈ interior (trap q) := by
    rw [E.apply_symm_apply]
    exact self_mem_interior_trap hq
  have hinside : E.symm q ∈ interior (E ⁻¹' trap q) :=
    preimage_interior_subset_interior_preimage E.continuous hmem
  have hconv := (convex_trap q).linear_preimage E.toLinearEquiv.toLinearMap
  obtain ⟨g, hg, hrange, -⟩ := CurveDiagram.exists_isEmbedding_range_eq_of_convex hconv
    (E.toHomeomorph.isCompact_preimage.2 hcompact) ⟨_, hinside⟩
  refine ⟨E ∘ g, E.toHomeomorph.isEmbedding.comp hg, ?_⟩
  rw [range_comp, hrange]
  exact image_preimage_eq _ E.surjective

/-! ### The two branches through a crossing -/

/-- The parameter shift of a branch: `0` for the first and `1 / 2` for the second. -/
def hOf (i : Bool) : ℝ :=
  if i then 1 / 2 else 0

/-- The sign attached to a Boolean. -/
def sgn (i : Bool) : ℝ :=
  if i then 1 else -1

/-- Signs have absolute value `1`. -/
theorem abs_sgn (i : Bool) : |sgn i| = 1 := by
  rcases i with _ | _ <;> simp [sgn]

/-- Negating the Boolean changes the sign. -/
theorem sgn_not (i : Bool) : sgn (!i) = -sgn i := by
  rcases i with _ | _ <;> simp [sgn]

/-- Modulo whole periods, each parameter is within `1 / 4` of one of the two branches. -/
theorem exists_leg (a r s : ℝ) :
    ∃ i ε, |ε| ≤ 1 / 4 ∧ torFun a s = torFun a (r + hOf i + ε) := by
  have key : ∀ (j : Bool) (n : ℤ), |s - r - hOf j - n| ≤ 1 / 4 →
      ∃ i ε, |ε| ≤ 1 / 4 ∧ torFun a s = torFun a (r + hOf i + ε) := by
    intro j n hn
    refine ⟨j, s - r - hOf j - n, hn, ?_⟩
    rw [← torFun_add_int a (r + hOf j + (s - r - hOf j - n)) n]
    congr 1
    ring
  have hfirst : hOf false = 0 := by simp [hOf]
  have hsecond : hOf true = 1 / 2 := by simp [hOf]
  have hnear := abs_sub_round (2 * (s - r))
  rcases Int.even_or_odd' (round (2 * (s - r))) with ⟨n, hn | hn⟩
  · refine key false n ?_
    rw [hn] at hnear
    push_cast at hnear
    rw [abs_le] at hnear ⊢
    constructor <;> linarith
  · refine key true n ?_
    rw [hn] at hnear
    push_cast at hnear
    rw [abs_le] at hnear ⊢
    constructor <;> linarith

variable {c p : ℝ}

/-- Both branches have the same polar angle, up to full turns. -/
theorem angle_leg (i : Bool) (ε : ℝ) :
    cos (4 * π * (hOf i + ε)) = cos (4 * π * ε) ∧
      sin (4 * π * (hOf i + ε)) = sin (4 * π * ε) := by
  cases i with
  | false => simp [hOf]
  | true =>
    have hturn : 4 * π * (hOf true + ε) = 4 * π * ε + 2 * π := by
      simp only [hOf, if_true]
      ring
    exact ⟨by rw [hturn, cos_add_two_pi], by rw [hturn, sin_add_two_pi]⟩

/-- The value of `cos (6 * π * ·)` along a leg that starts at a crossing. -/
theorem cos6_leg (hp : cos (6 * π * p) = 0) (i : Bool) (ε : ℝ) :
    cos (6 * π * (p + hOf i + ε)) =
      sgn i * (sin (6 * π * p) * sin (6 * π * ε)) := by
  cases i with
  | false =>
    have harg : 6 * π * (p + hOf false + ε) = 6 * π * p + 6 * π * ε := by simp [hOf]; ring
    rw [harg, cos_add, hp]
    simp [sgn]
  | true =>
    have harg : p + hOf true + ε = p + ε + 1 / 2 + ((0 : ℤ) : ℝ) := by simp [hOf]; ring
    rw [harg, cos6_half, mul_add, cos_add, hp]
    simp [sgn]

/-- Along a short leg, the only point over a crossing is the starting point. -/
theorem eq_zero_of_cos6_leg (hp : cos (6 * π * p) = 0) {i : Bool} {ε : ℝ}
    (hε : |ε| ≤ 1 / 24) (hcos : cos (6 * π * (p + hOf i + ε)) = 0) :
    ε = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.1 hε
  rw [cos6_leg hp] at hcos
  have hsign : sgn i ≠ 0 := abs_pos.1 (by rw [abs_sgn]; exact one_pos)
  have hprod := (mul_eq_zero.1 hcos).resolve_left hsign
  have hvanish := (mul_eq_zero.1 hprod).resolve_left (sin_ne_zero_of_cos_eq_zero hp)
  have hleft : -π < 6 * π * ε := by nlinarith [pi_pos]
  have hright : 6 * π * ε < π := by nlinarith [pi_pos]
  have hzero := (sin_eq_zero_iff_of_lt_of_lt hleft hright).1 hvanish
  simpa [pi_ne_zero] using hzero

/-- `dot` of a crossing, evaluated along the curve. -/
theorem dot_torFun (hp : cos (6 * π * p) = 0) (s : ℝ) :
    dot (torFun c p).1 (torFun c s).1 =
      2 * (2 + cos (6 * π * s)) * cos (4 * π * (s - p)) := by
  have hsplit : cos (4 * π * (s - p)) =
      cos (4 * π * s) * cos (4 * π * p) + sin (4 * π * s) * sin (4 * π * p) := by
    rw [mul_sub, cos_sub]
  rw [dot_apply, hsplit]
  simp only [torFun, hp]
  ring

/-- `crs` of a crossing, evaluated along the curve. -/
theorem crs_torFun (hp : cos (6 * π * p) = 0) (s : ℝ) :
    crs (torFun c p).1 (torFun c s).1 =
      2 * (2 + cos (6 * π * s)) * sin (4 * π * (s - p)) := by
  have hsplit : sin (4 * π * (s - p)) =
      sin (4 * π * s) * cos (4 * π * p) - cos (4 * π * s) * sin (4 * π * p) := by
    rw [mul_sub, sin_sub]
  rw [crs_apply, hsplit]
  simp only [torFun, hp]
  ring

/-- Each crossing has distance `2` from the origin. -/
theorem dot_self_torFun (hp : cos (6 * π * p) = 0) : dot (torFun c p).1 (torFun c p).1 = 4 := by
  have hself := dot_torFun (c := c) hp p
  rw [hp, sub_self, mul_zero, cos_zero] at hself
  rw [hself]
  norm_num

/-- The condition `√3 |sin θ| ≤ cos θ` is equivalent to `cos θ ≥ √3 / 2`, and likewise with strict
inequalities. -/
theorem sector_iff (θ : ℝ) :
    (|√3 * sin θ| ≤ cos θ ↔ √3 / 2 ≤ cos θ) ∧
      (|√3 * sin θ| < cos θ ↔ √3 / 2 < cos θ) := by
  have hroot : 0 ≤ √3 / 2 := by positivity
  by_cases hC : 0 ≤ cos θ
  · -- All the quantities are nonnegative, so we may compare squares.
    have hsq : |√3 * sin θ| ^ 2 = 3 - 3 * cos θ ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sin_sq]
      ring
    have h3 : (√3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, sq_sqrt (by norm_num)]
      norm_num
    have w₁ : |√3 * sin θ| ^ 2 ≤ cos θ ^ 2 ↔ |√3 * sin θ| ≤ cos θ :=
      pow_le_pow_iff_left₀ (abs_nonneg _) hC two_ne_zero
    have w₂ : |√3 * sin θ| ^ 2 < cos θ ^ 2 ↔ |√3 * sin θ| < cos θ :=
      pow_lt_pow_iff_left₀ (abs_nonneg _) hC two_ne_zero
    have s₁ : (√3 / 2) ^ 2 ≤ cos θ ^ 2 ↔ √3 / 2 ≤ cos θ :=
      pow_le_pow_iff_left₀ hroot hC two_ne_zero
    have s₂ : (√3 / 2) ^ 2 < cos θ ^ 2 ↔ √3 / 2 < cos θ :=
      pow_lt_pow_iff_left₀ hroot hC two_ne_zero
    rw [hsq] at w₁ w₂
    rw [h3] at s₁ s₂
    rw [← w₁, ← w₂, ← s₁, ← s₂]
    constructor <;> constructor <;> intro h <;> linarith
  · -- A negative cosine satisfies none of the four inequalities.
    have hneg : cos θ < 0 := not_le.1 hC
    have habs := abs_nonneg (√3 * sin θ)
    constructor <;> constructor <;> intro h <;> linarith

/-- The trapezoid of a crossing contains exactly those points of the curve whose angle to the
crossing is at most `π / 6`. -/
theorem mem_trap_torFun (hp : cos (6 * π * p) = 0) (s : ℝ) :
    (torFun c s).1 ∈ trap (torFun c p).1 ↔
      √3 / 2 ≤ cos (4 * π * (s - p)) := by
  have hlow : 1 ≤ 2 + cos (6 * π * s) := by linarith [neg_one_le_cos (6 * π * s)]
  have hhigh : 2 + cos (6 * π * s) ≤ 3 := by linarith [cos_le_one (6 * π * s)]
  have hfac : 0 < 2 * (2 + cos (6 * π * s)) := by linarith
  rw [mem_trap, dot_torFun hp, crs_torFun hp, mul_left_comm √3, abs_mul, abs_of_pos hfac,
    mul_le_mul_iff_right₀ hfac, (sector_iff _).1]
  refine ⟨fun hc => hc.2, fun hc => ⟨?_, hc⟩⟩
  have hroot : 1 ≤ √3 := one_le_sqrt.2 (by norm_num)
  have hhalf : 1 / 2 ≤ cos (4 * π * (s - p)) := by linarith
  have hone := cos_le_one (4 * π * (s - p))
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hlow) (sub_nonneg.2 hhalf)]
  · nlinarith [mul_nonneg hfac.le (sub_nonneg.2 hone)]

/-- The interior of the trapezoid of a crossing contains exactly those points of the curve whose
angle to the crossing is less than `π / 6`. -/
theorem mem_interior_trap_torFun (hp : cos (6 * π * p) = 0) (s : ℝ) :
    (torFun c s).1 ∈ interior (trap (torFun c p).1) ↔
      √3 / 2 < cos (4 * π * (s - p)) := by
  have hlow : 1 ≤ 2 + cos (6 * π * s) := by linarith [neg_one_le_cos (6 * π * s)]
  have hhigh : 2 + cos (6 * π * s) ≤ 3 := by linarith [cos_le_one (6 * π * s)]
  have hfac : 0 < 2 * (2 + cos (6 * π * s)) := by linarith
  rw [mem_interior_trap (dot_self_torFun hp), dot_torFun hp, crs_torFun hp, mul_left_comm √3,
    abs_mul, abs_of_pos hfac, mul_lt_mul_iff_right₀ hfac, (sector_iff _).2]
  refine ⟨fun hc => hc.2, fun hc => ⟨?_, hc⟩⟩
  have hroot : 1 ≤ √3 := one_le_sqrt.2 (by norm_num)
  have hhalf : 1 / 2 < cos (4 * π * (s - p)) := by linarith
  have hone := cos_le_one (4 * π * (s - p))
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hlow) (sub_nonneg.2 hhalf.le)]
  · nlinarith [mul_nonneg hfac.le (sub_nonneg.2 hone)]

/-- For a leg of length at most `1 / 4`, being in the trapezoid means length at most `1 / 24`, and
being in its interior means length less than `1 / 24`. -/
theorem leg_mem_iff (hp : cos (6 * π * p) = 0) (i : Bool) {ε : ℝ}
    (hε : |ε| ≤ 1 / 4) :
    ((torFun c (p + hOf i + ε)).1 ∈ trap (torFun c p).1 ↔
        |ε| ≤ 1 / 24) ∧
      ((torFun c (p + hOf i + ε)).1 ∈ interior (trap (torFun c p).1) ↔
        |ε| < 1 / 24) := by
  have harg : p + hOf i + ε - p = hOf i + ε := by ring
  have hfour : 0 < 4 * π := by positivity
  have hangle : 4 * π * |ε| ∈ Icc 0 π := ⟨by positivity, by nlinarith [pi_pos]⟩
  have hsixth : π / 6 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  rw [mem_trap_torFun hp, mem_interior_trap_torFun hp, ← cos_pi_div_six, harg, (angle_leg i ε).1,
    ← cos_abs (4 * π * ε), abs_mul, abs_of_pos hfour, strictAntiOn_cos.le_iff_ge hsixth hangle,
    strictAntiOn_cos.lt_iff_gt hsixth hangle]
  refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, ⟨fun hm => ?_, fun hm => ?_⟩⟩ <;>
    nlinarith [pi_pos]

/-- Short legs from the crossing have no common point apart from the crossing itself. -/
theorem leg_inj (hp : cos (6 * π * p) = 0)
    {i j : Bool} {ε η : ℝ} (hε : |ε| ≤ 1 / 24) (hη : |η| ≤ 1 / 24)
    (hmeet : (torFun c (p + hOf i + ε)).1 =
      (torFun c (p + hOf j + η)).1) :
    ε = η ∧ (i = j ∨ ε = 0) := by
  obtain ⟨hεl, hεu⟩ := abs_le.1 hε
  obtain ⟨hηl, hηu⟩ := abs_le.1 hη
  rcases torFun_proj_eq hmeet with ⟨n, hn⟩ | ⟨hcos, n, hn⟩
  · have hlow : (-1 : ℝ) < n := by
      cases i <;> cases j <;> simp [hOf] at hn <;> linarith
    have hupp : (n : ℝ) < 1 := by
      cases i <;> cases j <;> simp [hOf] at hn <;> linarith
    have hn0 : n = 0 := by
      have w₁ : (-1 : ℤ) < n := by exact_mod_cast hlow
      have w₂ : n < (1 : ℤ) := by exact_mod_cast hupp
      omega
    subst hn0
    cases i <;> cases j <;> simp [hOf] at hn ⊢ <;> linarith
  · have hcos' : cos (6 * π * (p + hOf j + η)) = 0 := by
      rw [hn, cos6_half, hcos, neg_zero]
    have hzero : ε = 0 := eq_zero_of_cos6_leg hp hε hcos
    have hzero' : η = 0 := eq_zero_of_cos6_leg hp hη hcos'
    exact ⟨hzero.trans hzero'.symm, Or.inr hzero⟩

/-- The starting point of either branch projects to the crossing. -/
theorem torFun_fst_hOf
    (hp : cos (6 * π * p) = 0) (i : Bool) :
    (torFun c (p + hOf i)).1 =
      (torFun c p).1 := by
  cases i with
  | false => simp [hOf]
  | true => exact torFun_fst_half hp

variable (hc : c ≠ 0)

/-- The picture of the torus diagram consists of the projected points of the curve. -/
theorem mem_image_torus {z : ℝ × ℝ} :
    z ∈ (torus c hc).image ↔ ∃ s, (torFun c s).1 = z :=
  mem_iUnion.trans ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨(0 : Fin 1), hz⟩⟩

/-- Inside the trapezoid one sees exactly the four legs of length `1 / 24`. -/
theorem mem_image_trap
    (hp : cos (6 * π * p) = 0) {z : ℝ × ℝ} :
    z ∈ (torus c hc).image ∩ trap (torFun c p).1 ↔
      ∃ i ε, |ε| ≤ 1 / 24 ∧ (torFun c (p + hOf i + ε)).1 = z := by
  constructor
  · rintro ⟨hz, htr⟩
    obtain ⟨s, rfl⟩ := (mem_image_torus hc).1 hz
    obtain ⟨i, ε, hε, hleg⟩ := exists_leg c p s
    rw [hleg] at htr ⊢
    exact ⟨i, ε, (leg_mem_iff hp i hε).1.1 htr, rfl⟩
  · rintro ⟨i, ε, hε, rfl⟩
    have hquarter : |ε| ≤ 1 / 4 := hε.trans (by norm_num)
    exact ⟨(mem_image_torus hc).2 ⟨_, rfl⟩, (leg_mem_iff hp i hquarter).1.2 hε⟩

/-- The trapezoid about a crossing contains no further crossing. -/
theorem crossings_inter_trap
    (hp : cos (6 * π * p) = 0) :
    (torus c hc).crossings ∩ trap (torFun c p).1 =
      {(torFun c p).1} := by
  ext z
  constructor
  · rintro ⟨hcr, htr⟩
    obtain ⟨s, hs, rfl⟩ := (mem_crossings_torus hc).1 hcr
    obtain ⟨i, ε, hε, hleg⟩ := exists_leg c p s
    -- the shifted parameter is again one of a crossing
    have hcos : cos (6 * π * (p + hOf i + ε)) = 0 := by
      rcases torFun_proj_eq (congrArg Prod.fst hleg) with ⟨m, hm⟩ | ⟨-, m, hm⟩
      · obtain ⟨j, -, q, rfl⟩ := exists_eq_sP_add_int hs
        have hturns : 6 * π * (p + hOf i + ε) =
            6 * π * sP j + ((3 * (q + m) : ℤ) : ℝ) * (2 * π) := by
          rw [hm]
          push_cast
          ring
        rw [hturns, cos_add_int_mul_two_pi, cos_sP]
      · rw [hm, cos6_half, hs, neg_zero]
    rw [hleg] at htr ⊢
    have hzero : ε = 0 := eq_zero_of_cos6_leg hp ((leg_mem_iff hp i hε).1.1 htr) hcos
    rw [hzero, add_zero]
    exact torFun_fst_hOf hp i
  · rintro rfl
    have hin := self_mem_interior_trap (dot_self_torFun (c := c) hp)
    exact ⟨(mem_crossings_torus hc).2 ⟨p, hp, rfl⟩, interior_subset hin⟩

/-- The exit point from the trapezoid of the leg on branch `l.1` that runs in direction `l.2`. -/
def rimPt (a r : ℝ) (l : Bool × Bool) :
    ℝ × ℝ :=
  (torFun a (r + hOf l.1 + sgn l.2 / 24)).1

/-- A leg reaches the rim after parameter length `1 / 24`. -/
theorem abs_rim (a : Bool) :
    |sgn a / 24| = 1 / 24 := by
  rw [abs_div, abs_sgn, abs_of_pos (by norm_num : (0 : ℝ) < 24)]

/-- Different legs have different exit points. -/
theorem rimPt_injective (hp : cos (6 * π * p) = 0) :
    Function.Injective (rimPt c p) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hz
  obtain ⟨hs, hbranch⟩ := leg_inj hp (abs_rim a).le (abs_rim b).le hz
  have hdir : a = b := by cases a <;> cases b <;> first | rfl | norm_num [sgn] at hs
  have hne : sgn a / 24 ≠ 0 := fun hzero => by
    have habs := abs_rim a
    rw [hzero, abs_zero] at habs
    norm_num at habs
  exact Prod.ext (hbranch.resolve_right hne) hdir

/-- On the frontier of the trapezoid the picture consists of the rim points. -/
theorem rim_eq (hp : cos (6 * π * p) = 0) :
    (torus c hc).image ∩ frontier (trap (torFun c p).1) =
      range (rimPt c p) := by
  have hfr := (isClosed_trap (torFun c p).1).frontier_eq
  ext z
  rw [hfr, ← inter_sdiff_assoc, mem_sdiff, mem_image_trap hc hp]
  constructor
  · rintro ⟨⟨i, ε, hε, rfl⟩, hout⟩
    rw [(leg_mem_iff hp i (hε.trans (by norm_num))).2, not_lt] at hout
    have hlen : |ε| = 1 / 24 := le_antisymm hε hout
    rcases (abs_eq (by norm_num)).1 hlen with rfl | rfl
    · refine ⟨(i, true), ?_⟩
      simp [rimPt, sgn]
    · refine ⟨(i, false), ?_⟩
      simp [rimPt, sgn, neg_div]
  · rintro ⟨⟨i, a⟩, rfl⟩
    refine ⟨⟨i, _, (abs_rim a).le, rfl⟩, fun hin => ?_⟩
    have hlt := (leg_mem_iff hp i ((abs_rim a).le.trans (by norm_num))).2.1 hin
    exact hlt.ne (abs_rim a)

/-- There are four points of the picture on the frontier of the trapezoid. -/
theorem rim_ncard (hp : cos (6 * π * p) = 0) :
    ((torus c hc).image ∩
      frontier (trap (torFun c p).1)).ncard = 4 := by
  have hinj : Function.Injective (rimPt c p) := rimPt_injective hp
  rw [rim_eq hc hp, ncard_range_of_injective hinj]
  simp

/-- Removing the crossing cuts the picture in the trapezoid into four half-open legs. -/
theorem ncomp_legs (hp : cos (6 * π * p) = 0) :
    CurveDiagram.ncomp
      (((torus c hc).image ∩ trap (torFun c p).1) \
        {(torFun c p).1}) = 4 := by
  let leg : Bool × Bool → ℝ → ℝ × ℝ :=
    fun l t => (torFun c (p + hOf l.1 + sgn l.2 * t)).1
  have hleg (l : Bool × Bool) : Continuous (leg l) := by
    have haff : Continuous fun t : ℝ => p + hOf l.1 + sgn l.2 * t := by fun_prop
    exact (continuous_torFun_fst c).comp haff
  have hshort : ∀ a t, t ∈ Icc (0 : ℝ) (1 / 24) → |sgn a * t| ≤ 1 / 24 := by
    intro a t ht
    calc |sgn a * t| = |t| := by rw [abs_mul, abs_sgn, one_mul]
      _ = t := abs_of_nonneg ht.1
      _ ≤ 1 / 24 := ht.2
  have hnz : ∀ (a : Bool) (t : ℝ), 0 < t → sgn a * t ≠ 0 := by
    intro a t ht
    have hsgn : sgn a ≠ 0 := by cases a <;> simp [sgn]
    exact mul_ne_zero hsgn ht.ne'
  have hunion : ((torus c hc).image ∩ trap (torFun c p).1) \ {(torFun c p).1} =
      ⋃ l, leg l '' Ioc 0 (1 / 24) := by
    ext z
    rw [mem_iUnion, mem_sdiff, mem_image_trap hc hp]
    constructor
    · rintro ⟨⟨i, ε, hε, rfl⟩, hoff⟩
      have hε0 : ε ≠ 0 := fun hz => hoff (by rw [hz, add_zero]; exact torFun_fst_hOf hp i)
      rcases lt_or_gt_of_ne hε0 with hneg | hpos
      · have hlen : -ε ≤ 1 / 24 := by linarith [(abs_le.1 hε).1]
        refine ⟨(i, false), -ε, ⟨neg_pos.2 hneg, hlen⟩, ?_⟩
        simp [leg, sgn]
      · refine ⟨(i, true), ε, ⟨hpos, (abs_le.1 hε).2⟩, ?_⟩
        simp [leg, sgn]
    · rintro ⟨⟨i, a⟩, t, ht, rfl⟩
      have hlen := hshort a t (Ioc_subset_Icc_self ht)
      refine ⟨⟨i, _, hlen, rfl⟩, fun hx => ?_⟩
      have hstart : (torFun c (p + hOf i + sgn a * t)).1 = (torFun c (p + hOf i + 0)).1 := by
        rw [add_zero, torFun_fst_hOf hp i]
        exact hx
      have hzero := (leg_inj hp hlen (by norm_num) hstart).1
      exact hnz a t ht.1 hzero
  have hconn (l : Bool × Bool) : IsConnected (leg l '' Ioc 0 (1 / 24)) :=
    IsConnected.image (isConnected_Ioc (by norm_num)) _ (hleg l).continuousOn
  -- the closure of a leg adds only the crossing, which the other legs avoid
  have hsep (l m : Bool × Bool) (hlm : l ≠ m) :
      Disjoint (closure (leg l '' Ioc 0 (1 / 24))) (leg m '' Ioc 0 (1 / 24)) := by
    have hclosed : IsClosed (leg l '' Icc 0 (1 / 24)) :=
      (isCompact_Icc.image (hleg l)).isClosed
    have hsub : closure (leg l '' Ioc 0 (1 / 24)) ⊆ leg l '' Icc 0 (1 / 24) :=
      closure_minimal (image_mono Ioc_subset_Icc_self) hclosed
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨s, hs, rfl⟩ := hsub hz
    obtain ⟨t, ht, hmeet⟩ := hz'
    obtain ⟨i, a⟩ := l
    obtain ⟨j, b⟩ := m
    obtain ⟨hpar, hor⟩ :=
      leg_inj hp (hshort b t (Ioc_subset_Icc_self ht)) (hshort a s hs) hmeet
    have hdir : b = a := by
      cases a <;> cases b <;> simp [sgn] at hpar ⊢ <;> linarith [hs.1, ht.1]
    have hbranch : j = i := hor.resolve_right (hnz b t ht.1)
    exact hlm (Prod.ext hbranch.symm hdir.symm)
  rw [hunion, CurveDiagram.ncomp_iUnion_eq_card _ hconn fun l m hlm => hsep l m hlm]
  simp

/-- Following a branch from the crossing in a given direction, one leaves the trapezoid at the
corresponding rim point. -/
theorem torus_legExit (hp : cos (6 * π * p) = 0) (i a : Bool) :
    (torus c hc).LegExit (trap (torFun c p).1)
      (0 : Fin 1) (p + hOf i) (if a then 1 else -1)
      (rimPt c p (i, a)) := by
  have hcast : ((if a then 1 else -1 : SignType) : ℝ) = sgn a := by cases a <;> simp [sgn]
  have hinside : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 24 →
      ((torFun c (p + hOf i + sgn a * t)).1 ∈ interior (trap (torFun c p).1) ↔
        t < 1 / 24) := by
    intro t ht₀ ht₁
    have hlen : |sgn a * t| = t := by rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg ht₀]
    have hquarter : |sgn a * t| ≤ 1 / 4 := by rw [hlen]; linarith
    rw [(leg_mem_iff hp i hquarter).2, hlen]
  refine ⟨1 / 24, by norm_num, ?_, ?_, ?_⟩
  · show (torFun c (p + hOf i + _ * (1 / 24))).1 = _
    rw [hcast, rimPt, mul_one_div]
  · rw [rimPt, ← mul_one_div, hinside _ (by norm_num) le_rfl]
    exact lt_irrefl _
  · intro t ht
    show (torFun c (p + hOf i + _ * t)).1 ∈ interior (trap (torFun c p).1)
    rw [hcast, hinside t ht.1.le ht.2.le]
    exact ht.2

/-! ### The two arcs that replace a crossing -/

/-- For the arc whose end on the first branch has direction `a`, the direction of its end on the
second branch. -/
def partner (u a : Bool) : Bool :=
  if u then a else !a

/-- Tells whether the smoothing `i` connects ends of equal direction. -/
def sameOf (a : ℝ) (i : Bool) : Bool :=
  decide ((if i then 1 else -1 : SignType) * -SignType.sign a = 1)

/-- The arc from one rim point to its partner.  It is the straight segment, except that a segment
with both ends on one side of the trapezoid is bent towards the middle. -/
def arcPath (a r : ℝ) (u e : Bool) :
    Path (rimPt a r (false, e))
      (rimPt a r (true, partner u e)) where
  toFun t :=
    let z := (1 - (t : ℝ)) • rimPt a r (false, e) +
      (t : ℝ) • rimPt a r (true, partner u e)
    z + ((if u then -((t : ℝ) * (1 - t)) else 0) * crs (torFun a r).1 z / 4) •
      (-(torFun a r).1.2, (torFun a r).1.1)
  continuous_toFun := by
    cases u <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  source' := by simp
  target' := by simp

/-- How far a rim point is from the origin. -/
def rimRad (r : ℝ) (i a : Bool) : ℝ :=
  2 + cos (6 * π * (r + hOf i + sgn a / 24))

/-- The radius of a rim point lies between `1` and `3`. -/
theorem rimRad_bounds (r : ℝ) (i a : Bool) :
    1 ≤ rimRad r i a ∧ rimRad r i a ≤ 3 := by
  have hlow := neg_one_le_cos (6 * π * (r + hOf i + sgn a / 24))
  have hupp := cos_le_one (6 * π * (r + hOf i + sgn a / 24))
  rw [rimRad]
  constructor <;> linarith

/-- The radius of a rim point, computed from the six-fold sine at the crossing. -/
theorem rimRad_eq (hp : cos (6 * π * p) = 0) (i a : Bool) :
    rimRad p i a =
      2 + sgn i * sgn a * (sin (6 * π * p) * sin (π / 4)) := by
  have hodd : sin (sgn a * (π / 4)) = sgn a * sin (π / 4) := by cases a <;> simp [sgn]
  have hang : 6 * π * (sgn a / 24) = sgn a * (π / 4) := by ring
  rw [rimRad, cos6_leg hp, hang, hodd]
  ring

/-- Rim points of opposite direction on the two branches are equally far from the origin. -/
theorem rimRad_cross (hp : cos (6 * π * p) = 0) (a : Bool) :
    rimRad p true (!a) = rimRad p false a := by
  simp only [rimRad_eq hp]
  cases a <;> simp [sgn]

/-- Rim points of equal direction on the two branches are not equally far from the origin. -/
theorem rimRad_ne (hp : cos (6 * π * p) = 0) (a : Bool) :
    rimRad p true a ≠ rimRad p false a := by
  intro heq
  have hroot : sin (π / 4) ≠ 0 := by
    rw [sin_pi_div_four]
    positivity
  have hprod := mul_ne_zero (sin_ne_zero_of_cos_eq_zero hp) hroot
  have hsgn : sgn a ≠ 0 := by cases a <;> simp [sgn]
  have ht : sgn true = 1 := by simp [sgn]
  have hf : sgn false = -1 := by simp [sgn]
  have heq' : 2 + sgn true * sgn a * (sin (6 * π * p) * sin (π / 4)) =
      2 + sgn false * sgn a * (sin (6 * π * p) * sin (π / 4)) :=
    (rimRad_eq hp true a).symm.trans (heq.trans (rimRad_eq hp false a))
  rw [ht, hf] at heq'
  exact mul_ne_zero hsgn hprod (by linarith)

/-- The scalar product and the determinant of the crossing with a rim point. -/
theorem coord_rim (hp : cos (6 * π * p) = 0) (i a : Bool) :
    dot (torFun c p).1 (rimPt c p (i, a)) =
        √3 * rimRad p i a ∧
      crs (torFun c p).1 (rimPt c p (i, a)) =
        sgn a * rimRad p i a := by
  have hpt : rimPt c p (i, a) = (torFun c (p + hOf i + sgn a / 24)).1 := rfl
  have hcos : cos (sgn a * (π / 6)) = √3 / 2 := by cases a <;> simp [sgn, cos_pi_div_six]
  have hsin : sin (sgn a * (π / 6)) = sgn a * (1 / 2) := by
    cases a <;> simp [sgn, sin_pi_div_six]
  have hshift : p + hOf i + sgn a / 24 - p = hOf i + sgn a / 24 := by ring
  have hang : 4 * π * (sgn a / 24) = sgn a * (π / 6) := by ring
  obtain ⟨hC, hS⟩ := angle_leg i (sgn a / 24)
  rw [hang, hcos] at hC
  rw [hang, hsin] at hS
  rw [hpt, dot_torFun hp, crs_torFun hp, hshift, hC, hS, rimRad]
  constructor <;> ring

/-- The radius at time `t` on an arc, interpolated between the radii of its ends. -/
def arcRad (r : ℝ) (u a : Bool) (t : ℝ) : ℝ :=
  (1 - t) * rimRad r false a +
    t * rimRad r true (partner u a)

/-- Where a point of an arc sits across the sector, on a scale from `-1` to `1`. -/
def arcAcross (u : Bool) (t : ℝ) : ℝ :=
  if u then 1 - t * (1 - t) else 1 - 2 * t

/-- The scalar product and the determinant of the crossing with a point of an arc. -/
theorem coord_arc (hp : cos (6 * π * p) = 0)
    (u a : Bool) (t : unitInterval) :
    dot (torFun c p).1 (arcPath c p u a t) =
        √3 * arcRad p u a t ∧
      crs (torFun c p).1 (arcPath c p u a t) =
        sgn a * arcRad p u a t * arcAcross u t := by
  -- a quarter turn of `q` is orthogonal to `q`
  have hperp (q : ℝ × ℝ) :
      dot q (-q.2, q.1) = 0 ∧ crs q (-q.2, q.1) = dot q q := by
    simp only [dot_apply, crs_apply]
    constructor <;> ring
  obtain ⟨horth, hturn⟩ := hperp (torFun c p).1
  rw [dot_self_torFun hp] at hturn
  obtain ⟨hd₀, hx₀⟩ := coord_rim (c := c) hp false a
  obtain ⟨hd₁, hx₁⟩ := coord_rim (c := c) hp true (partner u a)
  show dot (torFun c p).1 (_ + _) = _ ∧
    crs (torFun c p).1 (_ + _) = _
  simp only [map_add, map_smul, smul_eq_mul, horth, hturn]
  rw [hd₀, hd₁, hx₀, hx₁, arcRad]
  cases u
  · simp only [partner, arcAcross, Bool.false_eq_true, if_false, sgn_not, rimRad_cross hp]
    constructor <;> ring
  · simp only [partner, arcAcross, if_true]
    constructor <;> ring

/-- All radii along an arc are between `1` and `3`. -/
theorem arcRad_bounds (r : ℝ) (u a : Bool) (t : unitInterval) :
    1 ≤ arcRad r u a t ∧ arcRad r u a t ≤ 3 := by
  obtain ⟨hl, hu⟩ := rimRad_bounds r false a
  obtain ⟨hl', hu'⟩ := rimRad_bounds r true (partner u a)
  have ht : (0 : ℝ) ≤ t := t.2.1
  have ht' : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
  rw [arcRad]
  constructor
  · nlinarith [mul_nonneg ht' (sub_nonneg.2 hl), mul_nonneg ht (sub_nonneg.2 hl')]
  · nlinarith [mul_nonneg ht' (sub_nonneg.2 hu), mul_nonneg ht (sub_nonneg.2 hu')]

/-- An arc stays in the closed sector, and in the open one except at its ends. -/
theorem abs_arcAcross (u : Bool) (t : unitInterval) :
    |arcAcross u t| ≤ 1 ∧
      (0 < (t : ℝ) → (t : ℝ) < 1 → |arcAcross u t| < 1) := by
  have hlow : (0 : ℝ) ≤ t := t.2.1
  have hupp : (t : ℝ) ≤ 1 := t.2.2
  cases u with
  | false =>
    have hval : arcAcross false t = 1 - 2 * (t : ℝ) := by simp [arcAcross]
    rw [hval, abs_le, abs_lt]
    refine ⟨⟨?_, ?_⟩, fun ht₀ ht₁ => ⟨?_, ?_⟩⟩ <;> linarith
  | true =>
    have hval : arcAcross true t = 1 - (t : ℝ) * (1 - t) := by simp [arcAcross]
    have hmul : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg hlow (sub_nonneg.2 hupp)
    have hle : (t : ℝ) * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (t : ℝ)]
    rw [hval, abs_le, abs_lt]
    refine ⟨⟨by linarith, by linarith⟩, fun ht₀ ht₁ => ⟨by linarith, ?_⟩⟩
    linarith [mul_pos ht₀ (sub_pos.2 ht₁)]

/-- Every point of an arc lies in the trapezoid, and in its interior unless it is an end. -/
theorem arc_mem (hp : cos (6 * π * p) = 0)
    (u a : Bool) (t : unitInterval) :
    arcPath c p u a t ∈ trap (torFun c p).1 ∧
      (0 < (t : ℝ) → (t : ℝ) < 1 →
        arcPath c p u a t ∈ interior (trap (torFun c p).1)) := by
  obtain ⟨hlow, hupp⟩ := arcRad_bounds p u a t
  obtain ⟨hdot, hcrs⟩ := coord_arc (c := c) hp u a t
  obtain ⟨hle, hlt⟩ := abs_arcAcross u t
  have s1 : 1 < √3 := by rw [lt_sqrt zero_le_one]; norm_num
  have s2 : √3 < 2 := by rw [sqrt_lt' two_pos]; norm_num
  have s0 : 0 < √3 := by linarith
  have r0 : 0 < arcRad p u a t := by linarith
  have hpos : 0 < √3 * arcRad p u a t := mul_pos s0 r0
  have hgt : 1 < √3 * arcRad p u a t := by
    nlinarith [mul_nonneg (sub_nonneg.2 s1.le) (sub_nonneg.2 hlow)]
  have hlt8 : √3 * arcRad p u a t < 8 := by
    nlinarith [mul_nonneg (sub_nonneg.2 s2.le) (sub_nonneg.2 hlow)]
  have hwidth : |√3 * crs (torFun c p).1 (arcPath c p u a t)| =
      √3 * arcRad p u a t * |arcAcross u t| := by
    rw [hcrs, abs_mul, abs_mul, abs_mul, abs_sgn, abs_of_pos s0, abs_of_pos r0]
    ring
  refine ⟨?_, fun ht₀ ht₁ => ?_⟩
  · rw [mem_trap, hdot, hwidth]
    exact ⟨⟨hgt.le, hlt8.le⟩, mul_le_of_le_one_right hpos.le hle⟩
  · rw [mem_interior_trap (dot_self_torFun hp), hdot, hwidth]
    exact ⟨⟨hgt, hlt8⟩, mul_lt_of_lt_one_right hpos (hlt ht₀ ht₁)⟩

/-- Different parameters give different points of an arc. -/
theorem arc_injective (hp : cos (6 * π * p) = 0) (u a : Bool) :
    Function.Injective (arcPath c p u a) := by
  intro s t hst
  have hd : √3 * arcRad p u a s = √3 * arcRad p u a t := by
    rw [← (coord_arc (c := c) hp u a s).1, ← (coord_arc (c := c) hp u a t).1, hst]
  have hr : sgn a * arcRad p u a s * arcAcross u s =
      sgn a * arcRad p u a t * arcAcross u t := by
    rw [← (coord_arc (c := c) hp u a s).2, ← (coord_arc (c := c) hp u a t).2, hst]
  have hrad := mul_left_cancel₀ (by positivity : (√3 : ℝ) ≠ 0) hd
  refine Subtype.ext ?_
  cases u
  · -- across the trapezoid the position determines the parameter
    have hne : sgn a * arcRad p false a t ≠ 0 :=
      mul_ne_zero (by cases a <;> simp [sgn])
        (zero_lt_one.trans_le (arcRad_bounds p false a t).1).ne'
    rw [hrad] at hr
    have hpar := mul_left_cancel₀ hne hr
    simp only [arcAcross, Bool.false_eq_true, if_false] at hpar
    linarith
  · -- along one side the radius does
    simp only [arcRad, partner, if_true] at hrad
    exact mul_right_cancel₀ (sub_ne_zero.2 (rimRad_ne hp a)) (by linear_combination hrad)

/-- The arcs from the two upper ends have no point in common. -/
theorem arc_disjoint {p : ℝ} (hp : cos (6 * π * p) = 0) (u : Bool) :
    Disjoint (range (arcPath c p u true))
      (range (arcPath c p u false)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, hst⟩
  have hd : √3 * arcRad p u false t = √3 * arcRad p u true s := by
    rw [← (coord_arc (c := c) hp u false t).1, ← (coord_arc (c := c) hp u true s).1, hst]
  have hr : sgn false * arcRad p u false t * arcAcross u t =
      sgn true * arcRad p u true s * arcAcross u s := by
    rw [← (coord_arc (c := c) hp u false t).2, ← (coord_arc (c := c) hp u true s).2, hst]
  cases u
  · -- both radii are constant, and they differ
    have hrad := mul_left_cancel₀ (by positivity : (√3 : ℝ) ≠ 0) hd
    simp only [arcRad, partner, rimRad_cross hp, Bool.false_eq_true, if_false] at hrad
    have hcross : rimRad p true true = rimRad p false false := rimRad_cross hp false
    refine rimRad_ne hp true ?_
    rw [hcross]
    linarith
  · -- the arcs are on different sides of the ray through the crossing
    have hside : ∀ x : unitInterval, 0 < arcAcross true x := fun x => by
      simp only [arcAcross, if_true]
      nlinarith [sq_nonneg (2 * (x : ℝ) - 1)]
    have hs := mul_pos (zero_lt_one.trans_le (arcRad_bounds p true true s).1) (hside s)
    have ht := mul_pos (zero_lt_one.trans_le (arcRad_bounds p true false t).1) (hside t)
    simp [sgn] at hr
    linarith

/-- A point of an arc outside the interior of the trapezoid is one of the two ends. -/
theorem arc_endpoint (hp : cos (6 * π * p) = 0)
    (u a : Bool) (t : unitInterval)
    (ht : arcPath c p u a t ∉ interior (trap (torFun c p).1)) :
    arcPath c p u a t = rimPt c p (false, a) ∨
      arcPath c p u a t = rimPt c p (true, partner u a) := by
  by_cases hzero : (t : ℝ) = 0
  · exact .inl (by rw [show t = 0 from Subtype.ext hzero, Path.source])
  by_cases hone : (t : ℝ) = 1
  · exact .inr (by rw [show t = 1 from Subtype.ext hone, Path.target])
  exact (ht ((arc_mem hp u a t).2 (lt_of_le_of_ne t.2.1 (Ne.symm hzero))
    (lt_of_le_of_ne t.2.2 hone))).elim

/-- `IsSmoothingAt` asks for the lower end of an arc in the direction given by `partner`. -/
theorem legDir_eq (i : Bool) {d : SignType}
    (hd : d = 1 ∨ d = -1) (hne : c ≠ 0) :
    (if i then 1 else -1 : SignType) * -SignType.sign c * d =
      if partner (sameOf c i) (decide (d = 1)) then 1 else -1 := by
  have hsign : SignType.sign c = -1 ∨ SignType.sign c = 1 := by
    rcases hne.lt_or_gt with h | h
    · exact .inl (sign_neg h)
    · exact .inr (sign_pos h)
  rcases hsign with h | h
  all_goals
    simp only [sameOf, h]
    cases i <;> rcases hd with rfl | rfl <;> decide

/-- The picture in the trapezoid as two parametrised branches through the crossing, stated as in
the definition of `IsSmoothingAt`. -/
theorem torus_arc_clauses (hp : cos (6 * π * p) = 0) :
    ∃ l₁ r₁ l₂ r₂ : ℝ,
      p ∈ Ioo l₁ r₁ ∧
      p + 1 / 2 ∈ Ioo l₂ r₂ ∧
      (torus c hc).image ∩ trap (torFun c p).1 =
          (fun s => (torFun c s).1) '' Icc l₁ r₁ ∪
            (fun s => (torFun c s).1) '' Icc l₂ r₂ ∧
      InjOn (fun s => (torFun c s).1) (Icc l₁ r₁) ∧
      InjOn (fun s => (torFun c s).1) (Icc l₂ r₂) ∧
      (∀ s ∈ Ioo l₁ r₁, (torFun c s).1 ∈ interior (trap (torFun c p).1)) ∧
      (∀ s ∈ Ioo l₂ r₂, (torFun c s).1 ∈ interior (trap (torFun c p).1)) ∧
      (fun s => (torFun c s).1) '' Icc l₁ r₁ ∩
          (fun s => (torFun c s).1) '' Icc l₂ r₂ =
        {(torFun c p).1} ∧
      (torus c hc).image ∩
          frontier (trap (torFun c p).1) =
        {(torFun c l₁).1, (torFun c r₁).1,
          (torFun c l₂).1, (torFun c r₂).1} := by
  have hshift (i : Bool) (s : ℝ) : p + hOf i + (s - p - hOf i) = s := by ring
  have hnear (i : Bool) (s : ℝ)
      (hs : s ∈ Icc (p + hOf i + -1 / 24) (p + hOf i + 1 / 24)) :
      |s - p - hOf i| ≤ 1 / 24 := by
    obtain ⟨hl, hr⟩ := hs
    rw [abs_le]
    constructor <;> linarith
  have hinj (i : Bool) : InjOn (fun s => (torFun c s).1)
      (Icc (p + hOf i + -1 / 24) (p + hOf i + 1 / 24)) := by
    intro s hs t ht hmeet
    have heq : (torFun c (p + hOf i + (s - p - hOf i))).1 =
        (torFun c (p + hOf i + (t - p - hOf i))).1 := by
      rw [hshift, hshift]
      exact hmeet
    have hst := (leg_inj hp (hnear i s hs) (hnear i t ht) heq).1
    linarith
  have hopen (i : Bool) (s : ℝ)
      (hs : s ∈ Ioo (p + hOf i + -1 / 24) (p + hOf i + 1 / 24)) :
      (torFun c s).1 ∈ interior (trap (torFun c p).1) := by
    obtain ⟨hl, hr⟩ := hs
    have hlen : |s - p - hOf i| < 1 / 24 := by
      rw [abs_lt]
      constructor <;> linarith
    have hquarter : |s - p - hOf i| ≤ 1 / 4 := by linarith
    rw [← hshift i s]
    exact (leg_mem_iff hp i hquarter).2.2 hlen
  have hfirst : p ∈ Ioo (p + hOf false + -1 / 24) (p + hOf false + 1 / 24) := by
    simp only [hOf, Bool.false_eq_true, if_false, mem_Ioo]
    constructor <;> linarith
  have hsecond : p + 1 / 2 ∈ Ioo (p + hOf true + -1 / 24) (p + hOf true + 1 / 24) := by
    simp only [hOf, if_true, mem_Ioo]
    constructor <;> linarith
  have hcentre (i : Bool) :
      p + hOf i ∈ Icc (p + hOf i + -1 / 24) (p + hOf i + 1 / 24) :=
    ⟨by linarith, by linarith⟩
  refine ⟨p + hOf false + -1 / 24, p + hOf false + 1 / 24,
    p + hOf true + -1 / 24, p + hOf true + 1 / 24,
    hfirst, hsecond, ?_, hinj false, hinj true, hopen false, hopen true, ?_, ?_⟩
  · ext z
    rw [mem_image_trap hc hp]
    constructor
    · rintro ⟨i, δ, hδ, rfl⟩
      obtain ⟨hδ₁, hδ₂⟩ := abs_le.1 hδ
      have hmem : p + hOf i + δ ∈ Icc (p + hOf i + -1 / 24) (p + hOf i + 1 / 24) :=
        ⟨by linarith, by linarith⟩
      cases i
      · exact .inl ⟨_, hmem, rfl⟩
      · exact .inr ⟨_, hmem, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨false, _, hnear false s hs, by rw [hshift]⟩
      · exact ⟨true, _, hnear true s hs, by rw [hshift]⟩
  · ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, hmeet⟩
      have heq : (torFun c (p + hOf false + (s - p - hOf false))).1 =
          (torFun c (p + hOf true + (t - p - hOf true))).1 := by
        rw [hshift, hshift]
        exact hmeet.symm
      have hz := (leg_inj hp (hnear false s hs) (hnear true t ht) heq).2.resolve_left
        Bool.false_ne_true
      have hs₀ : (torFun c s).1 = (torFun c p).1 := by
        rw [← hshift false s, hz, add_zero, torFun_fst_hOf hp]
      exact mem_singleton_iff.2 hs₀
    · rintro rfl
      exact ⟨⟨_, hcentre false, torFun_fst_hOf hp false⟩,
        ⟨_, hcentre true, torFun_fst_hOf hp true⟩⟩
  · rw [rim_eq hc hp]
    ext z
    simp only [rimPt, sgn, mem_range, mem_insert_iff, mem_singleton_iff, Prod.exists,
      Bool.exists_bool, Bool.false_eq_true, if_false, if_true, or_assoc, eq_comm (a := z)]

/-- Any set whose part in the trapezoid consists of the two arcs is the smoothing there. -/
theorem torus_isSmoothingAt {p : ℝ} (hp : cos (6 * π * p) = 0)
    (hover : 0 < c * sin (6 * π * p)) (i : Bool) {C : Set (ℝ × ℝ)}
    (hC : C ∩ trap (torFun c p).1 =
      range (arcPath c p (sameOf c i) true) ∪
        range (arcPath c p (sameOf c i) false)) :
    (torus c hc).IsSmoothingAt (torFun c p).1 i
      (trap (torFun c p).1) C := by
  have hcross := torus_isCrossing hc hp hover
  have hself := dot_self_torFun (c := c) hp
  refine ⟨isClosedDisc_trap hself, self_mem_interior_trap hself, crossings_inter_trap hc hp,
    rim_ncard hc hp, ncomp_legs hc hp,
    (0 : Fin 1), p, (0 : Fin 1), p + 1 / 2, hcross,
    fun d => rimPt c p (false, decide (d = 1)),
    fun d => rimPt c p (true, partner (sameOf c i) (decide (d = 1))),
    fun d => arcPath c p (sameOf c i) (decide (d = 1)),
    fun d hd => ?_, arc_disjoint hp _, hC, torus_arc_clauses hc hp⟩
  have hdir : d = 1 ∨ d = -1 := hd
  refine ⟨?_, ?_, arc_injective hp (sameOf c i) (decide (d = 1))⟩
  · have hexit := torus_legExit hc hp false (decide (d = 1))
    rw [show p + hOf false = p by simp [hOf]] at hexit
    convert hexit using 2
    rcases hdir with rfl | rfl <;> decide
  · rw [torus_crossingSign hc hcross, legDir_eq i hdir hc]
    exact torus_legExit hc hp true _

/-! ### Resolving a set of crossings -/

open Classical in
/-- A parameter at which the upper branch passes over the crossing `z`; it is `0` when there is
none. -/
def overP (a : ℝ) (z : ℝ × ℝ) :
    ℝ :=
  if hex : ∃ s, cos (6 * π * s) = 0 ∧ 0 < a * sin (6 * π * s) ∧ (torFun a s).1 = z then
    hex.choose
  else 0

/-- At a crossing `z` the parameter `overP c z` has the properties it was chosen for. -/
theorem overP_spec {z : ℝ × ℝ}
    (hz : z ∈ (torus c hc).crossings) :
    cos (6 * π * overP c z) = 0 ∧
      0 < c * sin (6 * π * overP c z) ∧
        (torFun c (overP c z)).1 = z := by
  have hex : ∃ s, cos (6 * π * s) = 0 ∧ 0 < c * sin (6 * π * s) ∧ (torFun c s).1 = z := by
    obtain ⟨t, ht, rfl⟩ := (mem_crossings_torus hc).1 hz
    rcases lt_or_gt_of_ne (mul_ne_zero hc (sin_ne_zero_of_cos_eq_zero ht)) with hneg | hpos
    · -- `t` is on the lower branch, so take the other parameter of the crossing
      have hcos := cos6_half t 0
      have hsin := sin6_half t 0
      rw [Int.cast_zero, add_zero] at hcos hsin
      refine ⟨t + 1 / 2, ?_, ?_, torFun_fst_half ht⟩
      · rw [hcos, ht, neg_zero]
      · rw [hsin]
        linarith
    · exact ⟨t, ht, hpos, rfl⟩
  rw [overP, dif_pos hex]
  exact hex.choose_spec

/-- The union of the two arcs that the smoothing `i` draws at the crossing `z`. -/
def arcs (a : ℝ) (z : ℝ × ℝ) (i : Bool) :
    Set (ℝ × ℝ) :=
  range (arcPath a (overP a z) (sameOf a i) true) ∪
    range (arcPath a (overP a z) (sameOf a i) false)

/-- The resolution along `L`: remove the interiors of the trapezoids from the picture and put in
the arcs, with smoothing `true` exactly at the crossings in `L`. -/
def resol (a : ℝ) (ha : a ≠ 0)
    (L : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ((torus a ha).image \ ⋃ z ∈ (torus a ha).crossings, interior (trap z)) ∪
    ⋃ z ∈ (torus a ha).crossings, arcs a z (decide (z ∈ L))

/-- Two different crossings have disjoint trapezoids. -/
theorem trap_disjoint {x y : ℝ × ℝ}
    (hx : x ∈ (torus c hc).crossings) (hy : y ∈ (torus c hc).crossings)
    (hxy : x ≠ y) :
    Disjoint (trap x) (trap y) := by
  have hsq : ∀ a : ℝ, √3 * (√3 * a) = 3 * a := fun a => by
    rw [← mul_assoc, mul_self_sqrt (by norm_num)]
  -- linear inequalities that hold on each of the three trapezoids
  have hupper : ∀ w ∈ trap ((1 : ℝ), √3),
      0 ≤ w.1 ∧ w.1 ≤ √3 * w.2 ∧ 1 ≤ w.1 + √3 * w.2 := by
    intro w hw
    obtain ⟨⟨hone, -⟩, hsector⟩ := mem_trap.1 hw
    obtain ⟨hl, hu⟩ := abs_le.1 hsector
    simp only [dot_apply, crs_apply, one_mul, mul_sub] at hone hl hu
    have hw₁ := hsq w.1
    exact ⟨by linarith, by linarith, hone⟩
  have hleft : ∀ w ∈ trap ((-2 : ℝ), (0 : ℝ)), w.1 < 0 := by
    intro w hw
    have hone := (mem_trap.1 hw).1.1
    simp only [dot_apply] at hone
    linarith
  have hlower : ∀ w ∈ trap ((1 : ℝ), -√3),
      0 ≤ w.1 ∧ w.1 ≤ -(√3 * w.2) := by
    intro w hw
    obtain ⟨hl, hu⟩ := abs_le.1 (mem_trap.1 hw).2
    simp only [dot_apply, crs_apply, one_mul, mul_sub, neg_mul, mul_neg] at hl hu
    have hw₁ := hsq w.1
    exact ⟨by linarith, by linarith⟩
  rw [torus_crossings] at hx hy
  refine disjoint_left.2 fun w hw hw' => ?_
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
      | exact hxy rfl
      | linarith [hupper w hw, hleft w hw']
      | linarith [hupper w hw', hleft w hw]
      | linarith [hlower w hw, hleft w hw']
      | linarith [hlower w hw', hleft w hw]
      | linarith [hupper w hw, hlower w hw']
      | linarith [hupper w hw', hlower w hw]

/-- The trapezoid of a crossing contains the arcs drawn there. -/
theorem arcs_subset_trap {z : ℝ × ℝ}
    (hz : z ∈ (torus c hc).crossings) (i : Bool) :
    arcs c z i ⊆ trap z := by
  obtain ⟨hp, -, hpt⟩ := overP_spec hc hz
  have hmem (a : Bool) (t : unitInterval) :
      arcPath c (overP c z) (sameOf c i) a t ∈ trap z := by
    have harc := (arc_mem (c := c) hp (sameOf c i) a t).1
    rwa [hpt] at harc
  rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · exact hmem _ t
  · exact hmem _ t

/-- The part of the resolution in the trapezoid of a crossing is the pair of arcs drawn there. -/
theorem resol_inter_trap (L : Finset (ℝ × ℝ)) {x : ℝ × ℝ}
    (hx : x ∈ (torus c hc).crossings) :
    resol c hc L ∩ trap x =
      arcs c x (decide (x ∈ L)) := by
  have hback : arcs c x (decide (x ∈ L)) ⊆ resol c hc L ∩ trap x := by
    intro w hw
    exact ⟨.inr (mem_biUnion hx hw), arcs_subset_trap hc hx _ hw⟩
  refine Subset.antisymm ?_ hback
  rintro w ⟨⟨himg, hout⟩ | harc, htrap⟩
  · -- a remaining point of the picture is a rim point, hence an end of an arc
    obtain ⟨hp, -, hpt⟩ := overP_spec hc hx
    have hrim : w ∈ range (rimPt c (overP c x)) := by
      rw [← rim_eq hc hp, hpt, (isClosed_trap x).frontier_eq]
      exact ⟨himg, htrap, fun hin => hout (mem_biUnion hx hin)⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := hrim
    rw [arcs]
    generalize sameOf c (decide (x ∈ L)) = u
    cases i
    · cases a
      · exact .inr ⟨0, Path.source _⟩
      · exact .inl ⟨0, Path.source _⟩
    · obtain ⟨d, rfl⟩ : ∃ d, a = partner u d :=
        ⟨partner u a, by cases u <;> cases a <;> rfl⟩
      cases d
      · exact .inr ⟨1, Path.target _⟩
      · exact .inl ⟨1, Path.target _⟩
  · -- arcs at other crossings stay in other trapezoids
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 harc
    by_cases hyx : y = x
    · exact hyx ▸ hwy
    · exact (disjoint_left.1 (trap_disjoint hc hy hx hyx)
        (arcs_subset_trap hc hy _ hwy) htrap).elim

/-- The set `resol c hc S` resolves the torus diagram along `S`. -/
theorem torus_isResolution
    (S : Finset (ℝ × ℝ))
    (hS : ↑S ⊆ (torus c hc).crossings) :
    (torus c hc).IsResolution S
      (resol c hc S) := by
  -- outside the interior of its trapezoid, an arc only has points of the picture
  have hpict : ∀ z ∈ (torus c hc).crossings, ∀ i, ∀ w ∈ arcs c z i,
      w ∉ interior (trap z) → w ∈ (torus c hc).image := by
    intro z hz i w hw hout
    obtain ⟨hcos, -, hval⟩ := overP_spec hc hz
    rw [← hval] at hout
    rcases hw with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      rcases arc_endpoint hcos _ _ t hout with hend | hend <;>
      exact (mem_image_torus hc).2 ⟨_, hend.symm⟩
  refine ⟨hS, trap, fun x hx z hz hxz => trap_disjoint hc hx hz hxz, ?_, ?_⟩
  · ext w
    refine ⟨?_, fun hw => ⟨.inl hw, hw.2⟩⟩
    rintro ⟨hold | harc, hout⟩
    · exact hold
    · obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 harc
      exact ⟨hpict z hz _ w hwz fun hin => hout (mem_biUnion hz hin), hout⟩
  · intro z hz
    obtain ⟨hcos, hpos, hval⟩ := overP_spec hc hz
    have hsmooth := torus_isSmoothingAt hc hcos hpos (decide (z ∈ S)) (C := resol c hc S)
      (by
        rw [hval]
        exact resol_inter_trap hc S hz)
    rwa [hval] at hsmooth

/-- A torus diagram can be resolved along any set of its crossings. -/
theorem torus_exists_isResolution
    {S : Finset (ℝ × ℝ)} (hS : S ∈ (torus c hc).crossingFinset.powerset) :
    ∃ C, (torus c hc).IsResolution S C := by
  have hsub : ↑S ⊆ (torus c hc).crossings := by
    intro z hz
    have hmem := Finset.mem_powerset.1 hS (Finset.mem_coe.1 hz)
    exact (mem_crossingFinset' _).1 hmem
  exact ⟨_, torus_isResolution hc S hsub⟩

/-- The negative trefoil diagram can be resolved along any set of its crossings. -/
theorem negTrefoil_exists_isResolution
    {S : Finset (ℝ × ℝ)} (hS : S ∈ negTrefoil.crossingFinset.powerset) :
    ∃ C, negTrefoil.IsResolution S C :=
  torus_exists_isResolution _ hS

/-- The positive trefoil diagram can be resolved along any set of its crossings. -/
theorem posTrefoil_exists_isResolution
    {S : Finset (ℝ × ℝ)} (hS : S ∈ posTrefoil.crossingFinset.powerset) :
    ∃ C, posTrefoil.IsResolution S C :=
  torus_exists_isResolution _ hS

end CableModelsLift

end Khovanov.PlaneDiagram

end
