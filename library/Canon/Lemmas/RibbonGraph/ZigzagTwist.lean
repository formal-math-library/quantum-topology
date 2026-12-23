/-
The zigzag of a cap and a cup with a full turn on its middle ribbon and the opposite full turn
on its last ribbon is isotopic to a straight slide: the geometric half of the law that the
twist of a dual object is the dual of the twist (Cooke, Excision of skein categories and
factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.RibbonGraph.ZigzagIsotopy
import Canon.Lemmas.RibbonGraph.ZigzagTwistFigure
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The twisted zigzag

In standard position the square is cut into three strips in the second coordinate. The twisted
zigzag over the object `P` with the single point at the centre of the square is the reflected
zigzag of a cap and a cup over `P` with a third layer between its two layers: the ribbon over
`P` with a full turn on the middle strand of the zigzag and the ribbon over the dual of `P`
with the reversed full turn on its last strand. This file proves that the morphism of this
stack of three diagrams is the morphism of the vertical ribbon over the dual of `P` that slides
straight from the first strip to the third. In the category of ribbon diagrams this says that
the twist of the dual of `P` is the dual of the twist of `P`, up to the slides that move the
strips into place.

The proof applies the isotopy along a family of framed curves
(`RibbonGraphB.Diagram.exists_isotopic_of_curves`) to the curves `RibbonGraphB.zigCurve` that
straighten the zigzag, with a framing that turns about the curve by an angle that grows with
the time of the isotopy: the two opposite full turns of the framing are made while the zigzag
is folded. A change of heights then moves the two layers of the zigzag to the three layers of
the stack.

## Main results

* `RibbonGraphB.turnFraming`: a framing vector that turns about a curve with a given velocity.
* `RibbonGraphB.Diagram.exists_isotopic_zigStrand_turn`: a diagram of the straight slide is
  isotopic to a diagram of the zigzag with a framing that turns about the curve.
* `RibbonGraphB.stackHom_toHom_zigzag_twist`: the twisted zigzag in standard position, as an
  equality of morphisms.
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

/-! ### A framing that turns about a curve -/

/-- The vector `cos θ • (1, 0, 0) + (sin θ / 3) • E`, where `E` is the unit vector of the plane
of the last two coordinates that is the projection of `T` to this plane, normalised and turned
by a quarter turn. It is used as a framing vector of a curve with velocity `T` whose projection
to this plane does not vanish: the framing turns about the curve as `θ` grows. -/
def turnFraming (T : ℝ × ℝ × ℝ) (θ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos θ, Real.sin θ / 3 * (T.2.2 / Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2)),
    -(Real.sin θ / 3 * (T.2.1 / Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2))))

/-- At an angle with cosine `1` the turning framing is the first coordinate direction. -/
theorem turnFraming_of_cos_eq_one (T : ℝ × ℝ × ℝ) {θ : ℝ} (h : Real.cos θ = 1) :
    turnFraming T θ = (1, 0, 0) := by
  have hs : Real.sin θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    nlinarith
  simp [turnFraming, h, hs]

/-- At the angle `0` the turning framing is the first coordinate direction. -/
theorem turnFraming_zero (T : ℝ × ℝ × ℝ) : turnFraming T 0 = (1, 0, 0) :=
  turnFraming_of_cos_eq_one T Real.cos_zero

/-- The turning framing does not change when the velocity is multiplied by a positive
number. -/
theorem turnFraming_smul {a : ℝ} (ha : 0 < a) (T : ℝ × ℝ × ℝ) (θ : ℝ) :
    turnFraming (a • T) θ = turnFraming T θ := by
  have e : Real.sqrt ((a * T.2.1) ^ 2 + (a * T.2.2) ^ 2) =
      a * Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2) := by
    have : (a * T.2.1) ^ 2 + (a * T.2.2) ^ 2 = a ^ 2 * (T.2.1 ^ 2 + T.2.2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  simp only [turnFraming, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e,
    mul_div_mul_left _ _ ha.ne']

/-- On a vertical curve that runs upwards the turning framing turns in the horizontal plane,
from the first coordinate direction towards the second. -/
theorem turnFraming_up (x : ℝ) {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    turnFraming (x, 0, z) θ = (Real.cos θ, Real.sin θ / 3, 0) := by
  have e : Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2) = z := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hz.le]
  show (Real.cos θ, Real.sin θ / 3 * (z / Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2)),
    -(Real.sin θ / 3 * (0 / Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2)))) = _
  rw [e, div_self hz.ne', mul_one, zero_div, mul_zero, neg_zero]

/-- On a vertical curve that runs downwards the turning framing turns in the horizontal plane,
from the first coordinate direction towards the opposite of the second. -/
theorem turnFraming_down (x : ℝ) {z : ℝ} (hz : z < 0) (θ : ℝ) :
    turnFraming (x, 0, z) θ = (Real.cos θ, -(Real.sin θ / 3), 0) := by
  have e : Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2) = -z := by
    rw [zero_pow two_ne_zero, zero_add, ← neg_sq, Real.sqrt_sq (neg_nonneg.2 hz.le)]
  have e' : z / -z = -1 := by
    rw [div_neg, div_self hz.ne]
  show (Real.cos θ, Real.sin θ / 3 * (z / Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2)),
    -(Real.sin θ / 3 * (0 / Real.sqrt ((0 : ℝ) ^ 2 + z ^ 2)))) = _
  rw [e, e', mul_neg_one, zero_div, mul_zero, neg_zero]

/-- The turning framing is independent of the velocity, if the projection of the velocity to
the plane of the last two coordinates does not vanish. -/
theorem linearIndependent_turnFraming {T : ℝ × ℝ × ℝ} (hT : T.2.1 ≠ 0 ∨ T.2.2 ≠ 0) (θ : ℝ) :
    LinearIndependent ℝ ![T, turnFraming T θ] := by
  have hg : 0 < T.2.1 ^ 2 + T.2.2 ^ 2 := by
    rcases hT with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg T.2.2]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg T.2.1]
  have hρ : 0 < Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2) := Real.sqrt_pos.2 hg
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : s * T.1 + t * Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : s * T.2.1 +
      t * (Real.sin θ / 3 * (T.2.2 / Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2))) = 0 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  have h3 : s * T.2.2 +
      t * -(Real.sin θ / 3 * (T.2.1 / Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2))) = 0 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  generalize Real.sqrt (T.2.1 ^ 2 + T.2.2 ^ 2) = ρ at hρ h2 h3
  have hs : s = 0 := by
    have e : s * (T.2.1 ^ 2 + T.2.2 ^ 2) = 0 := by
      have e2 := congrArg (fun x => x * T.2.1) h2
      have e3 := congrArg (fun x => x * T.2.2) h3
      simp only [zero_mul] at e2 e3
      have : (s * T.2.1 + t * (Real.sin θ / 3 * (T.2.2 / ρ))) * T.2.1 +
          (s * T.2.2 + t * -(Real.sin θ / 3 * (T.2.1 / ρ))) * T.2.2 =
          s * (T.2.1 ^ 2 + T.2.2 ^ 2) := by ring
      rw [← this, e2, e3, add_zero]
    exact (mul_eq_zero.1 e).resolve_right hg.ne'
  refine ⟨hs, ?_⟩
  rw [hs, zero_mul, zero_add] at h1 h2 h3
  by_contra ht
  have hc : Real.cos θ = 0 := (mul_eq_zero.1 h1).resolve_left ht
  have hsin : Real.sin θ = 0 := by
    have e2 : Real.sin θ / 3 * (T.2.2 / ρ) = 0 := (mul_eq_zero.1 h2).resolve_left ht
    have e3 : Real.sin θ / 3 * (T.2.1 / ρ) = 0 := by
      have := (mul_eq_zero.1 h3).resolve_left ht
      linarith
    rcases hT with h | h
    · rcases mul_eq_zero.1 e3 with e | e
      · linarith
      · exact absurd e (div_ne_zero h hρ.ne')
    · rcases mul_eq_zero.1 e2 with e | e
      · linarith
      · exact absurd e (div_ne_zero h hρ.ne')
  have := Real.sin_sq_add_cos_sq θ
  rw [hc, hsin] at this
  norm_num at this

/-- The turning framing of a smooth family of velocities and angles is smooth, if the
projections of the velocities to the plane of the last two coordinates do not vanish. -/
theorem contDiff_turnFraming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → ℝ × ℝ × ℝ} {θ : E → ℝ} (hT : ContDiff ℝ ∞ T) (hθ : ContDiff ℝ ∞ θ)
    (hne : ∀ x, (T x).2.1 ≠ 0 ∨ (T x).2.2 ≠ 0) :
    ContDiff ℝ ∞ fun x => turnFraming (T x) (θ x) := by
  have h1 : ContDiff ℝ ∞ fun x => (T x).2.1 := hT.snd.fst
  have h2 : ContDiff ℝ ∞ fun x => (T x).2.2 := hT.snd.snd
  have hg : ContDiff ℝ ∞ fun x => Real.sqrt ((T x).2.1 ^ 2 + (T x).2.2 ^ 2) := by
    refine ((h1.pow 2).add (h2.pow 2)).sqrt fun x => ?_
    rcases hne x with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (T x).2.2]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (T x).2.1]
  have hg0 : ∀ x, Real.sqrt ((T x).2.1 ^ 2 + (T x).2.2 ^ 2) ≠ 0 := by
    intro x
    refine (Real.sqrt_pos.2 ?_).ne'
    rcases hne x with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (T x).2.2]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (T x).2.1]
  have hs : ContDiff ℝ ∞ fun x => Real.sin (θ x) / 3 := (Real.contDiff_sin.comp hθ).div_const 3
  exact (Real.contDiff_cos.comp hθ).prodMk ((hs.mul (h2.div hg hg0)).prodMk
    (hs.mul (h1.div hg hg0)).neg)

/-! ### The velocities of the family that straightens the zigzag -/

/-- The derivative in the second variable of a smooth function of two real variables is
smooth. -/
theorem contDiff_deriv_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => F z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (F z.1) z.2 := by
  have key : ∀ z : ℝ × ℝ, deriv (F z.1) z.2 =
      fderiv ℝ (fun w : ℝ × ℝ => F w.1 w.2) z ((0 : ℝ), (1 : ℝ)) := by
    intro z
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => F w.1 w.2)
        (fderiv ℝ (fun w : ℝ × ℝ => F w.1 w.2) z) (z.1, z.2) :=
      (hF.differentiable (by simp) z).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => ((z.1, τ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (h1.comp_hasDerivAt z.2 h2).deriv
  have h := (hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ)))
  exact (funext key) ▸ h

/-- The velocities of the curves of the family that straightens the zigzag form a smooth
family. -/
theorem contDiff_deriv_zigCurve (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (zigCurve mir c c' p z.1) z.2 :=
  contDiff_deriv_right (contDiff_zigCurve mir c c' p)

/-- The projection of the velocity of a curve of the family that straightens the zigzag to the
plane of the last two coordinates does not vanish. -/
theorem deriv_zigCurve_snd_ne (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) (u τ : ℝ) :
    (deriv (zigCurve mir c c' p u) τ).2.1 ≠ 0 ∨ (deriv (zigCurve mir c c' p u) τ).2.2 ≠ 0 := by
  rw [(hasDerivAt_zigCurve mir c c' p u τ).deriv]
  by_cases h : deriv (zigLift u) τ = 0
  · left
    have hS := (zigTurn_eq_one_of_deriv_zigLift_eq_zero h).2
    cases mir
    · simpa using hS.ne
    · simpa using hS.ne
  · exact Or.inr h

/-! ### The angle of the framing of the twisted zigzag -/

/-- The angle by which the framing of the twisted zigzag is turned about its curve, at the
parameter `r` of the zigzag, for the change of heights `h` that moves the zigzag to the three
layers of the stack: on the descending middle part of the curve the angle is `2 * π` minus the
angle of the full turn of the middle layer at the height of the point, on the last ascending
part it is the angle of the reversed full turn, and in between it is constant. -/
def zigAngle (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (smoothStep (1 / 3) (5 / 12) r - smoothStep (7 / 12) (2 / 3) r) *
      (2 * Real.pi - Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1)) +
    smoothStep (7 / 12) (2 / 3) r * Block.turnAngle (2 - 4 * h (2 * r - 1))

/-- The angle of the framing of the twisted zigzag is smooth. -/
theorem contDiff_zigAngle {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (zigAngle h) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1) :=
    Block.contDiff_turnAngle.comp ((contDiff_const.mul
      (hh.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun r : ℝ => Block.turnAngle (2 - 4 * h (2 * r - 1)) :=
    Block.contDiff_turnAngle.comp (contDiff_const.sub (contDiff_const.mul
      (hh.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))
  exact (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).mul
    (contDiff_const.sub h1)).add ((contDiff_smoothStep _ _).mul h2)

/-- Up to the parameter `11 / 24`, before the descending part of the zigzag, the angle of the
framing is `0`. -/
theorem zigAngle_of_le {h : ℝ → ℝ} (hm : Monotone h) (h7 : h (7 / 12) = 7 / 12) {r : ℝ}
    (hr : r ≤ 11 / 24) : zigAngle h r = 0 := by
  have e1 : smoothStep (7 / 12) (2 / 3) r = 0 := smoothStep_of_le (by norm_num) (by linarith)
  have e2 : Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1) = 2 * Real.pi := by
    have : h (7 / 12) ≤ h (3 / 2 - 2 * r) := hm (by linarith)
    exact Block.turnAngle_of_ge (by linarith)
  rw [zigAngle, e1, e2, sub_self, mul_zero, zero_mul, add_zero]

/-- On the descending part of the zigzag the angle of the framing is `2 * π` minus the angle of
the full turn of the middle layer. -/
theorem zigAngle_of_mem {h : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc (5 / 12 : ℝ) (7 / 12)) :
    zigAngle h r = 2 * Real.pi - Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1) := by
  have e1 : smoothStep (7 / 12) (2 / 3) r = 0 := smoothStep_of_le (by norm_num) hr.2
  have e2 : smoothStep (1 / 3) (5 / 12) r = 1 := smoothStep_of_ge (by norm_num) hr.1
  rw [zigAngle, e1, e2, sub_zero, one_mul, zero_mul, add_zero]

/-- Between the parameters `13 / 24` and `17 / 24`, after the descending part of the zigzag and
before its last ascending part, the angle of the framing is `2 * π`. -/
theorem zigAngle_of_mem_cap {h : ℝ → ℝ} (hm : Monotone h) (h5 : h (5 / 12) = 5 / 24) {r : ℝ}
    (hr : r ∈ Icc (13 / 24 : ℝ) (17 / 24)) : zigAngle h r = 2 * Real.pi := by
  have e2 : smoothStep (1 / 3) (5 / 12) r = 1 :=
    smoothStep_of_ge (by norm_num) (by linarith [hr.1])
  have e3 : Block.turnAngle (4 * h (3 / 2 - 2 * r) - 1) = 0 := by
    have : h (3 / 2 - 2 * r) ≤ h (5 / 12) := hm (by linarith [hr.1])
    exact Block.turnAngle_of_le (by linarith)
  have e4 : Block.turnAngle (2 - 4 * h (2 * r - 1)) = 2 * Real.pi := by
    have : h (2 * r - 1) ≤ h (5 / 12) := hm (by linarith [hr.2])
    exact Block.turnAngle_of_ge (by linarith)
  rw [zigAngle, e2, e3, e4]
  ring

/-- From the parameter `2 / 3` on, on the last ascending part of the zigzag, the angle of the
framing is the angle of the reversed full turn. -/
theorem zigAngle_of_ge {h : ℝ → ℝ} {r : ℝ} (hr : 2 / 3 ≤ r) :
    zigAngle h r = Block.turnAngle (2 - 4 * h (2 * r - 1)) := by
  have e1 : smoothStep (7 / 12) (2 / 3) r = 1 := smoothStep_of_ge (by norm_num) hr
  have e2 : smoothStep (1 / 3) (5 / 12) r = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  rw [zigAngle, e1, e2, sub_self, zero_mul, zero_add, one_mul]

/-- From the parameter `23 / 24` on, near the upper end of the zigzag, the angle of the framing
is `0`. -/
theorem zigAngle_of_ge' {h : ℝ → ℝ} (hm : Monotone h) (h3 : h (3 / 4) = 3 / 4) {r : ℝ}
    (hr : 23 / 24 ≤ r) : zigAngle h r = 0 := by
  rw [zigAngle_of_ge (by linarith)]
  have : h (3 / 4) ≤ h (2 * r - 1) := hm (by linarith)
  exact Block.turnAngle_of_le (by linarith)

/-! ### The velocity of the zigzag over the centre of the square -/

/-- The velocity of the reflected zigzag over the centre of the square on its descending
part. -/
theorem deriv_zigStrand_centre_of_mem (c c' : ℝ) {r : ℝ}
    (hr : r ∈ Icc (11 / 24 : ℝ) (13 / 24)) :
    deriv (zigStrand true c c' (1 / 2, 1 / 2)) r = (0, 0, -2) := by
  have hl : HasDerivAt (fun r : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), -2 * r + 3 / 2))
      ((0 : ℝ), (0 : ℝ), (-2 : ℝ)) r :=
    (hasDerivAt_const r _).prodMk ((hasDerivAt_const r _).prodMk (hasDerivAt_affine _ _ r))
  rw [deriv_eq_of_eqOn_Icc (by norm_num : (11 / 24 : ℝ) < 13 / 24)
    (((contDiff_zigStrand true c c' _).differentiable (by simp)).differentiableAt)
    hl.differentiableAt (fun s hs => zigStrand_centre_of_mem c c' hs) hr, hl.deriv]

/-- The velocity of the reflected zigzag over the centre of the square on its last ascending
part. -/
theorem deriv_zigStrand_centre_of_ge (c c' : ℝ) {r : ℝ} (hr : 17 / 24 ≤ r) :
    deriv (zigStrand true c c' (1 / 2, 1 / 2)) r = (0, 0, 2) := by
  have hl : HasDerivAt (fun r : ℝ => ((1 / 2 : ℝ), (5 / 6 : ℝ), 2 * r + -1))
      ((0 : ℝ), (0 : ℝ), (2 : ℝ)) r :=
    (hasDerivAt_const r _).prodMk ((hasDerivAt_const r _).prodMk (hasDerivAt_affine _ _ r))
  rw [deriv_eq_of_eqOn_Icc (by linarith : (17 / 24 : ℝ) < r + 1)
    (((contDiff_zigStrand true c c' _).differentiable (by simp)).differentiableAt)
    hl.differentiableAt (fun s hs => zigStrand_centre_of_ge c c' hs.1) ⟨hr, by linarith⟩,
    hl.deriv]

/-! ### The isotopy -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The straightening of the zigzag with a framing that turns about the curve. Let the object
`P` have the single point at the centre of the square, framed by the first coordinate
direction, let `c` and `c'` be admissible pushes for `P`, and let `ϑ` be a smooth function that
vanishes near `0` and near `1`. A diagram of the vertical ribbon over the dual of `P` that
slides straight from the first strip to the third is isotopic to a diagram whose ribbon runs
along the reflected zigzag, with the framing turned about the curve by the angle `ϑ`. -/
theorem Diagram.exists_isotopic_zigStrand_turn {P : Boundary C} {X : C} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {X₁ X₃ : Boundary C} (S : Diagram X₁ X₃)
    (hS : S.figure = P.dual.tubeFigure (Block.slide Block.lThird Block.rThird)) {ϑ : ℝ → ℝ}
    (hϑ : ContDiff ℝ ∞ ϑ) (hϑ0 : ∀ r, r ≤ 1 / 24 → ϑ r = 0)
    (hϑ1 : ∀ r, 23 / 24 ≤ r → ϑ r = 0) :
    ∃ D' : Diagram X₁ X₃,
      D'.figure = curveFigure (zigStrand true c c' (1 / 2, 1 / 2))
        (fun r => turnFraming (deriv (zigStrand true c c' (1 / 2, 1 / 2)) r) (ϑ r))
        (-outward d) X ∧ S.IsotopicB D' := by
  have hmem : (((1 / 2, 1 / 2), (1, 0), X, d) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) ∈ P.pts := by
    rw [hP]
    exact mem_singleton _
  have hp := P.mem_openSquare _ hmem
  obtain ⟨D', hD', hiso⟩ := Diagram.exists_isotopic_of_curves (ι := Unit) S
    (fun _ => -outward d) (fun _ => neg_ne_zero.2 (outward_ne_zero _)) (fun _ => X)
    (fun _ => zigCurve true c c' (1 / 2, 1 / 2))
    (fun _ u τ => turnFraming (deriv (zigCurve true c c' (1 / 2, 1 / 2) u) τ)
      (u * ϑ (zigParam τ)))
    (fun _ => contDiff_zigCurve true c c' _)
    (fun _ => contDiff_turnFraming (contDiff_deriv_zigCurve true c c' _)
      (contDiff_fst.mul (hϑ.comp (contDiff_zigParam.comp contDiff_snd)))
      (fun z => deriv_zigCurve_snd_ne true c c' _ z.1 z.2))
    (by
      rw [hS, Boundary.dual_tubeFigure_slide_lThird_rThird P c c', hP, iSup_singleton,
        iSup_unique]
      congr 1
      funext τ
      rw [zigFraming_zero, zero_mul, turnFraming_zero]
      simp)
    (fun i τ => by rw [zigCurve_zero])
    (fun _ => (1, 0, 0)) (fun _ => rfl)
    (fun i τ => by rw [zero_mul, turnFraming_zero])
    ⟨1 / 12, by norm_num, fun i u τ h => by
      have h' : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ := h.imp_right fun h => by linarith
      refine ⟨zigCurve_of_le_or_ge true c c' _ u h', ?_⟩
      have e : ϑ (zigParam τ) = 0 := by
        rcases h' with h' | h'
        · refine hϑ0 _ ?_
          rw [zigParam_of_le (by linarith)]
          linarith
        · refine hϑ1 _ ?_
          rw [zigParam_of_ge (by linarith)]
          linarith
      show turnFraming _ _ = turnFraming _ _
      rw [e, mul_zero, zero_mul, turnFraming_zero, turnFraming_zero]⟩
    (fun u _ i j τ _ τ' _ h => ⟨rfl, (zigCurve_injective true hp.2 hp.2 (fun _ _ _ => rfl) h).2⟩)
    (fun u _ i τ _ => linearIndependent_turnFraming (deriv_zigCurve_snd_ne true c c' _ u τ) _)
    (fun u _ i τ hτ => zigCurve_mem_openCube true hp hc.1 hc'.1 (hc.2.1 _ hmem)
      (hc'.2.1 _ hmem) u hτ)
  refine ⟨D', ?_, .inl hiso⟩
  rw [hD', iSup_unique]
  have hZ : Differentiable ℝ (zigStrand true c c' (1 / 2, 1 / 2)) :=
    (contDiff_zigStrand true c c' _).differentiable (by simp)
  have hρ : Differentiable ℝ zigParam := contDiff_zigParam.differentiable (by simp)
  have e : (fun τ => turnFraming (deriv (zigCurve true c c' (1 / 2, 1 / 2) 1) τ)
        (1 * ϑ (zigParam τ))) =
      (fun r => turnFraming (deriv (zigStrand true c c' (1 / 2, 1 / 2)) r) (ϑ r)) ∘
        zigParam := by
    funext τ
    rw [zigCurve_one, Function.comp_apply, one_mul,
      deriv.scomp τ (hZ (zigParam τ)) (hρ τ), turnFraming_smul (deriv_zigParam_pos τ)]
  rw [e, zigCurve_one]
  exact curveFigure_comp_of_deriv_pos hρ
    (by rw [zigParam_of_le (by norm_num), zero_div])
    (by rw [zigParam_of_ge (by norm_num)]; norm_num)
    (fun s _ => deriv_zigParam_pos s) hZ _ _ X

variable (k : Type w) [CommRing k]

/-- **The twisted zigzag in standard position.** Let the object `P` have the single point at
the centre of the square, framed by the first coordinate direction, and let `c` and `c'` be
admissible pushes for `P`. Stack three diagrams: below, the vertical ribbon over the dual of
`P` in the strip `y < 1 / 3` beside the arc over `P` with its ends on the top, pushed by `c`,
in the strip `1 / 3 < y`; in the middle, the vertical ribbon over the dual of `P` in the first
strip, the ribbon over `P` with a full turn in the second strip and the ribbon over the dual
of `P` with the reversed full turn in the third strip; above, the arc over `P` with its ends
on the bottom, pushed by `c'`, in the strip `y < 2 / 3`, beside the vertical ribbon over the
dual of `P` in the strip `2 / 3 < y`. The morphism of the stack is the morphism of the vertical
ribbon over the dual of `P` that slides straight from the strip `y < 1 / 3` to the strip
`2 / 3 < y`: the two full turns cancel along the zigzag. -/
theorem stackHom_toHom_zigzag_twist {P : Boundary C} {X : C} {d : Bool}
    (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {X₁ W X₃ : Boundary C} (T₁ : Diagram X₁ W) (M : Diagram W W)
    (T₂ : Diagram W X₃) (S : Diagram X₁ X₃)
    (h₁ : T₁.figure = P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
      (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds))
    (hM : M.figure = P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
        (P.tubeFigure Block.fullTurn).map (Block.tube fun _ => Block.mThird) ⊔
      (P.dual.tubeFigure fun t => Block.fullTurn (1 - t)).map
        (Block.tube fun _ => Block.rThird))
    (h₂ : T₂.figure = (P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
      P.dual.cylinder.map (Block.tube fun _ => Block.rThird))
    (hS : S.figure = P.dual.tubeFigure (Block.slide Block.lThird Block.rThird)) :
    RibbonCat.stackHom k (RibbonCat.stackHom k (T₁.toHom k) (M.toHom k)) (T₂.toHom k) =
      S.toHom k := by
  -- the change of heights that moves the two layers of the zigzag to the three layers
  obtain ⟨h, hh, hd, hn0, hn1, hlow, hhigh, -, hmono, -, h0, h1⟩ :=
    exists_height_profile₃ (a₁ := 1 / 2) (b₁ := 0) (p₁ := 1 / 4) (q₁ := 5 / 12) (a₂ := 1)
      (b₂ := 0) (p₂ := 7 / 12) (q₂ := 3 / 4) (a₃ := 1) (b₃ := 0) (p₃ := 5 / 6) (q₃ := 11 / 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hlow' : ∀ z ∈ Icc (1 / 4 : ℝ) (5 / 12), h z = z / 2 := fun z hz => by
    rw [(hlow z hz).1]
    ring
  have hhigh' : ∀ z ∈ Icc (7 / 12 : ℝ) (3 / 4), h z = z := fun z hz => by
    rw [(hhigh z hz).1]
    ring
  have h5 : h (5 / 12) = 5 / 24 := by
    rw [hlow' _ ⟨by norm_num, le_rfl⟩]
    norm_num
  have h7 : h (7 / 12) = 7 / 12 := hhigh' _ ⟨le_rfl, by norm_num⟩
  have h3 : h (3 / 4) = 3 / 4 := hhigh' _ ⟨by norm_num, le_rfl⟩
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  -- the isotopy from the slide to the zigzag with the turning framing
  obtain ⟨D', hD', hiso⟩ := Diagram.exists_isotopic_zigStrand_turn hP hc hc' S hS
    (contDiff_zigAngle hh) (fun r hr => zigAngle_of_le hmono.monotone h7 (by linarith))
    (fun r hr => zigAngle_of_ge' hmono.monotone h3 hr)
  -- the change of heights
  obtain ⟨D'', hD''⟩ := D'.exists_map_height hh hd h0 h1
  have hiso' : D'.IsotopicB D'' := Diagram.isotopic_of_map_height hh hd hn0 hn1 hD''
  -- the stack
  obtain ⟨H₁, hH₁⟩ := T₁.exists_isStack M
  obtain ⟨H, hH⟩ := H₁.exists_isStack T₂
  rw [RibbonCat.stackHom_toHom k hH₁, RibbonCat.stackHom_toHom k hH]
  have hfig : D''.figure = H.figure := by
    have e1 : H₁.figure = T₁.figure.map (squeeze false) ⊔ M.figure.map (squeeze true) :=
      Prod.ext hH₁.1 hH₁.2
    have e2 : H.figure = H₁.figure.map (squeeze false) ⊔ T₂.figure.map (squeeze true) :=
      Prod.ext hH.1 hH.2
    rw [e2, e1, h₁, hM, h₂, hD'', hD', curveFigure,
      curveFigureOn_map (contDiff_heightMap hh |>.differentiable (by simp))
        ((contDiff_zigStrand true c c' _).differentiable (by simp))]
    refine (Boundary.zigzagTwistFigure_eq hP c c' hdiff hd h0 h1 hlow' hhigh' ?_ ?_ ?_
      ?_).symm
    · intro r hr
      rw [zigAngle_of_le hmono.monotone h7 hr.2, turnFraming_zero,
        fderiv_heightMap (hdiff _), heightLin_apply]
      simp
    · intro r hr
      rw [zigAngle_of_mem ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        deriv_zigStrand_centre_of_mem c c' hr, turnFraming_down _ (by norm_num),
        fderiv_heightMap (hdiff _), heightLin_apply, Real.cos_two_pi_sub,
        Real.sin_two_pi_sub]
      simp [neg_div]
    · intro r hr
      rw [zigAngle_of_mem_cap hmono.monotone h5 hr,
        turnFraming_of_cos_eq_one _ Real.cos_two_pi, fderiv_heightMap (hdiff _),
        heightLin_apply]
      simp
    · intro r hr
      rw [zigAngle_of_ge (by linarith [hr.1]), deriv_zigStrand_centre_of_ge c c' hr.1,
        turnFraming_up _ (by norm_num), fderiv_heightMap (hdiff _), heightLin_apply]
      simp
  have hSD : S.Isomorphic D'' :=
    (Relation.EqvGen.rel _ _ hiso).trans _ _ _ (Relation.EqvGen.rel _ _ hiso')
  rw [Diagram.toHom_eq_of_figure_eq k hfig]
  exact (Diagram.toHom_eq_of_isomorphic k hSD).symm

end RibbonGraphB

end
