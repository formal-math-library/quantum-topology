/-
A map of space that turns the legs of a coupon.
-/
import Canon.Lemmas.Links5.Proofs.CouponBall.Cone
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SlopePlace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A turn of the legs of a coupon

In cone coordinates the map `Links5.turn x m g` carries the great circle to itself by
`a ↦ slopePlace (x a)` and pushes the points away from the centre.  Near the unit sphere it turns
the vectors across the great circle, at the zeros of `g`, into vectors along it.

## Main definitions and results

* `Links5.turn x m g`
* `Links5.fderiv_turn`: its differential at the points of the plane of the great circle.
-/

open Canon.SpherePlane Function Set
open scoped ContDiff

noncomputable section

namespace Links5

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The share of the quarter turn at the distance with logarithm `h`. -/
def turnShare (h : ℝ) : ℝ := Real.smoothTransition (1 + 2 * h)

theorem contDiff_turnShare : ContDiff ℝ ∞ turnShare :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem turnShare_nonneg (h : ℝ) : 0 ≤ turnShare h := Real.smoothTransition.nonneg _

theorem turnShare_le_one (h : ℝ) : turnShare h ≤ 1 := Real.smoothTransition.le_one _

theorem turnShare_lt_one {h : ℝ} (hh : h < 0) : turnShare h < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem turnShare_zero : turnShare 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem turnShare_eq_zero {h : ℝ} (hh : h ≤ -(1 / 2)) : turnShare h = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_turnShare_eq_zero {h : ℝ} (hh : h ≤ -(1 / 2)) : deriv turnShare h = 0 :=
  IsLocalMin.deriv_eq_zero (.of_forall fun y => by
    rw [turnShare_eq_zero hh]
    exact turnShare_nonneg y)

/-- The inverse of the square of the height in the ball of the proofs at the distance with logarithm
`h`. -/
def depth (h : ℝ) : ℝ := 500 / 363 * (1 - Real.exp (4 * h))

theorem hasDerivAt_depth (h : ℝ) : HasDerivAt depth (-(2000 / 363 * Real.exp (4 * h))) h :=
  ((((Real.hasDerivAt_exp (4 * h)).comp h ((hasDerivAt_id' h).const_mul 4)).const_sub 1).const_mul
    (500 / 363)).congr_deriv (by ring)

theorem contDiff_depth : ContDiff ℝ ∞ depth :=
  contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

/-- The logarithms of the distances at which the map is considered. -/
def nearUnit : Set ℝ := {h | Real.exp (4 * h) < 9 / 8}

theorem mem_nearUnit {h : ℝ} (hh : h ≤ 0) : h ∈ nearUnit := by
  have := Real.exp_le_one_iff.2 (show 4 * h ≤ 0 by linarith)
  show Real.exp (4 * h) < 9 / 8
  linarith

theorem depth_denominator_pos {h : ℝ} (hh : h ∈ nearUnit) (q : ℝ) :
    0 < 1 + q ^ 2 + 4 * depth h := by
  have h1 : Real.exp (4 * h) < 9 / 8 := hh
  have : 0 ≤ q ^ 2 := sq_nonneg q
  rw [depth]
  linarith

variable (x m g : ℝ → ℝ)

/-- The turn: along the great circle the coordinate `a` becomes that of the direction with slope
`x a`, and near the unit sphere the vectors across the great circle are turned. -/
def turn (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (!₂[slopePlace (x (p.1 0)) + turnShare p.2 * m (p.1 0) * p.1 1,
      (1 - turnShare p.2) * p.1 1 - turnShare p.2 * g (p.1 0)],
    -depth p.2 / (1 + x (p.1 0) ^ 2 + 4 * depth p.2))

variable {x m g} (hx : ContDiff ℝ ∞ x) (hm : ContDiff ℝ ∞ m) (hg : ContDiff ℝ ∞ g)

theorem contDiff_slopePlace : ContDiff ℝ ∞ slopePlace :=
  contDiff_id.div (contDiff_const.add ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun q =>
    (by positivity : (0 : ℝ) < 1 + q ^ 2).ne')) fun q => by positivity

include hx hm hg

theorem contDiffOn_turn : ContDiffOn ℝ ∞ (turn x m g) {p | p.2 ∈ nearUnit} := by
  have h0 : ContDiff ℝ ∞ fun p : E2 × ℝ => p.1 0 :=
    (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : E2 × ℝ => p.1 1 :=
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : E2 × ℝ => turnShare p.2 := contDiff_turnShare.comp contDiff_snd
  have hd : ContDiff ℝ ∞ fun p : E2 × ℝ => depth p.2 := contDiff_depth.comp contDiff_snd
  refine ContDiffOn.prodMk (ContDiff.contDiffOn ?_) (hd.neg.contDiffOn.div
    ((contDiff_const.add ((hx.comp h0).pow 2)).add (contDiff_const.mul hd)).contDiffOn
      fun p hp => (depth_denominator_pos hp _).ne')
  refine contDiff_piLp 2 |>.2 fun i => ?_
  fin_cases i
  · exact (contDiff_slopePlace.comp (hx.comp h0)).add ((ht.mul (hm.comp h0)).mul h1)
  · exact ((contDiff_const.sub ht).mul h1).sub (ht.mul (hg.comp h0))

/-- **The differential of the turn** at a point of the plane of the great circle. -/
theorem fderiv_turn (a : ℝ) {h : ℝ} (hh : h ∈ nearUnit) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    fderiv ℝ (turn x m g) (!₂[a, 0], h) (u, c) =
      (!₂[deriv (fun a => slopePlace (x a)) a * u 0 + turnShare h * m a * u 1,
          (1 - turnShare h) * u 1 - (turnShare h * deriv g a * u 0 + deriv turnShare h * g a * c)],
        depth h * (2 * x a * deriv x a) / (1 + x a ^ 2 + 4 * depth h) ^ 2 * u 0 +
          (1 + x a ^ 2) * (2000 / 363 * Real.exp (4 * h)) / (1 + x a ^ 2 + 4 * depth h) ^ 2 *
            c) := by
  have hnear : IsOpen nearUnit := isOpen_lt (by fun_prop) continuous_const
  have hd : DifferentiableAt ℝ (turn x m g) (!₂[a, 0], h) :=
    ((contDiffOn_turn hx hm hg).contDiffAt
      ((hnear.preimage continuous_snd).mem_nhds hh)).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => ((!₂[a, 0], h) : E2 × ℝ) + t • (u, c)) (u, c) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (u, c)).const_add ((!₂[a, 0], h) : E2 × ℝ)
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have ha : HasDerivAt (fun t : ℝ => a + t * u 0) (u 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (u 0)).const_add a
  have hb : HasDerivAt (fun t : ℝ => t * u 1) (u 1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u 1)
  have hc : HasDerivAt (fun t : ℝ => h + t * c) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add h
  have key : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f (a + t * u 0)) (deriv f a * u 0) 0 := fun {f} hf =>
    ((hf.differentiable (by simp) a).hasDerivAt.comp_of_eq (0 : ℝ) ha (by simp) :)
  have ht : HasDerivAt (fun t : ℝ => turnShare (h + t * c)) (deriv turnShare h * c) 0 :=
    ((contDiff_turnShare.differentiable (by simp) h).hasDerivAt.comp_of_eq (0 : ℝ) hc (by simp) :)
  have hdep : HasDerivAt (fun t : ℝ => depth (h + t * c)) (-(2000 / 363 * Real.exp (4 * h)) * c)
      0 :=
    ((hasDerivAt_depth h).comp_of_eq (0 : ℝ) hc (by simp) :)
  have h0 := (key (contDiff_slopePlace.comp hx)).fun_add ((ht.fun_mul (key hm)).fun_mul hb)
  have h1 := ((ht.const_sub 1).fun_mul hb).fun_sub (ht.fun_mul (key hg))
  have hpos := depth_denominator_pos hh (x a)
  have h2 := hdep.fun_neg.fun_div ((((key hx).fun_pow 2).const_add 1).fun_add (hdep.const_mul 4))
    (by simpa using hpos.ne')
  have h01 := (h0.smul_const (EuclideanSpace.single 0 1 : E2)).fun_add
    (h1.smul_const (EuclideanSpace.single 1 1 : E2))
  refine ((h01.prodMk h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [comp_def]
      ring
    · simp
      field_simp
      ring
  · refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [turn]
    · simp [turn]

end Links5

end
