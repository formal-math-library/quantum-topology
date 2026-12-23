import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockPolygon
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Arcs

/-!
# Staples run backwards

A turn loses a quarter of a unit against a straight course, so a staple run backwards is again a
staple.

## Main definitions

* `Canon.CraneYetter.Staple.reverse`: the staple run backwards;
* `Canon.CraneYetter.courseFrom`: the staple of an arc seen from one of its ends.

## Main results

* `Canon.CraneYetter.turnLoss_eq`;
* `Canon.CraneYetter.Staple.point_reverse`.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The primitive of the step is a rounded corner. -/
theorem turnPrimitive_eq_cornerRamp (x : ℝ) : turnPrimitive x = cornerRamp (x - 1 / 4) := by
  have hd : ∀ t, HasDerivAt (fun t => turnPrimitive t - cornerRamp (t - 1 / 4)) 0 t := fun t => by
    have h := (hasDerivAt_turnPrimitive t).sub ((hasDerivAt_cornerRamp (t - 1 / 4)).comp t
      ((hasDerivAt_id t).sub_const (1 / 4)))
    refine h.congr_deriv ?_
    rw [cornerSlope, show 2 * (t - 1 / 4) + 1 / 2 = 2 * t by ring]
    simp
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
  simp only [turnPrimitive_of_nonpos le_rfl, cornerRamp_of_le (show (0 : ℝ) - 1 / 4 ≤ -1 / 4 by
    norm_num)] at h
  linarith

/-- A turn loses a quarter of a unit. -/
theorem turnLoss_eq : turnLoss = 1 / 4 := by
  rw [turnLoss, turnPrimitive_eq_cornerRamp, cornerRamp_of_ge (by norm_num)]
  norm_num

/-- The step is symmetric. -/
theorem turnPrimitive_sub (x : ℝ) : turnPrimitive (1 / 2 - x) = 1 / 4 - x + turnPrimitive x := by
  rw [turnPrimitive_eq_cornerRamp, turnPrimitive_eq_cornerRamp]
  have := cornerRamp_sub_neg (x - 1 / 4)
  rw [show 1 / 2 - x - 1 / 4 = -(x - 1 / 4) by ring]
  linarith

namespace Staple

variable (S : Staple)

/-- The staple run backwards. -/
def reverse : Staple where
  start := S.finish
  right := !S.right
  width := S.width
  depth := S.depth
  first := S.last
  last := S.first
  layer := S.layer
  two_le_width := S.two_le_width
  three_le_depth := S.three_le_depth

theorem finish_reverse : S.reverse.finish = S.start := by
  cases h : S.right <;> simp [reverse, finish, sideSign, h]

theorem length_eq : S.length = 2 * S.depth + S.width + 1 / 2 := by
  rw [length, turnLoss_eq]; ring

theorem point_reverse (t : ℝ) : S.reverse.point t = S.point (S.length - t) := by
  have hL := S.length_eq
  have hR : S.reverse.length = S.length := rfl
  have h1 : turnPrimitive (S.length - t - S.depth) =
      1 / 4 - (t - S.depth - S.width) + turnPrimitive (t - S.depth - S.width) := by
    rw [← turnPrimitive_sub]; congr 1; linarith
  have h2 : turnPrimitive (S.length - t - S.depth - S.width) =
      1 / 4 - (t - S.depth) + turnPrimitive (t - S.depth) := by
    rw [← turnPrimitive_sub]; congr 1; linarith
  ext i
  fin_cases i
  · cases h : S.right <;>
      simp [point, posX, reverse, finish, sideSign, h, h1, h2] <;> ring
  · simp [point, posY, reverse, h1, h2]
    linarith
  · simp only [point, posZ, hR, Fin.reduceFinMk, Matrix.cons_val]
    rw [show 2 * (S.length - t) = 1 - (2 * (t - S.length) + 1) by ring,
      show 2 * (S.length - t - S.length) + 1 = 1 - 2 * t by ring, smoothTransition_one_sub,
      smoothTransition_one_sub]
    simp [reverse]
    ring

end Staple

/-- The staple of an arc seen from one of its ends. -/
def courseFrom (j : Fin 10) (e : Bool) : Staple :=
  if e then (layoutStaple j).reverse else layoutStaple j

theorem courseFrom_start (j : Fin 10) (e : Bool) :
    (courseFrom j e).start = slotPlace (arcEnd true j e) := by
  cases e
  · rfl
  · exact layoutStaple_finish j

theorem courseFrom_finish (j : Fin 10) (e : Bool) :
    (courseFrom j e).finish = slotPlace (arcEnd true j (!e)) := by
  cases e
  · exact layoutStaple_finish j
  · exact (Staple.finish_reverse _).trans (layoutStaple_start j)

theorem courseFrom_first (j : Fin 10) (e : Bool) :
    (courseFrom j e).first = (strandPlace (arcEnd true j e).2).2 := by
  cases e <;> rfl

theorem courseFrom_depth (j : Fin 10) (e : Bool) :
    (courseFrom j e).depth = 3 + 3 * layoutRank j := by
  cases e <;> rfl

theorem courseFrom_layer (j : Fin 10) (e : Bool) : (courseFrom j e).layer = layoutLayer j := by
  cases e <;> rfl

theorem sideSign_courseFrom (j : Fin 10) (e : Bool) :
    sideSign (courseFrom j e).right = (if e then -1 else 1) * sideSign (layoutStaple j).right := by
  cases e <;> cases h : (layoutStaple j).right <;>
    simp [courseFrom, Staple.reverse, sideSign, h]

end Canon.CraneYetter

end
