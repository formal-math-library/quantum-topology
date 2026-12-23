import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.OuterMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistWords.Ring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The diagonal arc after a twist about the puncture

A twist about the puncture carries the diagonal from the corner of the square towards the puncture
to an arc which winds round on its way. It is homotopic to the loop along the edge of the square,
run as often as the twist turns, followed by the diagonal; the loop run once clockwise is the
commutator of the two circles of the torus.

## Main results

* `Canon.CassonHeegaard.mk_turnedArc`
* `Canon.CassonHeegaard.turnLoop_class`
-/

noncomputable section

open Set Topology Real
open scoped unitInterval commutatorElement

namespace Canon.CassonHeegaard

theorem ringCover_congr {p q : RingStrip} {m : ℤ} (hr : p.1.1 = q.1.1)
    (hθ : p.1.2 = q.1.2 + m * (2 * π)) : ringCover p = ringCover q := by
  refine Subtype.ext ?_
  show (ringPoint (min p.1.1 (squareRadius p.1.2), p.1.2)).1 =
    (ringPoint (min q.1.1 (squareRadius q.1.2), q.1.2)).1
  rw [hr, hθ, ringPoint_add_int_mul, squareRadius, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rfl

theorem turnLoop_neg_one : turnLoop (-1) = (turnLoop 1).symm := by
  refine Path.ext (funext fun t => ?_)
  refine ringCover_congr (p := stripCorner _) (q := stripCorner _) (m := 1) rfl ?_
  simp [stripCorner, unitInterval.coe_symm_eq]
  ring

/-- One clockwise turn is the commutator of the two circles. -/
theorem turnLoop_class_one : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop 1)) =
    ⁅FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleA),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleB)⁆ := by
  rw [mk_turnLoop_one, commutatorElement_def]
  change _ = (Path.Homotopic.Quotient.mk handleB).symm.trans
    ((Path.Homotopic.Quotient.mk handleA).symm.trans
      ((Path.Homotopic.Quotient.mk handleB).trans (Path.Homotopic.Quotient.mk handleA)))
  simp [Path.Homotopic.Quotient.trans_assoc]

/-- A turn one way or the other is a power of the commutator. -/
theorem turnLoop_class {k : ℤ} (hk : k = 1 ∨ k = -1) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (turnLoop k)) =
      ⁅FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleA),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk handleB)⁆ ^ k := by
  rw [← turnLoop_class_one]
  rcases hk with rfl | rfl
  · rw [zpow_one]
  · rw [zpow_neg_one, turnLoop_neg_one, FundamentalGroup.inv_def]
    simp

/-- The radius along the diagonal. -/
def arcRadius (t : I) : ℝ := √2 * (π + t * (1 - π))

theorem one_lt_arcRadius (t : I) : 1 < arcRadius t := by
  have h2 : 1 < √2 := by simpa using sqrt_lt_sqrt zero_le_one one_lt_two
  have : 1 ≤ π + t * (1 - π) := by nlinarith [t.2.1, t.2.2, pi_gt_three]
  exact h2.trans_le (le_mul_of_one_le_right (sqrt_nonneg _) this)

theorem arcRadius_le_squareRadius (t : I) : arcRadius t ≤ squareRadius (π / 4) := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  rw [squareRadius, cos_pi_div_four, sin_pi_div_four, max_self,
    abs_of_pos (by positivity : (0 : ℝ) < √2 / 2), le_div_iff₀ (by positivity), arcRadius]
  rw [show √2 * (π + t * (1 - π)) * (√2 / 2) = π + t * (1 - π) by
    linear_combination ((π + t * (1 - π)) / 2) * h2]
  nlinarith [t.2.1, pi_gt_three]

theorem arcRadius_one : arcRadius 1 = √2 := by simp [arcRadius]

/-- The end of the diagonal in the strip, in the direction `θ`. -/
def stripInner (θ : ℝ) : RingStrip := ⟨(arcRadius 1, θ), one_lt_arcRadius 1⟩

theorem ringCover_apply {R θ : ℝ} (h : 1 < R) (hR : R ≤ squareRadius θ) :
    ((ringCover ⟨(R, θ), h⟩ : Circle × Circle), (0 : ℝ)) = ringPoint (R, θ) := by
  show ((ringPoint (min R (squareRadius θ), θ)).1, (0 : ℝ)) = _
  rw [min_eq_left hR]
  rfl

/-- The diagonal in the strip, in the direction `θ`. -/
def stripRadial (θ : ℝ) : Path (stripCorner θ) (stripInner θ) where
  toFun t := ⟨(arcRadius t, θ), one_lt_arcRadius t⟩
  continuous_toFun := Continuous.subtype_mk ((by unfold arcRadius; fun_prop :
    Continuous arcRadius).prodMk continuous_const) _
  source' := Subtype.ext (by simp [stripCorner, arcRadius, mul_comm])
  target' := rfl

/-- The end of the diagonal, inside the circle of radius `3 / 2`. -/
def innerPoint : HandleTorus := ringCover (stripInner (π / 4))

theorem ringCover_stripInner (k : ℤ) :
    innerPoint = ringCover (stripInner (π / 4 - k * (2 * π))) :=
  ringCover_congr (m := k) rfl (by simp [stripInner])

theorem torusCorner_eq : torusCorner = ringCover (stripCorner (π / 4)) := by
  simpa using (ringCover_stripCorner 0).symm

/-- The diagonal from the corner. -/
def radialArc : Path torusCorner innerPoint :=
  ((stripRadial (π / 4)).map ringCover.continuous).cast torusCorner_eq rfl

theorem radialArc_apply (t : I) :
    ((radialArc t : Circle × Circle), (0 : ℝ)) = ringPoint (arcRadius t, π / 4) :=
  ringCover_apply _ (arcRadius_le_squareRadius t)

theorem diagonalArc_eq (t : I) : diagonalArc t = ringPoint (arcRadius t, π / 4) := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have : arcRadius t * (√2 / 2) = π + t * (1 - π) := by
    rw [arcRadius]
    linear_combination ((π + t * (1 - π)) / 2) * h2
  simp [diagonalArc, ringPoint, this]

variable {φ : ℝ → ℝ}

theorem five_halves_le_arcRadius_zero : 5 / 2 ≤ arcRadius 0 := by
  simp only [arcRadius, Set.Icc.coe_zero, zero_mul, add_zero]
  nlinarith [pi_gt_three, one_le_sqrt.2 (one_le_two (α := ℝ))]

theorem arcRadius_one_le : arcRadius 1 ≤ 3 / 2 := by
  rw [arcRadius_one, sqrt_le_left (by norm_num)]
  norm_num

/-- The diagonal turned by `φ`, in the strip. -/
def stripTurned (k : ℤ) (hφ : Continuous φ) (h0 : ∀ R, 5 / 2 ≤ R → φ R = 0)
    (h1 : ∀ R ≤ 3 / 2, φ R = 1) :
    Path (stripCorner (π / 4)) (stripInner (π / 4 - k * (2 * π))) where
  toFun t := ⟨(arcRadius t, π / 4 - k * (2 * π) * φ (arcRadius t)), one_lt_arcRadius t⟩
  continuous_toFun := Continuous.subtype_mk (by unfold arcRadius; fun_prop) _
  source' := Subtype.ext (Prod.ext (by simp [stripCorner, arcRadius, mul_comm])
    (by simp [stripCorner, h0 _ five_halves_le_arcRadius_zero]))
  target' := Subtype.ext (Prod.ext rfl (by simp [stripInner, h1 _ arcRadius_one_le]))

/-- The diagonal turned by `φ`. -/
def turnedArc (k : ℤ) (hφ : Continuous φ) (h0 : ∀ R, 5 / 2 ≤ R → φ R = 0)
    (h1 : ∀ R ≤ 3 / 2, φ R = 1) : Path torusCorner innerPoint :=
  ((stripTurned k hφ h0 h1).map ringCover.continuous).cast torusCorner_eq (ringCover_stripInner k)

variable {k : ℤ} (hφ : Continuous φ) (h0 : ∀ R, 5 / 2 ≤ R → φ R = 0)
  (h1 : ∀ R ≤ 3 / 2, φ R = 1)

theorem turnedArc_apply (t : I) : ((turnedArc k hφ h0 h1 t : Circle × Circle), (0 : ℝ)) =
    ringPoint (arcRadius t, π / 4 - k * (2 * π) * φ (arcRadius t)) := by
  refine ringCover_apply _ ?_
  rcases le_total (5 / 2) (arcRadius t) with h | h
  · simpa [h0 _ h] using arcRadius_le_squareRadius t
  · exact h.trans (((by norm_num : (5 / 2 : ℝ) ≤ 3).trans pi_gt_three.le).trans
      (pi_le_squareRadius _))

/-- The turned diagonal is the loop along the edge followed by the diagonal. -/
theorem mk_turnedArc : Path.Homotopic.Quotient.mk (turnedArc k hφ h0 h1) =
    Path.Homotopic.Quotient.mk ((turnLoop k).trans radialArc) := by
  refine mk_eq_of_strip _ _ (stripTurned k hφ h0 h1)
    ((stripTurn k).trans (stripRadial (π / 4 - k * (2 * π)))) (fun t => rfl) fun t => ?_
  refine trans_apply_congr (fun s => rfl) (fun s => ?_) t
  exact ringCover_congr (p := stripRadial (π / 4) s) (m := k) rfl
    (show π / 4 = π / 4 - k * (2 * π) + k * (2 * π) by ring)

end Canon.CassonHeegaard

end
