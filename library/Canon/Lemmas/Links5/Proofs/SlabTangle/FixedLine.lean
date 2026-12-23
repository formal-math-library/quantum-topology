/-
A strand that winds around a fixed line of the slab.
-/
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Links5.Proofs.SlabTangle.Classes

/-!
# Fixed lines

All tangles are congruent modulo the weight one, since a strand may pass through a fixed line. The
string links of the tangles need not be `C_k`-equivalent, for any `k`: the strands do not pass
through the holes of the plane. So with fixed lines congruence is coarser than `C_k`-equivalence.

## Main definitions

- `Links5.aroundLine`: a strand that runs once around a fixed line.

## Main results

- `Links5.exists_isCongruent_not_cEquiv`: congruent tangles with inequivalent string links.
-/

open Set Clasper StringLinkClass
open Canon (SlabTangle fixedLines)
open Canon.SlabTangle (IsCongruent)
open scoped Manifold ContDiff Real

noncomputable section

namespace Links5

attribute [local instance] fact_finrank_plane

/-- The angle of a strand that makes a turn in the middle half of the slab. -/
def turn (t : ℝ) : ℝ := 2 * π * Real.smoothTransition (2 * t - 1 / 2)

/-- The angle is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The strand that runs once around the fixed line. -/
def aroundLine : SlabTangle 1 1 where
  toFun _ t := !₂[2 - Real.cos (turn t), -Real.sin (turn t), t]
  smooth i := by
    have := contDiff_turn
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  deriv_ne_zero i t _ hd := by
    have := contDiff_turn
    have hs : ContDiff ℝ ∞ fun t : ℝ =>
        (!₂[2 - Real.cos (turn t), -Real.sin (turn t), t] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
    have h2 := SlabTangle.hasDerivAt_coord (hs.differentiable (by simp) t).hasDerivAt 2
    rw [hd] at h2
    exact one_ne_zero ((hasDerivAt_id' t).unique (by simpa using h2))
  vertical := by
    refine ⟨1 / 4, by norm_num, fun i t ht => ?_⟩
    have h : Real.cos (turn t) = 1 ∧ Real.sin (turn t) = 0 := by
      rcases ht with ht | ht
      · rw [turn, Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp
      · rw [turn, Real.smoothTransition.one_of_one_le (by linarith)]
        simp
    rw [h.1, h.2, Fin.fin_one_eq_zero i]
    norm_num
  mem_slab i t ht := by simpa using ht
  injective i j s _ t _ he :=
    ⟨Subsingleton.elim _ _, congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) he⟩
  avoids i t _ := by
    rintro ⟨j, h0, h1⟩
    have := Real.sin_sq_add_cos_sq (turn t)
    rw [Fin.fin_one_eq_zero j] at h0
    norm_num at h0 h1
    rw [h0, h1] at this
    norm_num at this

/-- **Congruent tangles with inequivalent string links.** -/
theorem exists_isCongruent_not_cEquiv : ∃ X Y : SlabTangle 1 1, IsCongruent 1 X Y ∧ ∀ k,
    ¬ cEquiv (planeOrientation 1 1) (feet 1 1) k (mk (verticalEquiv 1 1 X))
      (mk (verticalEquiv 1 1 Y)) := by
  refine ⟨aroundLine, SlabTangle.straight 1 1, SlabTangle.isCongruent_one _ _, fun k h => ?_⟩
  -- the direction from the fixed line
  set w : planeOffLines 1 1 → Circle := fun q => Jordan.dir ⟨2 - q.1 0, -q.1 1⟩
  have hw : Continuous w := Jordan.continuousOn_dir.comp_continuous
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun q : planeOffLines 1 1 => ((2 - q.1 0, -q.1 1) : ℝ × ℝ))) fun q hq => by
    have h0 : 2 - q.1 0 = 0 := congrArg Complex.re hq
    have h1 : -q.1 1 = 0 := congrArg Complex.im hq
    refine q.2 0 ⟨?_, neg_eq_zero.1 h1⟩
    norm_num
    linarith
  have key := VerticalStringLink.angle_sub_eq_of_simpleCEquivalent (.refl _) (.refl _)
    (cEquiv_mk_iff.1 h) hw 0 (β := turn) (β' := fun _ => 0) contDiff_turn.continuous
    continuous_const (fun s => ?_) fun s => ?_
  · rw [turn, turn, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)] at key
    simp at key
  · refine (congrArg Jordan.dir ?_).trans
      (Jordan.dir_ofReal_mul one_pos (Circle.exp (turn s)))
    rw [Circle.coe_exp]
    exact Complex.ext (by simp [aroundLine, Complex.exp_ofReal_mul_I_re])
      (by simp [aroundLine, Complex.exp_ofReal_mul_I_im])
  · refine (congrArg Jordan.dir ?_).trans (Jordan.dir_ofReal_mul one_pos (Circle.exp 0))
    rw [Circle.exp_zero]
    exact Complex.ext (by norm_num) (by simp)

end Links5
