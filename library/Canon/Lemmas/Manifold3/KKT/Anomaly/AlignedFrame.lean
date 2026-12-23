/-
The frame carrying one direction to another.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.RotationForm

/-!
# The frame of the rotation between two directions

For two vectors `p` and `q` that are not opposite, the half turn about `p` followed by the half
turn about `‖q‖ p + ‖p‖ q` is a rotation that carries the direction of `p` to that of `q`.  The
images of the coordinate vectors are a positive orthonormal frame whose combination with the
coordinates of `p` is a positive multiple of `q`.

## Main definitions

* `Manifold3.KKT.halfTurn`, `Manifold3.KKT.midVector`, `Manifold3.KKT.alignedFrame`.

## Main results

* `Manifold3.KKT.isFrame_alignedFrame`, `Manifold3.KKT.frameCombination_alignedFrame`

This file contains lemmas and auxiliary definitions only.
-/

open scoped RealInnerProductSpace ContDiff
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

/-- The half turn about a line, `x ↦ 2 ⟨v, x⟩ v / ⟨v, v⟩ - x`. -/
def halfTurn (v : R3) : R3 →ₗ[ℝ] R3 :=
  (2 / ⟪v, v⟫) • (innerSL ℝ v).toLinearMap.smulRight v - LinearMap.id

theorem halfTurn_apply (v x : R3) : halfTurn v x = (2 / ⟪v, v⟫ * ⟪v, x⟫) • v - x := by
  simp [halfTurn, smul_smul]

theorem halfTurn_smul {c : ℝ} (hc : c ≠ 0) (v : R3) : halfTurn (c • v) = halfTurn v := by
  refine LinearMap.ext fun x => ?_
  rw [halfTurn_apply, halfTurn_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, smul_smul]
  congr 2
  field_simp

theorem halfTurn_self {v : R3} (hv : v ≠ 0) : halfTurn v v = v := by
  rw [halfTurn_apply, div_mul_cancel₀ _ (inner_self_ne_zero.2 hv), two_smul, add_sub_cancel_right]

theorem inner_halfTurn {v : R3} (hv : v ≠ 0) (x y : R3) :
    ⟪halfTurn v x, halfTurn v y⟫ = ⟪x, y⟫ := by
  have h := inner_self_ne_zero (𝕜 := ℝ) (E := R3).2 hv
  simp only [halfTurn_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v x]
  field_simp
  ring

theorem tripleDet_lineTurn {v : R3} (hv : v ≠ 0) (x y z : R3) :
    tripleDet (halfTurn v x) (halfTurn v y) (halfTurn v z) = tripleDet x y z := by
  have h : 2 / ⟪v, v⟫ * ⟪v, v⟫ = 2 := div_mul_cancel₀ _ (inner_self_ne_zero.2 hv)
  simp only [halfTurn_apply, tripleDet, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  generalize 2 / ⟪v, v⟫ = c at h
  simp only [inner_eq_sum] at h ⊢
  linear_combination (x 0 * (y 1 * z 2 - y 2 * z 1) - y 0 * (x 1 * z 2 - x 2 * z 1) +
    z 0 * (x 1 * y 2 - x 2 * y 1)) * h

/-- The bisector of two directions. -/
def midVector (p q : R3) : R3 :=
  ‖q‖ • p + ‖p‖ • q

/-- The bisector vanishes only for opposite directions. -/
theorem midVector_ne_zero {p q : R3} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : ∀ c : ℝ, 0 ≤ c → q ≠ -(c • p)) : midVector p q ≠ 0 := by
  intro h0
  refine h (‖q‖ / ‖p‖) (by positivity) ?_
  have e : ‖p‖ • q = -(‖q‖ • p) := eq_neg_of_add_eq_zero_right h0
  rw [div_eq_inv_mul, ← smul_smul, ← smul_neg, ← e, inv_smul_smul₀ (norm_ne_zero_iff.2 hp)]

/-- The frame of the rotation from the direction of `p` to that of `q`. -/
def alignedFrame (p q : R3) (i : Fin 3) : R3 :=
  halfTurn (midVector p q) (halfTurn p (EuclideanSpace.single i 1))

theorem isFrame_alignedFrame {p q : R3} (hp : p ≠ 0) (hm : midVector p q ≠ 0) :
    IsFrame (alignedFrame p q) := by
  refine ⟨orthonormal_iff_ite.2 fun a b => ?_, ?_⟩
  · rw [alignedFrame, alignedFrame, inner_halfTurn hm, inner_halfTurn hp]
    simp [PiLp.inner_apply, PiLp.single_apply, eq_comm]
  · rw [alignedFrame, alignedFrame, alignedFrame, tripleDet_lineTurn hm, tripleDet_lineTurn hp]
    simp [tripleDet]

/-- The rotation carries the direction of `p` to that of `q`. -/
theorem frameCombination_alignedFrame {p q : R3} (hp : p ≠ 0) (hq : q ≠ 0)
    (hm : midVector p q ≠ 0) :
    frameCombination (alignedFrame p q) p = (‖p‖ / ‖q‖) • q := by
  have e : frameCombination (alignedFrame p q) p = halfTurn (midVector p q) p := by
    have hL : ∀ L : R3 →ₗ[ℝ] R3, ∑ i, p i • L (EuclideanSpace.single i 1) = L p := fun L => by
      rw [Finset.sum_congr rfl fun i _ => (L.map_smul (p i) _).symm, ← map_sum]
      exact congrArg L (by simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p)
    exact (hL ((halfTurn (midVector p q)).comp (halfTurn p))).trans
      (congrArg (halfTurn (midVector p q)) (halfTurn_self hp))
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h : 2 / ⟪midVector p q, midVector p q⟫ * ⟪midVector p q, p⟫ = 1 / ‖q‖ := by
    have hmm := inner_self_ne_zero (𝕜 := ℝ) (E := R3).2 hm
    rw [div_mul_eq_mul_div, div_eq_div_iff hmm hn]
    simp only [midVector, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm p q]
    simp only [real_inner_self_eq_norm_sq]
    ring
  rw [e, halfTurn_apply, h, midVector, smul_add, smul_smul, smul_smul, one_div_mul_cancel hn,
    one_smul, add_sub_cancel_left]
  congr 1
  ring

theorem midVector_smul {c : ℝ} (hc : 0 ≤ c) (p q : R3) :
    midVector (c • p) (c • q) = (c * c) • midVector p q := by
  simp only [midVector, norm_smul, Real.norm_of_nonneg hc, smul_add, smul_smul]
  ring_nf

/-- The frame depends only on the rays. -/
theorem alignedFrame_smul {c : ℝ} (hc : 0 < c) (p q : R3) :
    alignedFrame (c • p) (c • q) = alignedFrame p q := by
  funext i
  rw [alignedFrame, midVector_smul hc.le, halfTurn_smul (by positivity), halfTurn_smul hc.ne',
    alignedFrame]

/-- The frame is even. -/
theorem alignedFrame_neg (p q : R3) : alignedFrame (-p) (-q) = alignedFrame p q := by
  have e : midVector (-p) (-q) = (-1 : ℝ) • midVector p q := by
    simp [midVector, add_comm]
  funext i
  rw [alignedFrame, e, halfTurn_smul (by norm_num), ← neg_one_smul ℝ p,
    halfTurn_smul (by norm_num), alignedFrame]

/-- The frame of one direction is the standard one. -/
theorem alignedFrame_self {p : R3} (hp : p ≠ 0) (i : Fin 3) :
    alignedFrame p p i = EuclideanSpace.single i 1 := by
  have e : midVector p p = (2 * ‖p‖) • p := by
    rw [midVector, ← add_smul]
    ring_nf
  rw [alignedFrame, e, halfTurn_smul (by positivity), halfTurn_apply, halfTurn_apply]
  simp only [inner_sub_right, real_inner_smul_right]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have := inner_self_ne_zero (𝕜 := ℝ) (E := R3).2 hp
  match_scalars
  · field_simp
    ring
  · ring

/-- The frame depends smoothly on the vectors. -/
theorem contDiffAt_alignedFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {P Q : X → R3} (hP : ContDiffAt ℝ ∞ P x) (hQ : ContDiffAt ℝ ∞ Q x) (hp : P x ≠ 0)
    (hq : Q x ≠ 0) (hm : midVector (P x) (Q x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => alignedFrame (P y) (Q y)) x := by
  have hM : ContDiffAt ℝ ∞ (fun y => midVector (P y) (Q y)) x :=
    ((hQ.norm ℝ hq).smul hP).add ((hP.norm ℝ hp).smul hQ)
  have hturn : ∀ {v w : X → R3}, ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ w x → v x ≠ 0 →
      ContDiffAt ℝ ∞ (fun y => halfTurn (v y) (w y)) x := fun hv hw h0 => by
    simp only [halfTurn_apply]
    exact (((contDiffAt_const.div (hv.inner ℝ hv) (inner_self_ne_zero.2 h0)).mul
      (hv.inner ℝ hw)).smul hv).sub hw
  exact contDiffAt_pi.2 fun i => hturn hM (hturn hP contDiffAt_const hp) hm

end Manifold3.KKT

end
