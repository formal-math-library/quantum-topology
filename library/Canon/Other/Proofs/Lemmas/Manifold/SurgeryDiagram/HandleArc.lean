import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# The strand over the handle

The surface of the handle meets the upper part of the plane `x = 0` in an arc, the graph of a
height over `w` which vanishes away from the handle.

## Main definitions

* `Canon.SurgeryDiagram.overLevel`: the level `y` over the hole at which the potential has a given
  value;
* `Canon.SurgeryDiagram.overHeight`: the height of the arc over `w`.

## Main results

* `Canon.SurgeryDiagram.contDiff_overHeight`, `Canon.SurgeryDiagram.bump_overHeight`: the arc is
  smooth and on the surface.
-/

noncomputable section

open Real (smoothTransition)
open Set Filter
open scoped ContDiff Topology

namespace Canon.SurgeryDiagram

theorem hasDerivAt_potential_zero (y : ℝ) : HasDerivAt (fun y => potential 0 y)
    (weight ((y - 1) ^ 2) + y * (deriv weight ((y - 1) ^ 2) * (2 * (y - 1)))) y := by
  have hw := ((contDiff_weight.differentiable (by simp)) ((y - 1) ^ 2)).hasDerivAt
  have hi : HasDerivAt (fun y : ℝ => (y - 1) ^ 2) (2 * (y - 1)) y :=
    (((hasDerivAt_id' y).sub_const 1).fun_pow 2).congr_deriv (by simp)
  refine (((hasDerivAt_id' y).fun_mul (hw.comp y hi)).congr_deriv
    (by simp only [Function.comp_apply]; ring)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp [potential, holeDist]

/-- Over the hole the potential rises. -/
theorem deriv_potential_zero_pos {y : ℝ} (hy : 3 / 2 ≤ y) :
    0 < weight ((y - 1) ^ 2) + y * (deriv weight ((y - 1) ^ 2) * (2 * (y - 1))) := by
  have h0 : 0 ≤ deriv weight ((y - 1) ^ 2) := monotone_weight.deriv_nonneg
  rcases hy.eq_or_lt with rfl | hy
  · rw [show (3 / 2 - 1 : ℝ) ^ 2 = 1 / 4 by norm_num, weight_rim, hasDerivAt_weight_rim.deriv]
    norm_num
  · exact add_pos_of_pos_of_nonneg (weight_pos (by nlinarith))
      (mul_nonneg (by linarith) (mul_nonneg h0 (by linarith)))

theorem strictMonoOn_potential_zero : StrictMonoOn (fun y => potential 0 y) (Ici (3 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun y _ => (hasDerivAt_potential_zero y).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_potential_zero y).deriv]
  exact deriv_potential_zero_pos hy.le

theorem exists_overLevel (r : ℝ) : ∃ y, 3 / 2 ≤ y ∧ (0 ≤ r → potential 0 y = r) := by
  by_cases hr : 0 ≤ r
  · obtain ⟨y, hy, e⟩ : r ∈ (fun y => potential 0 y) '' Icc (3 / 2) (r + 2) := by
      refine intermediate_value_Icc (by linarith)
        (fun y _ => (hasDerivAt_potential_zero y).continuousAt.continuousWithinAt) ⟨?_, ?_⟩
      · show potential 0 (3 / 2) ≤ r
        rw [potential, holeDist, show (0 : ℝ) ^ 2 + (3 / 2 - 1) ^ 2 = 1 / 4 by norm_num,
          weight_rim, mul_zero]
        exact hr
      · show r ≤ potential 0 (r + 2)
        rw [potential_eq_self (by unfold holeDist; nlinarith)]
        linarith
    exact ⟨y, hy.1, fun _ => e⟩
  · exact ⟨3 / 2, le_rfl, fun h => absurd h hr⟩

/-- The level over the hole at which the potential has the value `r`. -/
def overLevel (r : ℝ) : ℝ := (exists_overLevel r).choose

theorem three_halves_le_overLevel (r : ℝ) : 3 / 2 ≤ overLevel r :=
  (exists_overLevel r).choose_spec.1

theorem potential_overLevel {r : ℝ} (hr : 0 ≤ r) : potential 0 (overLevel r) = r :=
  (exists_overLevel r).choose_spec.2 hr

theorem eq_overLevel {r y : ℝ} (hy : 3 / 2 ≤ y) (e : potential 0 y = r) : y = overLevel r := by
  have hr : 0 ≤ r := e ▸ potential_nonneg_iff.2
    ⟨by linarith, by unfold holeDist; nlinarith⟩
  exact strictMonoOn_potential_zero.injOn hy (three_halves_le_overLevel r)
    (e.trans (potential_overLevel hr).symm)

theorem overLevel_eq_self {r : ℝ} (hr : 2 ≤ r) : overLevel r = r :=
  (eq_overLevel (by linarith) (potential_eq_self (by unfold holeDist; nlinarith))).symm

/-- The height of the strand over the handle. -/
def overHeight (w : ℝ) : ℝ := overLevel (w ^ 2) - w ^ 2

theorem overHeight_add_sq (w : ℝ) : overHeight w + w ^ 2 = overLevel (w ^ 2) := sub_add_cancel ..

theorem overHeight_nonneg (w : ℝ) : 0 ≤ overHeight w := by
  have e := potential_overLevel (sq_nonneg w)
  have := mul_le_of_le_one_right (a := overLevel (w ^ 2))
    (by linarith [three_halves_le_overLevel (w ^ 2)])
    (weight_le_one (holeDist 0 (overLevel (w ^ 2))))
  rw [potential] at e
  rw [overHeight]
  linarith

theorem overHeight_eq_zero {w : ℝ} (hw : 2 ≤ w ^ 2) : overHeight w = 0 := by
  rw [overHeight, overLevel_eq_self hw, sub_self]

/-- The arc lies on the surface. -/
theorem bump_overHeight (w : ℝ) : bump 0 w (overHeight w) = overHeight w :=
  bump_eq_iff.2 (by rw [overHeight_add_sq, potential_overLevel (sq_nonneg w)])

theorem contDiff_overHeight : ContDiff ℝ ∞ overHeight := by
  refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun w => ?_) (by fun_prop)
  set y₀ := overLevel (w ^ 2) with hy₀
  have hd := hasDerivAt_potential_zero y₀
  have hne := (deriv_potential_zero_pos (three_halves_le_overLevel (w ^ 2))).ne'
  have hf : ContDiffAt ℝ ∞ (fun y => potential 0 y) y₀ :=
    (contDiff_potential.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hF := hd.hasFDerivAt_equiv hne
  set φ := hf.toOpenPartialHomeomorph _ hF (by simp) with hφ
  have hsrc := hf.mem_toOpenPartialHomeomorph_source hF (by simp)
  have htgt : w ^ 2 ∈ φ.target := by
    rw [← potential_overLevel (sq_nonneg w)]
    exact hf.image_mem_toOpenPartialHomeomorph_target hF (by simp)
  have hφy : φ.symm (w ^ 2) = y₀ := by
    rw [← potential_overLevel (sq_nonneg w)]
    exact φ.left_inv hsrc
  have hev : ∀ᶠ r in 𝓝 (w ^ 2), 0 ≤ r → overLevel r = φ.symm r := by
    filter_upwards [φ.open_target.mem_nhds htgt,
      (φ.continuousAt_symm htgt).eventually (lt_mem_nhds (show (7 / 5 : ℝ) < φ.symm (w ^ 2) by
        rw [hφy]; linarith [three_halves_le_overLevel (w ^ 2)]))] with r hr hlt hr0
    have e : potential 0 (φ.symm r) = r := φ.right_inv hr
    refine (eq_overLevel ?_ e).symm
    by_contra! h
    have hw := weight_neg (ρ := holeDist 0 (φ.symm r)) (by unfold holeDist; nlinarith)
    rw [potential] at e
    nlinarith
  have hs : ContDiffAt ℝ ∞ φ.symm (w ^ 2) := by
    refine φ.contDiffAt_symm htgt (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne))
      ?_ ?_
    · rw [hφy]; exact hF
    · rw [hφy]; exact hf
  exact (hs.comp w (f := fun z : ℝ => z ^ 2) (by fun_prop)).congr_of_eventuallyEq
    (((continuous_pow 2).continuousAt.eventually hev).mono fun z hz => hz (sq_nonneg z))

end Canon.SurgeryDiagram
