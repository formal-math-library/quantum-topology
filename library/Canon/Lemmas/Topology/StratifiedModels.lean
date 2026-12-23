import Canon.Lemmas.Topology.OpenCone
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Model spaces for stratifications

The index of the stratum on the line stratified at the origin, the homeomorphism of the cone
over two points with the line, and the open half-plane with a point of its edge added.

## Main definitions

* `Topology.originStrata`, `Topology.coneBoolHomeomorph`, `Topology.halfPlaneWithOrigin`.
-/

open NNReal

namespace Topology

/-- The strata of the line stratified at the origin: `0` at the origin, `1` elsewhere. -/
noncomputable def originStrata (x : ℝ) : ℕ :=
  if x = 0 then 0 else 1

/-- The cone over two points is the line. -/
noncomputable def coneBoolHomeomorph : OpenCone Bool ≃ₜ ℝ where
  toFun := Quotient.lift
    (Sum.elim (fun _ => (0 : ℝ)) fun z : ℝ≥0 × Bool => bif z.2 then (z.1 : ℝ) else -(z.1 : ℝ))
    fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · rcases a with _ | ⟨t, _ | _⟩ <;> rcases b with _ | ⟨t', _ | _⟩ <;>
          simp_all
  invFun x := if 0 ≤ x then OpenCone.mk x.toNNReal true else OpenCone.mk (-x).toNNReal false
  left_inv c := by
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, b, ht, rfl⟩
    · show (if (0 : ℝ) ≤ 0 then OpenCone.mk (0 : ℝ).toNNReal true else _) = OpenCone.apex
      simp
    · show (if (0 : ℝ) ≤ (bif b then (t : ℝ) else -(t : ℝ)) then
        OpenCone.mk (bif b then (t : ℝ) else -(t : ℝ)).toNNReal true else
        OpenCone.mk (-(bif b then (t : ℝ) else -(t : ℝ))).toNNReal false) = OpenCone.mk t b
      cases b
      · have : ¬ (0 : ℝ) ≤ -(t : ℝ) := by simpa using ht
        simp [this]
      · simp
  right_inv x := by
    by_cases h : 0 ≤ x
    · simp only [h, if_true]
      exact max_eq_left h
    · simp only [h, if_false]
      show -((-x).toNNReal : ℝ) = x
      rw [Real.coe_toNNReal _ (by linarith), neg_neg]
  continuous_toFun := by
    refine OpenCone.continuous_iff.2 (continuous_prod_of_discrete_right.2 fun b => ?_)
    cases b
    · exact NNReal.continuous_coe.neg
    · exact NNReal.continuous_coe
  continuous_invFun := by
    refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun x hx => ?_
    · exact OpenCone.continuous_mk.comp (continuous_real_toNNReal.prodMk continuous_const)
    · exact OpenCone.continuous_mk.comp
        ((continuous_real_toNNReal.comp continuous_neg).prodMk continuous_const)
    · simp [← (show (0 : ℝ) = x from hx)]

/-- The open upper half-plane with the origin added. -/
def halfPlaneWithOrigin : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v = 0 ∨ 0 < v 1}

end Topology
