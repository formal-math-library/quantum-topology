import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Straighten

/-!
# The handlebody of a Y-graph is a plane less three points times a line

The straightening diffeomorphism carries each of the three lines onto a whole vertical line.

## Main results

* `Canon.YGraphModel.straightenInv_mem_iff`: the handlebody becomes the plane less three points,
  times the line.
* `Canon.YGraphModel.det_fderiv_straightenInv_pos`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.YGraphModel

open UnknotTube (V)

/-- The way back is injective. -/
theorem injective_straightenInv : Injective straightenInv :=
  LeftInverse.injective straightenMap_straightenInv

/-- A point of the space of a line is a point of the line. -/
private theorem eq_line {p : V} {j : Fin 3} (h₁ : p j = 7 / 3) (h₂ : p (j + 2) = 0) :
    p = line j (p (j + 1)) := by
  ext i
  fin_cases j <;> fin_cases i <;> simp at h₁ h₂ <;> simp [line, planar, h₁, h₂]

/-- The way back lands in the handlebody exactly off three vertical lines. -/
theorem straightenInv_mem_iff {q : V} : straightenInv q ∈ yGraphDomain ↔
    ¬(q 0 = 1 ∧ q 1 = 0) ∧ ¬(q 0 = 2 ∧ q 1 = 0) ∧ ¬(q 0 = 3 ∧ q 1 = 0) := by
  have key : ∀ (j : Fin 3) (b : ℝ), straightenMap (line j b) = q →
      straightenInv q ∉ yGraphDomain := fun j b e hm => hm j (by
    rw [← e, straightenInv_straightenMap, line]
    exact ⟨planar_apply_self _ _ _, planar_apply_two _ _ _⟩)
  constructor
  · intro hm
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact key 0 (5 * q 2 - 7 / 3) (by
        rw [straighten_line_zero]; ext i; fin_cases i <;> simp [e.1, e.2]) hm
    · exact key 1 (7 / 3 - 5 * q 2) (by
        rw [straighten_line_one]; ext i; fin_cases i <;> simp [e.1, e.2]) hm
    · exact key 2 (5 * q 2 + 7 / 3) (by
        rw [straighten_line_two]; ext i; fin_cases i <;> simp [e.1, e.2]) hm
  · rintro ⟨h₀, h₁, h₂⟩ j ⟨e₁, e₂⟩
    have hq := (straightenMap_straightenInv q).symm.trans
      (congrArg straightenMap (eq_line e₁ e₂))
    fin_cases j
    · exact h₀ (by rw [hq]; simp [straighten_line_zero])
    · exact h₁ (by rw [hq]; simp [straighten_line_one])
    · exact h₂ (by rw [hq]; simp [straighten_line_two])

/-- The way back preserves orientation. -/
theorem det_fderiv_straightenInv_pos (q : V) : 0 < (fderiv ℝ straightenInv q).det := by
  have h := (contDiff_straightenMap.differentiable (by simp) (straightenInv q)).hasFDerivAt.comp q
    (contDiff_straightenInv.differentiable (by simp) q).hasFDerivAt
  rw [show straightenMap ∘ straightenInv = id from funext straightenMap_straightenInv] at h
  have e := congrArg ContinuousLinearMap.det (h.unique (hasFDerivAt_id q))
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.det] at e
  simp at e
  exact pos_of_mul_pos_right (e.symm ▸ one_pos) (det_fderiv_straightenMap_pos _).le

end Canon.YGraphModel

end
