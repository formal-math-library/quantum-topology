/-
Second basepoints for the diagram of two crossing circles on the sphere.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SphereSymmetries
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Two pairs of basepoints and two crossing circles on the sphere

The diagram of two unit circles about `0` and `1 / 2` on the sphere has one basepoint inside both
circles and one outside both.  A second basepoint in each of these two regions makes it a diagram of
an unlink with two components, and a second basepoint in each of the other two regions makes it a
diagram of the unknot.

## Main results

* `Published5.mem_component_planeCircle`: points on the same side of a round circle lie in one
  component of its complement.
* `Published5.unlinkPoints`, `Published5.unknotPoints`: the second basepoints, with their positions.
-/

open Set Metric FloerAnalysis FloerAnalysis.PlaneCircles FloerAnalysis.SphereDiagrams
  FloerAnalysis.SphereSymmetries

noncomputable section

namespace Published5

/-- Points on the same side of a round circle lie in one component of its complement. -/
theorem mem_component_planeCircle {c : ℂ} {r : ℝ} (hr : 0 < r) {a b : ℂ}
    (h : ‖a - c‖ < r ∧ ‖b - c‖ < r ∨ r < ‖a - c‖ ∧ r < ‖b - c‖) :
    (b : OnePoint ℂ) ∈ connectedComponentIn
      (⋃ i : Fin 1, range ((fun _ => planeCircle c r) i))ᶜ (a : OnePoint ℂ) := by
  rw [iUnion_one]
  have key : ∀ U : Set ℂ, IsPreconnected U → a ∈ U → b ∈ U → (∀ z ∈ U, ‖z - c‖ ≠ r) →
      (b : OnePoint ℂ) ∈ connectedComponentIn (range (planeCircle c r))ᶜ (a : OnePoint ℂ) := by
    intro U hU ha hb hUr
    refine (hU.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ha) ?_ (mem_image_of_mem _ hb)
    rintro _ ⟨z, hz, rfl⟩ h'
    exact hUr z hz ((coe_mem_range_planeCircle hr).1 h')
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine key (ball c r) (convex_ball c r).isPreconnected (mem_ball_iff_norm.2 ha)
      (mem_ball_iff_norm.2 hb) fun z hz => (mem_ball_iff_norm.1 hz).ne
  · exact key {z | r < ‖z - c‖} (isPreconnected_outside c hr.le) ha hb fun z hz => ne_of_gt hz

/-- Basepoints in the regions of the old ones, for the unlink. -/
def unlinkPoints (i : Fin 2) : OnePoint ℂ := ((![-(1 / 4), 4] i : ℂ) : OnePoint ℂ)

/-- Basepoints in the other two regions, for the unknot. -/
def unknotPoints (i : Fin 2) : OnePoint ℂ := ((![-(3 / 4), 5 / 4] i : ℂ) : OnePoint ℂ)

/-- The second basepoints of the unlink differ from the first ones. -/
theorem unlinkPoints_ne (i j : Fin 2) : unlinkPoints i ≠ crossedDiagram.w j := fun h => by
  have := OnePoint.coe_injective h
  fin_cases i <;> fin_cases j <;> norm_num at this

/-- The second basepoints of the unknot differ from the first ones. -/
theorem unknotPoints_ne (i : Fin 2) : unknotPoints i ≠ crossedDiagram.w i := fun h => by
  have := OnePoint.coe_injective h
  fin_cases i <;> norm_num at this

/-- The second basepoints of the unlink differ from each other. -/
theorem injective_unlinkPoints : Function.Injective unlinkPoints := fun i j h => by
  have := OnePoint.coe_injective h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this

/-- A point of the plane at other distances than `1` from the two centres lies off the circles. -/
theorem notMem_crossedDiagram {z : ℂ} (h : ‖z‖ ≠ 1) (h' : ‖z - 1 / 2‖ ≠ 1) :
    (z : OnePoint ℂ) ∉
      (⋃ i, range (crossedDiagram.lower i)) ∪ ⋃ j, range (crossedDiagram.upper j) := by
  rw [iUnion_one, iUnion_one, mem_union, coe_mem_range_planeCircle one_pos,
    coe_mem_range_planeCircle one_pos, sub_zero]
  exact not_or.2 ⟨h, h'⟩

/-- The second basepoints of the unlink lie off the circles. -/
theorem unlinkPoints_notMem (i : Fin 2) : unlinkPoints i ∉
    (⋃ i, range (crossedDiagram.lower i)) ∪ ⋃ j, range (crossedDiagram.upper j) := by
  fin_cases i <;> exact notMem_crossedDiagram (by norm_num) (by norm_num)

/-- The second basepoints of the unknot lie off the circles. -/
theorem unknotPoints_notMem (i : Fin 2) : unknotPoints i ∉
    (⋃ i, range (crossedDiagram.lower i)) ∪ ⋃ j, range (crossedDiagram.upper j) := by
  fin_cases i <;> exact notMem_crossedDiagram (by norm_num) (by norm_num)

/-- Each pair of the unlink lies on one side of the lower circle. -/
theorem unlinkPoints_mem_lower (i : Fin 2) : unlinkPoints i ∈
    connectedComponentIn (⋃ i, range (crossedDiagram.lower i))ᶜ (crossedDiagram.w i) := by
  fin_cases i
  · exact mem_component_planeCircle one_pos (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact mem_component_planeCircle one_pos (Or.inr ⟨by norm_num, by norm_num⟩)

/-- Each pair of the unlink lies on one side of the upper circle. -/
theorem unlinkPoints_mem_upper (i : Fin 2) : unlinkPoints i ∈
    connectedComponentIn (⋃ j, range (crossedDiagram.upper j))ᶜ (crossedDiagram.w i) := by
  fin_cases i
  · exact mem_component_planeCircle one_pos (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact mem_component_planeCircle one_pos (Or.inr ⟨by norm_num, by norm_num⟩)

/-- Each pair of the unknot lies on one side of the lower circle. -/
theorem unknotPoints_mem_lower (i : Fin 2) : unknotPoints i ∈
    connectedComponentIn (⋃ i, range (crossedDiagram.lower i))ᶜ (crossedDiagram.w i) := by
  fin_cases i
  · exact mem_component_planeCircle one_pos (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact mem_component_planeCircle one_pos (Or.inr ⟨by norm_num, by norm_num⟩)

/-- The upper circle pairs the basepoints of the unknot the other way round. -/
theorem unknotPoints_mem_upper (i : Fin 2) : unknotPoints (Equiv.swap 0 1 i) ∈
    connectedComponentIn (⋃ j, range (crossedDiagram.upper j))ᶜ (crossedDiagram.w i) := by
  fin_cases i
  · exact mem_component_planeCircle one_pos (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact mem_component_planeCircle one_pos (Or.inr ⟨by norm_num, by norm_num⟩)

/-- The exchange of two elements has a single cycle. -/
theorem sameCycle_swap (i j : Fin 2) : (Equiv.swap (0 : Fin 2) 1).SameCycle i j := by
  fin_cases i <;> fin_cases j
  exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by simp⟩, ⟨1, by simp⟩, Equiv.Perm.SameCycle.refl _ _]

end Published5
