/-
A category with one object and three morphisms, with a topology on the morphisms for which
composition is continuous in the first variable and not in the second.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Topology.Sets.Opens

/-!
# A composition that is continuous in one variable only

The morphisms `0`, `1`, `2` of a category with one object compose by the rule "the composite of
`x` and `y` is `x` if `y = 0` and `y` otherwise", so that `0` is the identity.  For the topology
whose open sets are `∅`, `{1}` and the whole set, composing with a fixed morphism on the right
is continuous, and composing with `1` on the left is not.

* `RightZeroCategory.category`, `RightZeroCategory.topology`.
* `RightZeroCategory.continuous_comp_right`, `RightZeroCategory.not_continuous_comp_left`,
  `RightZeroCategory.not_continuous_comp`.
-/

namespace RightZeroCategory

open CategoryTheory

/-- The category with one object and the morphisms `0`, `1`, `2`: the composite of `x` and `y`
is `x` if `y = 0` and `y` otherwise, and the identity is `0`. -/
abbrev category : Category Unit where
  Hom _ _ := Fin 3
  id _ := (0 : Fin 3)
  comp x y := if y = (0 : Fin 3) then x else y
  id_comp := by decide
  comp_id := by decide
  assoc := by decide

/-- The topology on `{0, 1, 2}` whose open sets are `∅`, `{1}` and the whole set. -/
abbrev topology : TopologicalSpace (Fin 3) :=
  TopologicalSpace.induced (fun x : Fin 3 => x = 1) sierpinskiSpace

/-- An open set that contains `0` contains `2`. -/
theorem two_mem_of_isOpen {s : Set (Fin 3)} (hs : @IsOpen _ topology s) (h0 : (0 : Fin 3) ∈ s) :
    (2 : Fin 3) ∈ s := by
  obtain ⟨t, -, rfl⟩ := isOpen_induced_iff.1 hs
  have h1 : ((0 : Fin 3) = 1) = ((2 : Fin 3) = 1) := by decide
  exact show ((2 : Fin 3) = 1) ∈ t from h1 ▸ h0

/-- Composing with a fixed morphism on the right is continuous. -/
theorem continuous_comp_right (g : Fin 3) :
    @Continuous _ _ topology topology fun f : Fin 3 => if g = 0 then f else g := by
  by_cases h : g = 0
  · simp only [h, if_true]
    exact @continuous_id _ topology
  · simp only [h, if_false]
    exact @continuous_const _ _ topology topology g

/-- Composing with the morphism `1` on the left is not continuous. -/
theorem not_continuous_comp_left :
    ¬ @Continuous _ _ topology topology fun g : Fin 3 => if g = 0 then (1 : Fin 3) else g := by
  intro hc
  have ho : @IsOpen _ topology ({1} : Set (Fin 3)) :=
    isOpen_induced_iff.2 ⟨{True}, isOpen_singleton_true, by ext x; simp⟩
  have h2 := two_mem_of_isOpen ((@continuous_def _ _ topology topology _).1 hc _ ho)
    (show (if (0 : Fin 3) = 0 then (1 : Fin 3) else 0) = 1 by decide)
  exact absurd (show (if (2 : Fin 3) = 0 then (1 : Fin 3) else 2) = 1 from h2) (by decide)

/-- The composition is not continuous on the product. -/
theorem not_continuous_comp :
    ¬ @Continuous (Fin 3 × Fin 3) (Fin 3) (@instTopologicalSpaceProd _ _ topology topology)
      topology fun p => if p.2 = 0 then p.1 else p.2 := by
  intro h
  have hc : @Continuous (Fin 3) (Fin 3 × Fin 3) topology
      (@instTopologicalSpaceProd _ _ topology topology) fun g => ((1 : Fin 3), g) :=
    @Continuous.prodMk _ _ _ topology topology topology _ _
      (@continuous_const _ _ topology topology 1) (@continuous_id _ topology)
  exact not_continuous_comp_left (@Continuous.comp (Fin 3) (Fin 3 × Fin 3) (Fin 3) topology
    (@instTopologicalSpaceProd _ _ topology topology) topology _ _ h hc)

end RightZeroCategory
