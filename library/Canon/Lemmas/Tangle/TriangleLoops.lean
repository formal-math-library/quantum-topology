/-
The crossings of the two sides of a triangle of three strands away from the windows, and the
components without crossings.
-/
import Canon.Lemmas.Tangle.TriangleCorners

/-!
# The second side of a triangle, and the components without crossings

For the two sides `T`, `T'` of a triangle of three strands (`TangleB.IsTriangleChange`) this file
has the facts on the crossings of the windows of the second tangle `T'` that
`Canon.Lemmas.Tangle.TriangleCorners` has for the first, and compares the closed components
without crossings.  Every window carries crossings in both tangles, and outside the open windows
the two tangles have the same crossings, so a closed component passes through no crossing in one
tangle exactly when it passes through none in the other: the two tangles have the same number of
closed components without crossings, which is the number of loops of their codes.

## Main results

* `TangleB.IsTriangleChange.proj_curve_mem_crossings'`: the crossings of the windows of the
  second tangle.
* `TangleB.IsTriangleChange.card_loops_eq`: the two sides of a triangle have the same number of
  closed components without crossings.
-/

open Set

namespace TangleB

variable {k l : ℕ} {T T' : TangleB k l}

namespace IsTriangleChange

variable {x : Fin 3 → Fin k ⊕ Fin l} {lo hi : Fin 3 → ℝ} {p p' : Fin 3 → Fin 3 → ℝ}

/-- The point of a window of the second tangle at its crossing with another window is a point of
the second tangle. -/
theorem curve_mem_carrier' (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3} (hij : i ≠ j) :
    T'.curve (x i) (p' i j) ∈ T'.carrier :=
  T'.curve_mem_carrier_of_mem_familyDomain
    (h.window_subset_familyDomain i (Ioo_subset_Icc_self (h.mem' i j hij)))

/-- The points of two windows of the second tangle at their crossing are different. -/
theorem curve_ne' (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3} (hij : i ≠ j) :
    T'.curve (x i) (p' i j) ≠ T'.curve (x j) (p' j i) := by
  intro heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := h.front' i j hlt
    rw [heq] at h1
    exact lt_irrefl _ h1
  · have h1 := h.front' j i hgt
    rw [heq] at h1
    exact lt_irrefl _ h1

/-- The point of a window of the second tangle at its crossing with another window lies over a
crossing of the diagram of the second tangle. -/
theorem proj_curve_mem_crossings' (h : IsTriangleChange T T' x lo hi p p') {i j : Fin 3}
    (hij : i ≠ j) : proj (T'.curve (x i) (p' i j)) ∈ T'.crossings :=
  ⟨_, h.curve_mem_carrier' hij, _, h.curve_mem_carrier' hij.symm, h.curve_ne' hij, rfl,
    (h.proj_eq' i j hij).symm⟩

/-- A closed component passes through no crossing of the second side of a triangle exactly when
it passes through no crossing of the first. -/
theorem forall_notMem_crossings_iff (h : IsTriangleChange T T' x lo hi p p') (j : Fin l) :
    (∀ t, proj (T'.circle j t) ∉ T'.crossings) ↔ ∀ t, proj (T.circle j t) ∉ T.crossings := by
  have hother : ∀ w : Fin 3, ∃ u : Fin 3, w ≠ u := by decide
  constructor
  · intro hT' t hc
    -- the component carries no window, since a window has crossings
    have hno : ∀ w, x w ≠ Sum.inr j := by
      intro w hw
      obtain ⟨u, hu⟩ := hother w
      have h1 := h.proj_curve_mem_crossings' hu
      rw [hw] at h1
      exact hT' _ h1
    exact hT' t (h.base.proj_mem_crossings_of_not_inWindow (y := Sum.inr j) (mem_univ t)
      (fun w hw => absurd hw (hno w)) hc)
  · intro hT t hc
    have hno : ∀ w, x w ≠ Sum.inr j := by
      intro w hw
      obtain ⟨u, hu⟩ := hother w
      have h1 := h.proj_curve_mem_crossings hu
      rw [hw] at h1
      exact hT _ h1
    exact hT t (h.base.symm.proj_mem_crossings_of_not_inWindow (y := Sum.inr j) (mem_univ t)
      (fun w hw => absurd hw (hno w)) hc)

/-- **The two sides of a triangle have the same number of closed components without
crossings.** -/
theorem card_loops_eq (h : IsTriangleChange T T' x lo hi p p') :
    Nat.card {j : Fin l // ∀ t, proj (T'.circle j t) ∉ T'.crossings} =
      Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun j => h.forall_notMem_crossings_iff j)

end IsTriangleChange

end TangleB
