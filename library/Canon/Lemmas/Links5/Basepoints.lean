/-
Basepoints of pointed Heegaard diagrams: the components that they pick out, and their number.
-/
import Canon.FloerAnalysis.Diagram

/-!
# Basepoints of pointed Heegaard diagrams

Each component of the surface of a pointed diagram without the circles of one family holds one
basepoint.  So a point of the surface determines the basepoint in its component, and maps that carry
the basepoints of one diagram to those of another one show that their numbers agree.

## Main results

* `Published5.lower_unique`, `Published5.upper_unique`: two basepoints whose components have a
  common point are equal.
* `Published5.range_eq_iUnion`: a family of labelled points, sorted by the labels.
* `Published5.card_eq_of_image`: two families of labelled points that correspond to each other label
  by label have the same number of points.
-/

open Set FloerAnalysis

namespace Published5

variable {D : PointedDiagram} {i j : Fin D.k} {q : D.Surface}

/-- Two basepoints whose components without the upper circles have a common point are equal. -/
theorem upper_unique (hi : q ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.w i))
    (hj : q ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.w j)) : i = j := by
  have hw : ∀ m, D.w m ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.w m) := fun m =>
    mem_connectedComponentIn fun h => D.w_notMem m (Or.inr h)
  refine (D.upper_component (D.w i) fun h => D.w_notMem i (Or.inr h)).unique (hw i) ?_
  rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
  exact hw j

/-- Two basepoints whose components without the lower circles have a common point are equal. -/
theorem lower_unique (hi : q ∈ connectedComponentIn (⋃ j, range (D.lower j))ᶜ (D.w i))
    (hj : q ∈ connectedComponentIn (⋃ j, range (D.lower j))ᶜ (D.w j)) : i = j := by
  have hw : ∀ m, D.w m ∈ connectedComponentIn (⋃ j, range (D.lower j))ᶜ (D.w m) := fun m =>
    mem_connectedComponentIn fun h => D.w_notMem m (Or.inl h)
  refine (D.lower_component (D.w i) fun h => D.w_notMem i (Or.inl h)).unique (hw i) ?_
  rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
  exact hw j

/-- A family of points with labels, sorted by the labels. -/
theorem range_eq_iUnion {ι κ X : Type*} (x : ι → X) (q : ι → κ) :
    range x = ⋃ c, x '' {i | q i = c} := by
  rw [← image_iUnion, ← image_univ]
  exact congrArg _ (eq_univ_of_forall fun i => mem_iUnion.2 ⟨q i, rfl⟩).symm

/-- Two families of different points with labels, which correspond to each other under a map label
by label, have the same number of points. -/
theorem card_eq_of_image {κ X X' : Type*} {k k' : ℕ} {x : Fin k → X} {x' : Fin k' → X'}
    {f : X → X'} {q : Fin k → κ} {q' : Fin k' → κ} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hf : InjOn f (range x))
    (h : ∀ c, f '' (x '' {i | q i = c}) = x' '' {j | q' j = c ∧ j ∉ (∅ : Set (Fin k'))}) :
    k = k' := by
  simp only [mem_empty_iff_false, not_false_eq_true, and_true] at h
  have h1 : f '' range x = range x' := by
    rw [range_eq_iUnion x q, range_eq_iUnion x' q', image_iUnion]
    exact iUnion_congr h
  have h2 := congrArg ncard h1
  rwa [hf.ncard_image, ncard_range_of_injective hx, ncard_range_of_injective hx', Nat.card_fin,
    Nat.card_fin] at h2

end Published5
