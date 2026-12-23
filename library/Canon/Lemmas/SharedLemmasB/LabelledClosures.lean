/-
Closures of braids with and without numbered components.
-/
import Canon.Braid.LabelledClosure

/-!
# Closed braids and labelled closures

A labelled closure of a word records the slots through which its components pass
(`Braid.IsLabelledClosure`).  Without the slots it is a link isotopic to the closed braid of the
word (`Braid.IsClosedBraid`), and the closures of a braid (`Braid.IsClosure`) are the labelled
closures of its words.
-/

open scoped Manifold

namespace SharedLemmasB

open Braid

variable {n m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A link is a labelled closure of a word for some slots exactly when it is isotopic to the closed
braid of the word. -/
theorem exists_isLabelledClosure_iff {w : List (Fin (n - 1) × Bool)} :
    (∃ f, IsLabelledClosure w f L) ↔ ∃ L', IsClosedBraid w L' ∧ L'.IsotopicB L :=
  ⟨fun ⟨f, L', h, hL⟩ => ⟨L', ⟨f, h⟩, hL⟩, fun ⟨L', ⟨f, h⟩, hL⟩ => ⟨f, L', h, hL⟩⟩

/-- The closures of a braid are the labelled closures of the words of the braid. -/
theorem isClosure_iff_exists_isLabelledClosure {β : BraidGroup n} :
    IsClosure β L ↔ ∃ w f, BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsLabelledClosure w f L :=
  ⟨fun ⟨w, L', hw, ⟨f, h⟩, hL⟩ => ⟨w, f, hw, L', h, hL⟩,
    fun ⟨w, f, hw, L', h, hL⟩ => ⟨w, L', hw, ⟨f, h⟩, hL⟩⟩

end SharedLemmasB
