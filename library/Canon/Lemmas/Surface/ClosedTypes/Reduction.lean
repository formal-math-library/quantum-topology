/-
Every gluing of boundary circles is a closed orientable surface or a sphere with crosscaps.
-/
import Canon.Lemmas.Surface.ClosedTypes.CrosscapSlide
import Canon.Lemmas.Surface.ClosedTypes.Replace
import Canon.Lemmas.Surface.ClosedTypes.SmallGluings

/-!
# Reduction of glued surfaces

A tube is a handle or two crosscaps, and in the presence of a crosscap a handle is two crosscaps
(Dyck).  So a gluing of a compact orientable surface along boundary circles is a closed orientable
surface or a sphere with crosscaps.

* `Surface.IsClosedGluing.three_folds_of_handle_fold`: Dyck's theorem.
* `Surface.IsClosedGluing.exists_isOfType_or_folds`: the reduction.
-/

open Topology

namespace Surface

/-- A torus with a crosscap is a sphere with a crosscap and a tube. -/
theorem IsClosedGluing.tube_fold_of_handle_fold {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : IsClosedGluing Y 1 1 0) : IsClosedGluing Y 0 1 1 :=
  IsClosedGluing.replace (g₀ := 1) (a₀ := 0) (b₀ := 0) (g₀' := 0) (a₀' := 0) (b₀' := 1)
    (g₁ := 0) (a₁ := 1) (b₁ := 0) (fun _ _ _ _ h => h.tube_of_handle) hY

/-- Three crosscaps are a crosscap and a tube. -/
theorem IsClosedGluing.tube_fold_of_three_folds {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : IsClosedGluing Y 0 3 0) : IsClosedGluing Y 0 1 1 :=
  IsClosedGluing.replace (g₀ := 0) (a₀ := 2) (b₀ := 0) (g₀' := 0) (a₀' := 0) (b₀' := 1)
    (g₁ := 0) (a₁ := 1) (b₁ := 0) (fun _ _ _ _ h => h.tube_of_two_folds) hY

/-- **Dyck's theorem.**  A torus with a crosscap is a sphere with three crosscaps. -/
theorem IsClosedGluing.three_folds_of_handle_fold {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : IsClosedGluing Y 1 1 0) : IsClosedGluing Y 0 3 0 := by
  obtain ⟨Z, _, _, _, hZ⟩ := exists_isClosedGluing 0 3
  obtain ⟨e⟩ := hZ.tube_fold_of_three_folds.nonempty_homeomorph_slide hY.tube_fold_of_handle_fold
  exact hZ.of_homeomorph e

/-- The tubes of a gluing become handles or pairs of crosscaps. -/
theorem IsClosedGluing.exists_no_tubes {X : Type*} [TopologicalSpace X] [T2Space X] :
    ∀ {b g a : ℕ}, IsClosedGluing X g a b → ∃ g' a', IsClosedGluing X g' a' 0
  | 0, g, a, h => ⟨g, a, h⟩
  | b + 1, g, a, h => by
    have h' : IsClosedGluing X (0 + g) (0 + a) (1 + b) := by
      rwa [zero_add, zero_add, add_comm 1 b]
    obtain ⟨g₀, a₀, b₀, rfl, h₀⟩ := h'.exists_replace (Q := fun _ _ b => b = 0) fun Y _ _ _ hY =>
      (exists_torus_or_two_folds hY).elim (fun hT => ⟨1, 0, 0, rfl, hT⟩)
        fun hK => ⟨0, 2, 0, rfl, hK⟩
    rw [zero_add] at h₀
    exact IsClosedGluing.exists_no_tubes h₀

/-- Next to a crosscap every handle becomes two crosscaps. -/
theorem IsClosedGluing.folds_of_fold {X : Type*} [TopologicalSpace X] [T2Space X] :
    ∀ {g a : ℕ}, IsClosedGluing X g (a + 1) 0 → IsClosedGluing X 0 (2 * g + (a + 1)) 0
  | 0, a, h => by rwa [mul_zero, zero_add]
  | g + 1, a, h => by
    have h' : IsClosedGluing X (1 + g) (1 + a) (0 + 0) := by
      rwa [add_comm 1 g, add_comm 1 a]
    have h₁ := h'.replace (g₀' := 0) (a₀' := 3) (b₀' := 0)
      fun Y _ _ _ hY => hY.three_folds_of_handle_fold
    rw [zero_add, show 3 + a = a + 2 + 1 by ring] at h₁
    have h₂ := IsClosedGluing.folds_of_fold (g := g) (a := a + 2) h₁
    rwa [show 2 * g + (a + 2 + 1) = 2 * (g + 1) + (a + 1) by ring] at h₂

/-- **Reduction.**  A surface with all boundary circles glued is a closed orientable surface or
a sphere with crosscaps. -/
theorem IsClosedGluing.exists_isOfType_or_folds {X : Type*} [TopologicalSpace X] [T2Space X]
    {g a b : ℕ} (h : IsClosedGluing X g a b) :
    (∃ g', IsOfType X g' 0 0) ∨ ∃ k, 0 < k ∧ IsClosedGluing X 0 k 0 := by
  obtain ⟨g', a', h'⟩ := h.exists_no_tubes
  rcases a' with - | a'
  · exact Or.inl ⟨g', h'.isOfType⟩
  · exact Or.inr ⟨_, Nat.succ_pos _, h'.folds_of_fold⟩

end Surface
