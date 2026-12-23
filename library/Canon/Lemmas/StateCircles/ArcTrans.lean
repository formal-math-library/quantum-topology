/-
Diagrams inside diagrams, twice.
-/
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Image

/-!
# The arcs of a diagram inside a diagram inside a diagram

When every arc of a second system of arcs is a path of the first that follows a pairing, and
every arc of a third is such a path of the second, the arcs of the third are such paths of the
first (`StateCircles.exists_iterate_trans`).
-/

namespace StateCircles

/-- **Composition of first returns.** -/
theorem exists_iterate_trans {H H₁ H₂ : Type*} {α π : H → H} {α₁ π₁ : H₁ → H₁} {α₂ : H₂ → H₂}
    {φ : H₁ → H} (hφ : Function.Injective φ) {ψ : H₂ → H₁}
    (hφπ : ∀ z, φ (π₁ z) = π (φ z))
    (h₁ : ∀ y, ∃ n : ℕ, φ (α₁ y) = α ((fun z => π (α z))^[n] (φ y)) ∧
      ∀ i < n, α ((fun z => π (α z))^[i] (φ y)) ∉ Set.range φ)
    (h₂ : ∀ x, ∃ n : ℕ, ψ (α₂ x) = α₁ ((fun z => π₁ (α₁ z))^[n] (ψ x)) ∧
      ∀ i < n, α₁ ((fun z => π₁ (α₁ z))^[i] (ψ x)) ∉ Set.range ψ) (x : H₂) :
    ∃ n : ℕ, φ (ψ (α₂ x)) = α ((fun z => π (α z))^[n] (φ (ψ x))) ∧
      ∀ i < n, α ((fun z => π (α z))^[i] (φ (ψ x))) ∉ Set.range (φ ∘ ψ) := by
  have key : ∀ m y, (∀ i < m, α₁ ((fun z => π₁ (α₁ z))^[i] y) ∉ Set.range ψ) →
      ∃ N : ℕ, φ (α₁ ((fun z => π₁ (α₁ z))^[m] y)) = α ((fun z => π (α z))^[N] (φ y)) ∧
        ∀ i < N, α ((fun z => π (α z))^[i] (φ y)) ∉ Set.range (φ ∘ ψ) := by
    intro m
    induction m with
    | zero =>
      intro y _
      obtain ⟨n, e, h⟩ := h₁ y
      exact ⟨n, e, fun i hi hr => h i hi (Set.range_comp_subset_range ψ φ hr)⟩
    | succ m ih =>
      intro y hy
      obtain ⟨n, e, h⟩ := h₁ y
      have hstep : (fun z => π (α z))^[n + 1] (φ y) = φ (π₁ (α₁ y)) := by
        rw [Function.iterate_succ_apply', hφπ, e]
      obtain ⟨N, eN, hN⟩ := ih (π₁ (α₁ y)) fun i hi => hy (i + 1) (by omega)
      refine ⟨N + (n + 1), ?_, fun i hi => ?_⟩
      · rw [Function.iterate_succ_apply, eN, Function.iterate_add_apply _ N, hstep]
      rcases Nat.lt_trichotomy i n with hin | rfl | hin
      · exact fun hr => h i hin (Set.range_comp_subset_range ψ φ hr)
      · rintro ⟨u, hu⟩
        exact hy 0 (Nat.succ_pos m) ⟨u, hφ (hu.trans e.symm)⟩
      · have e' : i = i - (n + 1) + (n + 1) := by omega
        rw [e', Function.iterate_add_apply, hstep]
        exact hN _ (by omega)
  obtain ⟨m, e, hm⟩ := h₂ x
  obtain ⟨N, eN, hN⟩ := key m (ψ x) hm
  exact ⟨N, e ▸ eN, hN⟩

end StateCircles
