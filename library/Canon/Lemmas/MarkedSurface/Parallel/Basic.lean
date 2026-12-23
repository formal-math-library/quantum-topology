/-
Parallel copies of the curves of a weighted collection on a marked surface.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Data.Finsupp.Defs

/-!
# Parallel copies of curves

The bangle of an integer lamination `μ` on a marked surface is the class of a diagram: `μ C`
parallel copies of each curve `C` of `μ`.  This file fixes what a family of parallel copies is.

* `MarkedSurface.IsCopies M μ P`: the sets `P C i`, for `C` a curve of `μ` and `i : ℕ`, meet
  one another at most in marked points, and each choice of one copy of every curve is reached by
  one isotopy of the marked surface that moves every curve onto its chosen copy.
* `MarkedSurface.copiesDiagram μ P`: the union of the copies `P C i` with `i < μ C`.

Asking for one isotopy for all the curves at once is what makes the lamination recoverable from
the diagram up to an isotopy of the whole collection.
-/

namespace MarkedSurface

variable {S : Type*}

/-- The diagram of parallel copies: `μ C` copies of each curve `C` of `μ`. -/
def copiesDiagram (μ : Set S →₀ ℕ) (P : Set S → ℕ → Set S) : Set S :=
  ⋃ C ∈ μ.support, ⋃ i ∈ Finset.range (μ C), P C i

/-- A point lies on the diagram of parallel copies exactly when it lies on one of the copies
that are counted. -/
theorem mem_copiesDiagram {μ : Set S →₀ ℕ} {P : Set S → ℕ → Set S} {x : S} :
    x ∈ copiesDiagram μ P ↔ ∃ C ∈ μ.support, ∃ i < μ C, x ∈ P C i := by
  simp [copiesDiagram]

variable [TopologicalSpace S]

/-- The family `P` gives *parallel copies* of the curves of the weighted collection `μ`: the
sets `P C i`, for `C` a curve of `μ` and `i : ℕ`, meet one another at most in marked points, and
for every choice `j` of one copy of each curve a single isotopy of the marked surface moves every
curve `C` of `μ` onto its copy `P C (j C)`. -/
structure IsCopies (M : Set S) (μ : Set S →₀ ℕ) (P : Set S → ℕ → Set S) : Prop where
  /-- One isotopy moves each curve onto a chosen copy of it. -/
  slide : ∀ j : Set S → ℕ, ∃ h : unitInterval → S ≃ₜ S,
    Continuous (fun x : unitInterval × S => h x.1 x.2) ∧ h 0 = Homeomorph.refl S ∧
      (∀ t, ∀ x ∈ M, h t x = x) ∧ ∀ C ∈ μ.support, h 1 '' C = P C (j C)
  /-- Different copies meet at most in marked points. -/
  inter_subset : ∀ C ∈ μ.support, ∀ C' ∈ μ.support, ∀ i i' : ℕ, (C ≠ C' ∨ i ≠ i') →
    P C i ∩ P C' i' ⊆ M

/-- Each copy of a curve is ambient isotopic to the curve. -/
theorem IsCopies.ambientIsotopic {M : Set S} {μ : Set S →₀ ℕ} {P : Set S → ℕ → Set S}
    (hP : IsCopies M μ P) {C : Set S} (hC : C ∈ μ.support) (i : ℕ) :
    AmbientIsotopic M C (P C i) := by
  obtain ⟨h, hc, h0, hM, h1⟩ := hP.slide fun _ => i
  exact ⟨h, hc, h0, hM, h1 C hC⟩

end MarkedSurface
