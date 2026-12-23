/-
The boundary of a disjoint union of two manifolds whose boundaries are covered by four collars.
-/
import Canon.Lemmas.Manifold.SumCollar

/-!
# The boundary of a disjoint union, with four collars

If the boundary of `A` is the union of the images of four maps `fᵢ : P × Mᵢ → A` over a set `s`
of the common factor `P`, and the boundary of `B` is the union of the images of four maps
`gᵢ : P × Mᵢ' → B` over `s`, then the boundary of `A ⊕ B` is the union of the images of the
four disjoint unions `Manifold.sumCollar fᵢ gᵢ` over `s`.  This is the companion of
`Manifold.boundary_sum_eq` for manifolds with corners which have four faces.
-/

open scoped Manifold
open Set

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {K : ModelWithCorners 𝕜 E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {P M₁ M₁' M₂ M₂' M₃ M₃' M₄ M₄' : Type*}
  {f₁ : P × M₁ → A} {g₁ : P × M₁' → B} {f₂ : P × M₂ → A} {g₂ : P × M₂' → B}
  {f₃ : P × M₃ → A} {g₃ : P × M₃' → B} {f₄ : P × M₄ → A} {g₄ : P × M₄' → B}

/-- If the boundary of `A` is the union of the images under four maps of the points over a set
`s`, and likewise the boundary of `B`, then the boundary of `A ⊕ B` is the union of the images
under the four disjoint unions of these maps of the points over `s`. -/
theorem boundary_sum_eq_union_four {s : Set P}
    (hA : K.boundary A = (f₁ '' {q | q.1 ∈ s} ∪ f₂ '' {q | q.1 ∈ s}) ∪
      (f₃ '' {q | q.1 ∈ s} ∪ f₄ '' {q | q.1 ∈ s}))
    (hB : K.boundary B = (g₁ '' {q | q.1 ∈ s} ∪ g₂ '' {q | q.1 ∈ s}) ∪
      (g₃ '' {q | q.1 ∈ s} ∪ g₄ '' {q | q.1 ∈ s})) :
    K.boundary (A ⊕ B) =
      (sumCollar f₁ g₁ '' {q | q.1 ∈ s} ∪ sumCollar f₂ g₂ '' {q | q.1 ∈ s}) ∪
        (sumCollar f₃ g₃ '' {q | q.1 ∈ s} ∪ sumCollar f₄ g₄ '' {q | q.1 ∈ s}) := by
  rw [ModelWithCorners.boundary_disjointUnion, hA, hB, image_sumCollar, image_sumCollar,
    image_sumCollar, image_sumCollar]
  simp only [Set.image_union]
  ac_rfl

end Manifold
