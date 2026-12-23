import Canon.Other.Proofs.Manifold.Hyperbolic.CuspTruncation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.HeightChange

/-!
# The cusps of a truncated hyperbolic manifold as products

What is used of horoball neighbourhoods of the cusps: each is a torus times a half-line of
heights, embedded a little below the height of truncation too.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

variable {ι M : Type*} [TopologicalSpace M] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The maps `E i` of `Torus × (η i, ∞)` are the cusps of `H³/Γ` above height `η i`, in the
coordinates of `g i`, `a i` and `b i`; together they are an open embedding, their part above
`h i` is what a truncation deletes, and its tori are those at height `h i`. -/
structure IsCuspEnds (g : ι → SL(2, ℂ)) (h : ι → ℝ) (a b : ι → ℂ)
    (j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (e : ι → Torus → M) (η : ι → ℝ)
    (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3) : Prop where
  eta_pos : ∀ i, 0 < η i
  eta_lt : ∀ i, η i < h i
  apply_eq : ∀ i (s t : ℝ) (p : UpperHalfSpace3), η i < p.height → p.base = s * a i + t * b i →
    E i ((Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)), p.height) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (g i • p)
  isOpenEmbedding : IsOpenEmbedding fun x : EndDomain Torus η => E x.1 x.2.1
  range_eq : range j = (⋃ i, E i '' {p | h i < p.2})ᶜ
  apply_torus : ∀ i x, j (e i x) = E i (x, h i)
  isClosed_image : ∀ i c, η i < c → IsClosed (E i '' {p | c ≤ p.2})

end Canon

end
