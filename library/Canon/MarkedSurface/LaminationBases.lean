/-
The bangles, bands and bracelets bases of the skein algebra of a marked surface, as one family
`B₀`, `B₁`, `B₂` of sets indexed by the integer laminations.
-/
import Canon.MarkedSurface.Lamination

/-!
# The three lamination bases of a marked surface

An integer lamination `μ` of a marked surface `Σ = (S, M)` labels three elements of the skein
algebra `Sk(Σ)` at `q = 1`: its bangle `Bang(μ)`, its band `Band(μ)` and its bracelet
`Brac(μ)`.  Letting `μ` run over all the integer laminations gives three sets `B₀(Σ)`, `B₁(Σ)`,
`B₂(Σ)`, the bangles, the bands and the bracelets basis.  They are kept here as one family
indexed by `0`, `1`, `2`, all three over the same laminations.

## Main definitions

* `MarkedSurface.laminationElement M i μ`: the bangle, band or bracelet of `μ`, for `i = 0`,
  `1`, `2`.
* `MarkedSurface.laminationBasis M i`: the set `Bᵢ(Σ)` of these elements, over the integer
  laminations of the surface with the set `M` of marked points.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The element of the skein algebra that the weighted collection `μ` of curves labels in the
`i`-th way: its bangle for `i = 0`, its band for `i = 1` and its bracelet for `i = 2`. -/
noncomputable def laminationElement (M : Set S) (i : Fin 3) (μ : Set S →₀ ℕ) : SkeinAlgebra M :=
  ![bangle M μ, band M μ, bracelet M μ] i

/-- The *bangles basis* `B₀(Σ)`, the *bands basis* `B₁(Σ)` and the *bracelets basis* `B₂(Σ)` of
the skein algebra `Sk(Σ)` at `q = 1` of the marked surface `Σ = (S, M)`, as the family
`i ↦ Bᵢ(Σ)` for `i = 0, 1, 2`.  The three sets are indexed by the same integer laminations
`μ = {(a₁, C₁), …, (aₖ, Cₖ)}` of `Σ`, collections of connected irreducible diagrams `Cⱼ`, no two
of them crossing or ambient isotopic, with positive integers `aⱼ`:

* `B₀(Σ)` is the set of the bangles `Bang(μ) = ⟨C₁⟩ ^ a₁ ⋯ ⟨Cₖ⟩ ^ aₖ`;
* `B₁(Σ)` is the set of the bands `Band(μ) = Band_(a₁)(C₁) ⋯ Band_(aₖ)(Cₖ)`;
* `B₂(Σ)` is the set of the bracelets `Brac(μ) = Brac_(a₁)(C₁) ⋯ Brac_(aₖ)(Cₖ)`.

So a member of `B₁(Σ)` or `B₂(Σ)` is the bangle of a lamination in which the `a` parallel copies
of every loop are replaced by the `a`-th band or the `a`-th bracelet of the loop.  The empty
lamination gives the member `1` of each of the three sets.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.5
Convention: `laminationBasis M i` is the image of the set of the weight functions `μ` with `MarkedSurface.IsIntegerLamination M μ` under `MarkedSurface.bangle M`, `MarkedSurface.band M`, `MarkedSurface.bracelet M` for `i = 0, 1, 2`. Two arcs of a lamination may share marked end points, as the sides of a triangle do, and the curves are disjoint elsewhere. That the three sets are bases is a theorem, no part of the notion. -/
def laminationBasis (M : Set S) (i : Fin 3) : Set (SkeinAlgebra M) :=
  laminationElement M i '' {μ | IsIntegerLamination M μ}

end MarkedSurface
