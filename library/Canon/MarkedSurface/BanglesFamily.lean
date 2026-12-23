/-
The bangles of the integer laminations of a marked surface, as a family indexed by the
laminations.
-/
import Canon.MarkedSurface.Lamination

/-!
# The bangles family of a marked surface

Every integer lamination `μ` of a marked surface `Σ = (S, M)` has a bangle `Bang(μ)` in the
skein algebra `Sk(Σ)` at `q = 1`: the product of the classes of its curves, each raised to its
weight.  Letting `μ` run over all the integer laminations gives the bangles family `B₀(Σ)`.

## Main definitions

* `MarkedSurface.banglesFamily M`: the family of the bangles of the integer laminations of the
  surface with the set `M` of marked points.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The *bangles family* `B₀(Σ)` of the marked surface `Σ = (S, M)`: the family of elements of
the skein algebra `Sk(Σ)` at `q = 1` whose index runs over the integer laminations
`μ = {(a₁, C₁), …, (aₖ, Cₖ)}` of `Σ` and whose member at `μ` is the bangle of `μ`,
`Bang(μ) = ⟨C₁⟩ ^ a₁ ⋯ ⟨Cₖ⟩ ^ aₖ`, the product of the powers `⟨Cᵢ⟩ ^ aᵢ` of the classes of the
curves of `μ`.  The member at the empty lamination is `1`.

The index is the lamination itself, a collection of curves on `S`, and not its isotopy class:
two different laminations may have the same bangle.  Nothing is said about the family being a
basis.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.5
Convention: an integer lamination is a finitely supported weight function `μ` on the subsets of the surface with `IsIntegerLamination M μ`, and the family is a function on the subtype of these, with values `MarkedSurface.bangle M μ`. -/
noncomputable def banglesFamily (M : Set S) :
    {μ : Set S →₀ ℕ // IsIntegerLamination M μ} → SkeinAlgebra M :=
  fun μ => bangle M μ

end MarkedSurface
