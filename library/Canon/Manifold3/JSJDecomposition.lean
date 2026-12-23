/-
The JSJ decomposition of a 3-manifold along tori.
-/
import Canon.Manifold3.GeometricDecomposition

/-!
# The JSJ decomposition

A compact, orientable, irreducible 3-manifold whose boundary is empty or consists of tori can be
cut along finitely many disjoint incompressible tori into Seifert fibred pieces and hyperbolic
pieces. A family of such tori with nothing superfluous in it is unique up to isotopy
(Jaco-Shalen, Johannson): it is the family of JSJ tori, and it cuts the manifold into its JSJ
pieces.

## Main definition

* `Manifold3.IsJSJDecomposition 𝒯`: the family `𝒯` of tori is a JSJ decomposition of `M`: it is
  a geometric decomposition of `M`, and no proper subfamily of it is one.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The family `𝒯` of subsets of `M` is a **JSJ decomposition** of `M`, also called a
Jaco-Shalen-Johannson decomposition or torus decomposition: `𝒯` is a geometric decomposition of
`M`, that is, a finite family of pairwise disjoint two-sided incompressible tori such that every
connected component of the complement of the tori is Seifert fibred or hyperbolic, and no proper
subfamily of `𝒯` is a geometric decomposition of `M`.

In a compact, orientable, irreducible 3-manifold whose boundary is empty or consists of tori this is
the source's notion, with its compact pieces: `Manifold3.isJSJDecomposition_iff_compactPieces`
proves that `𝒯` is a JSJ decomposition exactly when it is minimal among the finite families of
disjoint incompressible tori for which every component of `M` less an open tubular neighbourhood of
the tori is Seifert fibred or has an interior with a complete hyperbolic structure of finite volume.
There such a family exists and any two are isotopic, which are theorems and no part of the notion.
The empty family is the JSJ decomposition of a manifold that is Seifert fibred or hyperbolic.

See more: standard textbooks
Convention: pieces are the components of the complement of the tori, the interiors of the source's compact pieces; the tori are two-sided; stated for every space M, the source taking M compact, orientable, irreducible with boundary empty or tori: in a compact M with a boundary component that is not a torus a hyperbolic piece may have infinite volume.
-/
def IsJSJDecomposition (𝒯 : Set (Set M)) : Prop :=
  IsGeometricDecomposition 𝒯 ∧ ∀ 𝒮 ⊂ 𝒯, ¬ IsGeometricDecomposition 𝒮

end Manifold3
