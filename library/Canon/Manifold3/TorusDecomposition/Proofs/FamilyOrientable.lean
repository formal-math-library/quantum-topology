/-
The pieces of a manifold cut along tori have orientable `C¹` structures.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Collar
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOrientable

/-!
# Orientable pieces

A finite family of disjoint incompressible tori is a surface without boundary, so the pieces of an
orientable manifold cut along it are orientable 3-manifolds.

## Main results

* `NormalSurfaces.TorusUniqueness.manifoldInterior_sUnion_tori`
* `NormalSurfaces.TorusUniqueness.manifold3IsOrientable_piece_tori`
-/

noncomputable section

open Set Topology Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {𝒰 : Set (Set M)}

omit [SecondCountableTopology M] in
/-- A finite family of disjoint incompressible tori is a surface without boundary. -/
theorem manifoldInterior_sUnion_tori (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F) :
    Canon.manifoldInterior 2 ↥(⋃₀ 𝒰) = univ := by
  refine eq_univ_of_forall fun ⟨y, T, hT, hyT⟩ => ?_
  have hopen := TorusFamily.isOpenEmbedding_inclusion hfin hd hinc hT
  have : Nonempty T := ⟨⟨y, hyT⟩⟩
  exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 2)
    (hopen.toOpenPartialHomeomorph _) (x := ⟨y, hyT⟩) (by simp)).1
    (TorusFamily.manifoldInterior_eq_univ_of_isIncompressibleTorus (hinc T hT) ▸ mem_univ _)

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- The pieces of an orientable manifold cut along disjoint incompressible tori are orientable
manifolds. -/
theorem manifold3IsOrientable_piece_tori (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒰, IsIncompressibleTorus (𝓡∂ 3) F) {c : ↥(⋃₀ 𝒰) × ℝ → M}
    (hc : IsOpenEmbedding c) {x : M} (hx : x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    Manifold3.IsOrientableManifold
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact manifold3IsOrientable_piece
    (hfin.isCompact_sUnion fun F hF => TorusFamily.isCompact (hinc F hF)) hc hx
    (manifoldInterior_sUnion_tori hfin hd hinc) (.of_isOrientable hM)

end NormalSurfaces.TorusUniqueness

end
