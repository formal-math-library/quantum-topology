/-
Additivity of the simplicial volume with small boundary along the empty family of tori.
-/
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Manifold3.CutAlong
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Orientation
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# No torus

A connected manifold cut along the empty set is itself, so the sum over the pieces is the volume
of the manifold.

## Main results

* `Manifold3.Additivity.smallBoundaryVolume_eq_tsum_of_empty`: the equation.
-/

open Set Topology TopManifold

noncomputable section

universe u

namespace Manifold3.Additivity

/-- **The equation without tori.** -/
theorem smallBoundaryVolume_eq_tsum_of_empty {n : ℕ} {M : Type u} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : IsTopologicalManifold (n + 1) M) {N : Set M}
    (hN : IsCutAlong (∅ : Set M) N)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) ↥(P : Set M))ᶜ) :
    smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) := by
  obtain ⟨c, -, -, -, hNdef⟩ := hN
  obtain rfl : N = univ := by
    rw [hNdef, compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
    exact fun p => p.1.2.elim
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let P₀ : {P : Set M | ∃ x ∈ (univ : Set M), P = connectedComponentIn univ x} :=
    ⟨univ, x₀, mem_univ _, by rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩
  rw [tsum_eq_single P₀ fun P hP => absurd (Subtype.ext (by
    obtain ⟨x, -, hx⟩ := P.2
    rw [hx, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ])) hP]
  have : CompactSpace ↥(P₀ : Set M) := (Homeomorph.Set.univ M).symm.compactSpace
  exact smallBoundaryVolume_congr hM (Homeomorph.Set.univ M).symm
    (hM.of_isOpenEmbedding (Homeomorph.Set.univ M).isOpenEmbedding) μ (ν P₀)

end Manifold3.Additivity
