/-
The pieces of an orientable manifold cut along a surface are orientable manifolds.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeAtlas
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Topology.ThreeManifold.Moise.Proofs

/-!
# The pieces of an orientable manifold are orientable

A piece beside a band about a surface is a manifold with boundary, which carries a smooth
structure.  Its interior is open in the manifold, so it is orientable, and so is the piece.

## Main results

* `NormalSurfaces.TorusUniqueness.manifold3IsOrientable_piece`
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} {c : ↥S × ℝ → M}

/-- A piece of an orientable manifold beside a band about a surface has an orientable `C¹`
structure. -/
theorem manifold3IsOrientable_piece (hS : IsCompact S) (hc : IsOpenEmbedding c) {x : M}
    (hx : x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hsurf : Canon.manifoldInterior 2 S = univ)
    (hM : Manifold3.IsOrientableManifold M) :
    Manifold3.IsOrientableManifold
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  set N := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x
  obtain ⟨ι, hι, hιv⟩ : ∃ ι : OpenPartialHomeomorph ↥N M,
      ι.source = Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1})ᶜ ∧ ∀ y, ι y = y :=
    exists_partialHomeomorph_piece hS hc hx
  have hN := TopManifold.IsTopologicalManifold.ofOther
    (isTopologicalManifoldWithBoundary_piece hS hc hx hsurf)
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hN
  let := cs
  have : IsManifold (𝓡∂ 3) 1 ↥N := IsManifold.of_le (n := ∞) (by simp)
  let U : Opens ↥N := ⟨Canon.manifoldInterior 3 ↥N, Canon.isOpen_manifoldInterior⟩
  -- the interior is open in the manifold
  have hsub : (U : Set ↥N) ⊆ ι.source := fun y hy => by
    rw [hι]
    exact fun hye => mem_manifoldBoundary_piece_of_mem_ends hc hye hy
  have hopen : IsOpen (Subtype.val '' (U : Set ↥N)) := by
    rw [show (Subtype.val : ↥N → M) = ⇑ι from funext fun y => (hιv y).symm]
    exact ι.isOpen_image_of_subset_source U.2 hsub
  have hU : Manifold3.IsOrientableManifold ↥U :=
    (hM.of_isOpen hopen).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (U : Set ↥N)).symm
  refine Manifold3.IsOrientableManifold.of_isOrientable
    (TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem (fun z hz => ?_) hU.isOrientable)
  show z ∈ Canon.manifoldInterior 3 ↥N
  rw [TopManifold.other_manifoldInterior_eq_modelInterior]
  exact hz

end NormalSurfaces.TorusUniqueness
