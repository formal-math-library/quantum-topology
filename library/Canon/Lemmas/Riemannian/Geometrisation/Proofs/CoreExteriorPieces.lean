/-
The pieces of a manifold bounded by one torus whose simplicial volume vanishes.
-/
import Canon.Bridge.Proofs.Knot.HyperbolisationPiece
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.HyperbolicPieceVanishing
import Canon.Manifold3.GromovNorm.Proofs.Tori.Pieces
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut

/-!
# Graph manifolds from vanishing simplicial volume

Let `M` be a compact, connected, orientable, irreducible 3-manifold bounded by one incompressible
torus, cut along a torus decomposition.  Each piece is a toral piece that is Seifert fibred or
atoroidal, so, given hyperbolisation of atoroidal pieces, it is Seifert fibred or hyperbolic of
finite volume.  If the simplicial volume of `M` is zero and bounds the volumes with small boundary
of the pieces, the last kind does not occur: `M` is a graph manifold.  This applies to the exterior
of an essential core in a collapsed manifold.

## Main results

* `Manifold3.exists_toralPiece_of_torus_boundary`: the pieces.
* `Manifold3.nonempty_seifertFibration_of_simplicialVolume_eq_zero`: they are Seifert fibred.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (hbd : Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Circle × Circle))
  (hinj : IsPi1Injective (TopManifold.boundary 3 M))
  {𝒯 : Set (Set M)} {N : Set M} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
  (hN : IsCutAlong (⋃₀ 𝒯) N)

include hor hirr hbd hinj h hN in
/-- **The pieces.**  In a manifold bounded by one incompressible torus each piece of a torus
decomposition is an orientable toral piece that is Seifert fibred or atoroidal. -/
theorem exists_toralPiece_of_torus_boundary {x : M} (hx : x ∈ N) :
    IsToralPiece ↥(connectedComponentIn N x) ∧
      IsOrientableManifold ↥(connectedComponentIn N x) ∧
      (Nonempty (SeifertFibration ↥(connectedComponentIn N x)) ∨
        IsAtoroidal ↥(connectedComponentIn N x)) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · have hall : ∀ {X : Set M}, IsCutAlong (⋃₀ (∅ : Set (Set M))) X → X = univ := by
      rintro X ⟨c, -, -, -, rfl⟩
      rw [compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro ⟨⟨z, hz⟩, t⟩
      simp at hz
    obtain rfl := hall hN
    have hcomp : connectedComponentIn (univ : Set M) x = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e : ↥(connectedComponentIn (univ : Set M) x) ≃ₜ M :=
      (Homeomorph.setCongr hcomp).trans (Homeomorph.Set.univ _)
    have hoM : IsOrientableManifold M :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, hor⟩
    refine ⟨TorusTheorem.isToralPiece_of_homeomorph
      (NormalSurfaces.TorusUniqueness.isToralPiece_of_torus_boundary hor hirr hbd hinj) e.symm,
      hoM.of_homeomorph e.symm, ?_⟩
    obtain ⟨-, -, -, X, hX, hXk⟩ := h
    obtain rfl := hall hX
    exact hXk x trivial
  · have hcomp : ∀ y ∈ (𝓡∂ 3).boundary M,
        Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) y) ≃ₜ Circle × Circle) := by
      intro y hy
      rw [← TopManifold.boundary_eq_modelBoundary] at hy ⊢
      obtain ⟨φ⟩ := hbd
      have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      have := φ.symm.surjective.connectedSpace φ.symm.continuous
      rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hy]
      exact ⟨φ⟩
    obtain ⟨c, hc, h0, -, rfl⟩ := hN
    have hfin := NormalSurfaces.TorusFamily.finite h
    have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
    have hinc := fun S (hS : S ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hS
    have hint : range c ⊆ (𝓡∂ 3).interior M := range_subset_iff.2 fun p => by
      rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
      exact fun hp => hp (NormalSurfaces.TorusUniqueness.collar_mem_interior hfin hd hinc hc p)
    obtain ⟨hP, hk⟩ :=
      NormalSurfaces.TorusUniqueness.piece_of_collar hor hirr hcomp h hne hc h0 hint hx
    exact ⟨hP, NormalSurfaces.TorusUniqueness.manifold3IsOrientable_piece_tori hor hfin hd hinc
      hc hx, hk⟩

include hor hirr hbd hinj h hN in
/-- **Only graph pieces.**  If the simplicial volume of a manifold bounded by one incompressible
torus vanishes and bounds the volumes with small boundary of the pieces of a torus decomposition,
then, given hyperbolisation of atoroidal pieces, every piece is Seifert fibred. -/
theorem nonempty_seifertFibration_of_simplicialVolume_eq_zero
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ)
    (hμ : simplicialVolume μ = 0)
    (hle : ∀ ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
        ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ,
      ∑' P, smallBoundaryVolume (ν P) ≤ ENNReal.ofReal (simplicialVolume μ))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → IsOrientableManifold P →
      IsAtoroidal P → Nonempty (SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    {x : M} (hx : x ∈ N) :
    Nonempty (SeifertFibration ↥(connectedComponentIn N x)) := by
  obtain ⟨hX, hoP, hS | ha⟩ := exists_toralPiece_of_torus_boundary hor hirr hbd hinj h hN hx
  · exact hS
  refine (hhyp _ hX hoP ha).resolve_right fun hH => ?_
  obtain ⟨φ⟩ := hbd
  obtain ⟨-, hpieces⟩ := GromovThurston.cutPieces_of_isTorusDecomposition
    ⟨1, ⟨φ.trans (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).symm⟩⟩ h hN μ
  have := (hpieces _ ⟨x, hx, rfl⟩).1
  have : ConnectedSpace ↥(connectedComponentIn N x) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  exact not_exists_completeStructure_of_simplicialVolume_eq_zero μ hμ
    (fun P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} =>
      (hpieces _ P.2).2.2.2.some) (hle _)
    ⟨connectedComponentIn N x, x, hx, rfl⟩ (hpieces _ ⟨x, hx, rfl⟩).2.1 hH

end Manifold3
