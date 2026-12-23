/-
Pieces of a cut manifold with arbitrary boundary.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold.Orientation.InteriorClass
import Canon.Lemmas.Manifold3.SeifertVolume.ToroidalBoundary
import Canon.Lemmas.Manifold3.ToroidalBoundaryTori
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryCount
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel

/-!
# Pieces with a boundary torus

A piece of a compact manifold cut along incompressible tori has some boundary torus that is
injective on fundamental groups; the rest of its boundary is arbitrary.  If all of it consists of
tori the piece is a toral piece, and so it is when the group of one torus is that of the piece.

## Main results

* `NormalSurfaces.TorusUniqueness.IsBorderedPiece`: such a piece.
* `NormalSurfaces.TorusUniqueness.IsBorderedPiece.isToralPiece`
* `NormalSurfaces.TorusUniqueness.IsBorderedPiece.isToralPiece_of_surjective`
* `NormalSurfaces.TorusUniqueness.IsBorderedPiece.isToralPiece_of_seifertFibration`

This file contains auxiliary lemmas only.
-/

open Set Function Topology

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- A compact, connected, irreducible, orientable 3-manifold with a torus in its boundary that is
injective on fundamental groups. -/
structure IsBorderedPiece (X : Type*) [TopologicalSpace X] : Prop where
  compactSpace : CompactSpace X
  connectedSpace : ConnectedSpace X
  isOrientableManifold : Canon.IsOrientableManifold 3 X
  isIrreducible : Canon.IsIrreducible X
  exists_torus : ∃ j : C(Circle × Circle, X), IsEmbedding j ∧
    (∀ p, j p ∈ Canon.manifoldBoundary 3 X) ∧ ∀ p, Injective (FundamentalGroup.map j p)

/-- The boundary of a bordered piece is not empty. -/
theorem IsBorderedPiece.boundary_nonempty (hX : IsBorderedPiece X) :
    (Canon.manifoldBoundary 3 X).Nonempty :=
  let ⟨j, _, hj, _⟩ := hX.exists_torus
  ⟨j (1, 1), hj _⟩

/-- A bordered piece with only tori in its boundary is a toral piece. -/
theorem IsBorderedPiece.isToralPiece (hX : IsBorderedPiece X)
    (htor : ∀ x ∈ Canon.manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ Circle × Circle)) :
    IsToralPiece X := by
  refine ⟨hX.compactSpace, hX.connectedSpace, hX.isOrientableManifold, hX.isIrreducible,
    hX.boundary_nonempty, htor, ?_⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  obtain ⟨Y, _, _, _, ⟨e⟩⟩ := hX.isIrreducible.exists_halfSpaceModel hX.isOrientableManifold
  have hY := hX.isOrientableManifold.of_homeomorph e
  have := hY.1.t2Space
  have := hY.1.secondCountable
  have := e.compactSpace
  have : ConnectedSpace Y := e.surjective.connectedSpace e.continuous
  have himg := Canon.image_manifoldBoundary (n := 3) e
  obtain ⟨j, -, -, hji⟩ := hX.exists_torus
  have hinj := isPi1Injective_manifoldBoundary (hX.isIrreducible.of_homeomorph e)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := himg.symm.subset hy
      obtain ⟨τ⟩ := htor x hx
      exact ⟨(Homeomorph.setCongr (by rw [e.image_connectedComponentIn hx, himg])).symm.trans
        ((e.image _).symm.trans τ)⟩)
    ((e : C(X, Y)).comp j) fun p => injective_map_comp_homeomorph e j (hji p)
  intro x
  let eB : C(Canon.manifoldBoundary 3 X, Canon.manifoldBoundary 3 Y) :=
    ((e.image _).trans (Homeomorph.setCongr himg) : _ ≃ₜ _)
  have heB : Injective (FundamentalGroup.map eB x) :=
    (Canon.bijective_fundamentalGroup_map_homeomorph _ x).1
  refine Canon.fundamentalGroup_map_injective_of_comp (g := (e : C(X, Y))) ?_
  intro u v h
  refine heB (hinj (eB x) ?_)
  rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
  exact h

/-- A toral piece is a bordered piece. -/
theorem IsToralPiece.isBorderedPiece (hX : IsToralPiece X) : IsBorderedPiece X := by
  refine ⟨hX.compactSpace, hX.connectedSpace, hX.isOrientableManifold, hX.isIrreducible, ?_⟩
  obtain ⟨x, hx⟩ := hX.boundary_nonempty
  obtain ⟨τ⟩ := hX.nonempty_torus x hx
  let i : C(connectedComponentIn (Canon.manifoldBoundary 3 X) x, X) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨i.comp (τ.symm : C(_, _)), IsEmbedding.subtypeVal.comp τ.symm.isEmbedding,
    fun p => connectedComponentIn_subset _ _ (τ.symm p).2, fun p u v h => ?_⟩
  refine (Canon.bijective_fundamentalGroup_map_homeomorph τ.symm p).1
    (hX.isPi1Injective.connectedComponentIn x (τ.symm p) ?_)
  exact ((Canon.fundamentalGroup_map_comp_apply i (τ.symm : C(_, _)) p u).symm.trans h).trans
    (Canon.fundamentalGroup_map_comp_apply i (τ.symm : C(_, _)) p v)

/-- A bordered piece with a boundary torus that carries its fundamental group is a toral piece. -/
theorem IsBorderedPiece.isToralPiece_of_surjective (hX : IsBorderedPiece X)
    {a : Canon.manifoldBoundary 3 X}
    (τ : connectedComponentIn (Canon.manifoldBoundary 3 X) (a : X) ≃ₜ Circle × Circle)
    (hsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) a)) :
    IsToralPiece X :=
  have := hX.compactSpace
  have := hX.connectedSpace
  hX.isToralPiece fun x hx =>
    nonempty_torus_of_surjective hX.isOrientableManifold hX.isIrreducible τ hsurj ⟨x, hx⟩

/-- A bordered piece that is Seifert fibred is a toral piece. -/
theorem IsBorderedPiece.isToralPiece_of_seifertFibration (hX : IsBorderedPiece X)
    (S : Manifold3.SeifertFibration X) : IsToralPiece X := by
  have := hX.compactSpace
  obtain ⟨ht, -, cs, hcs, hor⟩ := S.isOrientableManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) X := cs
  have : IsManifold (modelWithCornersEuclideanHalfSpace 3) 1 X := hcs
  have : T2Space X := ht
  obtain ⟨μ⟩ := Manifold3.nonempty_rOrientation_compl_boundary hor
  have hb := S.hasToroidalBoundary μ
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  exact hX.isToralPiece fun x hx => hbe ▸ hb.nonempty_homeomorph_torus (hbe.symm ▸ hx)

end NormalSurfaces.TorusUniqueness
