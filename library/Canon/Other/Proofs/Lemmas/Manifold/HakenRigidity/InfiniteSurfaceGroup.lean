import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The group of a two-sided surface that is no sphere

A closed connected orientable surface other than the sphere has genus at least one, so its group
maps onto the integers and is infinite. A two-sided surface of an orientable 3-manifold is
orientable, its product with the line being an open piece of the manifold.

## Main results

* `Canon.IsOrientableManifold.infinite_fundamentalGroup`
* `Canon.TwoSidedCut.infinite_fundamentalGroup`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- The group of a closed connected orientable surface that is no sphere is infinite. -/
theorem IsOrientableManifold.infinite_fundamentalGroup {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] (h : IsOrientableManifold 2 X)
    (hint : manifoldInterior 2 X = univ)
    (hsph : IsEmpty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    Infinite (FundamentalGroup X x) := by
  have := h.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, -, hg⟩ := h.exists_surfaceGroup hint
  obtain ⟨e⟩ := hg x
  cases g with
  | zero =>
    refine (hsph.false (nonempty_homeomorph_sphere_of_homTwoCard_eq_one h.1
      (manifoldBoundary_eq_empty_iff.2 hint) ?_).some).elim
    rw [homTwoCard_eq x, Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
      Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ ψ => PresentedGroup.ext fun i => i.1.elim0⟩, inferInstance⟩
  | succ g =>
    obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord (g + 1)
    have : Infinite (Abelianization (PresentedGroup {SurfaceWord.orientableWord (g + 1)})) :=
      Infinite.of_injective (fun v => Additive.toMul (a.symm v))
        (Additive.toMul.injective.comp a.symm.injective)
    have : Infinite (PresentedGroup {SurfaceWord.orientableWord (g + 1)}) :=
      Infinite.of_surjective (Abelianization.of : _ → Abelianization _) fun z =>
        QuotientGroup.mk_surjective z
    exact Infinite.of_injective _ e.symm.injective

/-- A compact two-sided surface in an orientable 3-manifold is orientable. -/
theorem TwoSidedCut.isOrientableManifold_surface {M : Type} [TopologicalSpace M] (C : TwoSidedCut M)
    [Nonempty C.surface] (hor : IsOrientableManifold 3 M)
    (hS : manifoldInterior 2 C.surface = univ) :
    IsOrientableManifold 2 C.surface := by
  have := hor.1.t2Space
  have := hor.1.secondCountable
  exact isOrientableManifold_two_of_prod_real
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hS)
    (hor.of_isOpenEmbedding C.isOpenEmbedding)

/-- The group of a compact connected two-sided surface that is no sphere in an orientable
3-manifold is infinite. -/
theorem TwoSidedCut.infinite_fundamentalGroup {M : Type} [TopologicalSpace M] (C : TwoSidedCut M)
    [ConnectedSpace C.surface] (hor : IsOrientableManifold 3 M)
    (hS : manifoldInterior 2 C.surface = univ)
    (hsph : IsEmpty (C.surface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (s : C.surface) :
    Infinite (FundamentalGroup C.surface s) := by
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  exact (C.isOrientableManifold_surface hor hS).infinite_fundamentalGroup hS hsph s

end Canon

end
