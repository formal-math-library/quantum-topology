/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteGauge.TopologicalGaugeAction
import Canon.FloerAnalysis.Naturality.Based
import Canon.Manifold.Orientation.ModelChange

/-!
# Two kinds of based 3-manifolds

A `FloerAnalysis.BasedThreeManifold` is a closed connected oriented 3-manifold with a point.  A
`FiniteGauge.BasedThreeManifold` is a compact oriented 3-manifold, possibly with boundary, with a
point in each component and some choices at the boundary.  The first are the connected ones without
boundary among the second, up to diffeomorphisms that preserve orientation and carry base point to
base point.

## Main results

* `SharedLemmasB.BasedThreeManifolds.exists_of_closed`: every manifold of the first kind is one of
  the second.
* `SharedLemmasB.BasedThreeManifolds.exists_closed_iff`: a manifold of the second kind is one of the
  first exactly when it is connected and has no boundary.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.BasedThreeManifolds

/-- The closed connected manifold `X` with its point is the compact manifold `D` with its points:
an orientation-preserving diffeomorphism carries the point of `X` to the base point of each
component of `D`. -/
def IsSame (X : FloerAnalysis.BasedThreeManifold) (D : FiniteGauge.BasedThreeManifold) : Prop :=
  ∃ Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ D.carrier,
    X.orientation.Preserves D.orientation Φ ∧ ∀ c, D.base c = Φ X.basepoint

/-- **Every closed connected based 3-manifold is a compact based 3-manifold.** -/
theorem exists_of_closed (X : FloerAnalysis.BasedThreeManifold) :
    ∃ D : FiniteGauge.BasedThreeManifold, IsSame X D := by
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 X.carrier ∞
  have hT : T2Space (Manifold.OverHalfSpace 3 X.carrier) :=
    Φ.toHomeomorph.symm.isEmbedding.t2Space
  have hK : CompactSpace (Manifold.OverHalfSpace 3 X.carrier) := Φ.toHomeomorph.compactSpace
  have hC : ConnectedSpace (Manifold.OverHalfSpace 3 X.carrier) :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  have hB : IsEmpty (ConnectedComponents
      ((𝓡∂ 3).boundary (Manifold.OverHalfSpace 3 X.carrier))) := Quot.instIsEmpty
  exact ⟨{
    carrier := Manifold.OverHalfSpace 3 X.carrier
    orientation := Manifold.OverHalfSpace.orientation 3 X.orientation
    base := fun _ => Φ X.basepoint
    mk_base := fun c => Subsingleton.elim _ _
    boundaryPoint := fun j => isEmptyElim j
    mk_boundaryPoint := fun j => isEmptyElim j
    boundaryPath := fun j => isEmptyElim j }, Φ,
    Manifold.ModelChange.preserves_equiv _ _ X.orientation, fun _ => rfl⟩

/-- **A compact based 3-manifold is a closed connected one exactly when it is connected and has no
boundary.** -/
theorem exists_closed_iff (D : FiniteGauge.BasedThreeManifold) :
    (∃ X : FloerAnalysis.BasedThreeManifold, IsSame X D) ↔
      ConnectedSpace D.carrier ∧ (𝓡∂ 3).boundary D.carrier = ∅ := by
  constructor
  · rintro ⟨X, Φ, -, -⟩
    exact ⟨Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous,
      ModelWithCorners.Boundaryless.iff_boundary_eq_empty.2
        (Φ.symm.isLocalDiffeomorph.boundarylessManifold (by simp))⟩
  · rintro ⟨hc, hb⟩
    have : BoundarylessManifold (𝓡∂ 3) D.carrier :=
      ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
    let Φ := Manifold.OverEuclidean.diffeomorph 3 D.carrier ∞
    have hT : T2Space (Manifold.OverEuclidean 3 D.carrier) :=
      Φ.toHomeomorph.symm.isEmbedding.t2Space
    have hK : CompactSpace (Manifold.OverEuclidean 3 D.carrier) := Φ.toHomeomorph.compactSpace
    have hC : ConnectedSpace (Manifold.OverEuclidean 3 D.carrier) :=
      Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
    obtain ⟨x⟩ := hc.toNonempty
    exact ⟨{
      carrier := Manifold.OverEuclidean 3 D.carrier
      orientation := Manifold.OverEuclidean.orientation 3 D.orientation
      basepoint := Φ (D.base (ConnectedComponents.mk x)) }, Φ.symm,
      Manifold.ModelChange.preserves_equiv_symm _ _ D.orientation, fun c => by
        rw [Subsingleton.elim c (ConnectedComponents.mk x)]
        exact (Φ.symm_apply_apply _).symm⟩

end SharedLemmasB.BasedThreeManifolds
