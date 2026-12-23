import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Manifold.ConnectedSum.Smooth

/-!
# Vocabulary for spin structures on sums along pairs of discs

A spin structure of a summand agrees with one of a sum when they give one monodromy to the frames
of the common part. Removing two discs of one manifold and joining their boundaries gives the sum
of the manifold with itself. A framed link is flat when its linking matrix vanishes and every
sublink has residue zero, as for unlinks with framings zero.

## Main definitions

* `Canon.ManifoldSpinStructure.AgreesAlong`
* `Canon.IsSelfSumBy`
* `Canon.SpatialFramedLink.IsFlat`
-/

noncomputable section

open Set Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {P N : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oP : ManifoldOrientation (𝓡 3) P} {o : ManifoldOrientation (𝓡 3) N}

/-- The map `f` of the open set `U` carries closed curves of frames in `U` off the set `K` to
ones of the same monodromy. -/
def ManifoldSpinStructure.AgreesAlong {U : Opens P} (s : ManifoldSpinStructure oP 3)
    (s' : ManifoldSpinStructure o 3) (f : U → N) (K : Set P) : Prop :=
  ∀ (e : Circle → Fin 3 → TangentBundle (𝓡 3) U) (γ : C(Circle, PositiveFrames oP 3))
    (δ : C(Circle, PositiveFrames o 3)), (∀ z i, ((e z i).proj : P) ∉ K) →
    (∀ z i, (γ z).1 i = tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → P) (e z i)) →
    (∀ z i, (δ z).1 i = tangentMap (𝓡 3) (𝓡 3) f (e z i)) →
      s'.monodromy (closedCurveClass δ) = s.monodromy (closedCurveClass γ)

/-- The manifold `N` is covered by the image of `P` punctured at the centres of the discs `a` and
`b`, and the only identifications are `a (t u)` with `b ((1 - t) u)` for unit vectors `u` and
`0 < t < 1`. -/
structure IsSelfSumBy (oP : ManifoldOrientation (𝓡 3) P) (o : ManifoldOrientation (𝓡 3) N)
    (a b : EuclideanSpace ℝ (Fin 3) → P)
    (ψ : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) → N) : Prop where
  /-- The first disc preserves orientation. -/
  disc₁ : IsOrientedDisc oP a
  /-- The second disc reverses orientation. -/
  disc₂ : IsOrientedDisc (-oP) b
  /-- The closed unit balls of the discs are disjoint. -/
  disjoint : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ
  /-- The map preserves orientation. -/
  orientation : IsOrientationPreserving
    (oP.restrict (puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0))) o ψ
  /-- The map covers. -/
  surjective : Function.Surjective ψ
  /-- The identifications are the reversals of the radius. -/
  eq_iff : ∀ p q, ψ p = ψ q ↔ p = q ∨
    ∃ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      ((p : P) = a (t • u) ∧ (q : P) = b ((1 - t) • u)) ∨
        ((q : P) = a (t • u) ∧ (p : P) = b ((1 - t) • u))

/-- A flat framed link: every linking and framing number vanishes and every sublink has residue
zero. -/
def SpatialFramedLink.IsFlat (F : SpatialFramedLink) : Prop :=
  F.linkingMatrix = 0 ∧ ∀ C, F.HasRokhlinResidue C 0

end Canon

end
