/-
The interior of an oriented manifold with boundary as an oriented manifold without boundary.
-/
import Canon.Lemmas.Geometry.Manifold.InteriorRetraction
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# The interior of an oriented manifold with boundary

The interior of a smooth manifold with boundary is a smooth manifold without boundary, charted over
Euclidean space, and an orientation of the manifold is one of the interior.

## Main definitions

* `Manifold.InnerManifold`: the interior.
* `Manifold.innerVal`: its inclusion.
* `Manifold.innerOrientation`: its orientation.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable (n : ℕ) [NeZero n] (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  [IsManifold (𝓡∂ n) ∞ X]

instance : BoundarylessManifold (𝓡∂ n) (interiorOpens n X) :=
  ⟨fun x => (𝓡∂ n).isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩

/-- The interior of a manifold with boundary, as a manifold without boundary. -/
abbrev InnerManifold : Type :=
  OverVectorSpace (𝓡∂ n) (interiorOpens n X)

/-- The identity of the interior, from its charts over Euclidean space to those over the half
space. -/
def innerDiffeomorph : InnerManifold n X ≃ₘ^∞⟮𝓡 n, 𝓡∂ n⟯ interiorOpens n X :=
  (OverVectorSpace.diffeomorph (𝓡∂ n) (interiorOpens n X) ∞).symm

variable {n X}

/-- The inclusion of the interior. -/
def innerVal (x : InnerManifold n X) : X :=
  (innerDiffeomorph n X x).1

theorem isLocalDiffeomorph_innerVal :
    IsLocalDiffeomorph (𝓡 n) (𝓡∂ n) ∞ (innerVal (n := n) (X := X)) := fun x =>
  ((innerDiffeomorph n X).isLocalDiffeomorph x).comp (K := 𝓡∂ n) (P := X)
    (isLocalDiffeomorph_subtype_val (interiorOpens n X) _)

theorem isOpenEmbedding_innerVal : IsOpenEmbedding (innerVal (n := n) (X := X)) :=
  (interiorOpens n X).2.isOpenEmbedding_subtypeVal.comp
    (innerDiffeomorph n X).toHomeomorph.isOpenEmbedding

theorem range_innerVal : range (innerVal (n := n) (X := X)) = (𝓡∂ n).interior X :=
  ((innerDiffeomorph n X).surjective.range_comp Subtype.val).trans Subtype.range_coe

instance [T2Space X] : T2Space (InnerManifold n X) :=
  isOpenEmbedding_innerVal.isEmbedding.t2Space

instance [SecondCountableTopology X] : SecondCountableTopology (InnerManifold n X) :=
  isOpenEmbedding_innerVal.isEmbedding.secondCountableTopology

/-- The orientation of the interior. -/
def innerOrientation (o : Orientation (𝓡∂ n) X) : Orientation (𝓡 n) (InnerManifold n X) :=
  OverVectorSpace.orientation (o.restrictOpens (interiorOpens n X))

theorem preserves_innerVal (o : Orientation (𝓡∂ n) X) :
    (innerOrientation o).Preserves o innerVal := fun x =>
  Orientation.PreservesAt.comp (g := (Subtype.val : interiorOpens n X → X))
    (f := innerDiffeomorph n X) (o.restrictOpens_preserves (interiorOpens n X) _)
    (Orientation.Preserves.diffeomorph_symm
      (f := OverVectorSpace.diffeomorph (𝓡∂ n) (interiorOpens n X) ∞)
      (OverVectorSpace.preserves_equiv (o.restrictOpens (interiorOpens n X))) x)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    ((innerDiffeomorph n X).mdifferentiable (by simp) _)

end Manifold
