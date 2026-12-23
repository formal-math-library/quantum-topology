/-
The points outside the discs of the pieces of a tree with realised children.
-/
import Canon.Lemmas.Kleinian.Gluing.TileLimit
import Canon.Lemmas.Manifold3.Pattern.Step.Model

/-!
# The limit points of the children of a tree of pieces

Every point at infinity is radial or a cusp for the group of a realised child.  If the discs at
each representative vertex come from a tile of the planes of the child, every point outside their
translates is therefore radial or a bounded parabolic point for the group of the piece.

## Main results

* `Manifold3.Pattern.Realisation.radial_or_boundedParabolic`: all points, for the whole group.
* `Manifold3.Pattern.TreeOfPieces.Representatives.radial_or_boundedParabolic`: the input on the
  points outside the discs in the combination along the tree.
-/

open Set Hyperbolic Kleinian.Gluing
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern

/-- Every point at infinity is radial or a cusp of full rank for the group of a realisation. -/
theorem Realisation.radial_or_boundedParabolic {G F : Type} [Group G] [MulAction G F]
    {D : SimpleGraph F} {σ : F → F → F → SignType} (R : Realisation G D σ) (z : OnePoint ℂ) :
    Kleinian.IsRadialPoint ((R.φ.range ⊔ R.walls.group).comap moebius) z ∨
      Kleinian.IsBoundedParabolicPoint ((R.φ.range ⊔ R.walls.group).comap moebius) univ z :=
  R.conical_or_cusp z

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N}
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
  {I J : Type} (r : 𝒯.Representatives I J) (U : J → Set (OnePoint ℂ))
  (f : J → OnePoint ℂ → OnePoint ℂ)

/-- **The points outside the discs of the pieces.** -/
theorem Representatives.radial_or_boundedParabolic
    (keep : ∀ i, Set (𝒯.Child (r.vert i)))
    (A : ∀ i, {j // (r.gluingData R U f).piece j = i} → Set (𝒯.Child (r.vert i)))
    (πA : ∀ i, {j // (r.gluingData R U f).piece j = i} →
      Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (htile : ∀ i, (r.gluingData R U f).IsTiledBy i (R (r.vert i)).walls
      (R (r.vert i)).φ.range (keep i) (A i) (πA i))
    (hv : (r.gluingData R U f).IsValid) (i : I) :
    ∀ a ∈ ((r.gluingData R U f).domain i)ᶜ,
      Kleinian.IsRadialPoint (((r.gluingData R U f).G i).comap moebius) a ∨
        Kleinian.IsBoundedParabolicPoint (((r.gluingData R U f).G i).comap moebius)
          ((r.gluingData R U f).domain i)ᶜ a := fun _ ha => by
  have : DiscreteTopology (((R (r.vert i)).φ.range ⊔ (R (r.vert i)).walls.group).comap moebius) :=
    (R (r.vert i)).discreteTopology_comap (le_refl _)
  exact (htile i).radial_or_boundedParabolic hv (R (r.vert i)).radial_or_boundedParabolic ha

end TreeOfPieces

end Manifold3.Pattern
