/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Cut
import Canon.Lemmas.Skein.Closure.CutDecomposition

/-!
# The triangular decomposition of a closure factors through the cut along the fans

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles.  The closure and the cut closure have the same triangles, and the projection of the
cut closure cuts the closure along the wall formed by the sides of the triangles of the fans.
So a triangular decomposition of the closure is a triangular decomposition of the cut closure
after the cut along the wall: this is
`Skein.IsTriangularDecomposition.apply_eq_apply_of_isCutMap` for the closure.

## Main statements

* `Surface.ClosurePattern.proj_map_cutSide`: the projection carries the triangles of the cut
  closure to the triangles of the closure.
* `Surface.ClosurePattern.wall_eq_biUnion`: the wall is the union of the edges which are sides
  of the triangles of the fans.
* `Surface.ClosurePattern.apply_eq_apply_of_isTriangularDecomposition`: the triangular
  decomposition of the closure is that of the cut closure after the cut along the wall.
-/

universe u t

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Surface

open IdealRealization Skein

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- The projection of the cut closure carries the triangle `f` of the cut closure to the
triangle `f` of the closure. -/
theorem proj_map_cutSide (f : P.Face) (d : ModelTriangle.{u}) :
    P.proj (IdealRealization.map (fun _ => f) (fun _ _ _ => Subsingleton.elim _ _)
        (P.cutSide f) (fun _ _ => rfl) d) =
      IdealRealization.map (fun _ => f) (fun _ _ _ => Subsingleton.elim _ _) (P.side f)
        (fun _ _ => rfl) d := by
  obtain ⟨_, x, rfl⟩ := exists_rep d
  rfl

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- The wall of a closure is the union of the edges of the closure which are sides of the
triangles of the fans. -/
theorem wall_eq_biUnion (hsurj : ∀ e, ∃ f k, side₀ f k = e) :
    P.wall = ⋃ e ∈ {e : P.Label | ∃ y k, P.side (Sum.inr y) k = e},
      (P.triangulation hsurj).edgeSet e := by
  rw [P.wall_eq_iUnion hsurj, biUnion_eq_iUnion]
  rfl

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The triangular decomposition of a closure factors through the cut along the fans.**  Let
`ρ` and `ρ₁` be triangular decompositions of the closure and of the cut closure of a closure
pattern, for their triangulations by their triangles read on the model triangle, and let the
linear map `θ` send the class of every stated tangle of the closure that is transverse to the
wall to the sum of the classes of its lifts to the cut closure.  Then `ρ = ρ₁ ∘ θ`. -/
theorem apply_eq_apply_of_isTriangularDecomposition (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {ρ : StatedSkein (orientation (side := P.side)) R r →ₐ[R]
      ⨂[R] _ : P.Face, StatedSkein ModelTriangle.orientation.{u} R r}
    {ρ₁ : StatedSkein (orientation (side := P.cutSide)) R r →ₐ[R]
      ⨂[R] _ : P.Face, StatedSkein ModelTriangle.orientation.{u} R r}
    (hρ : IsTriangularDecomposition (P.triangulation hsurj) ModelTriangle.triangulation.{u} ρ)
    (hρ₁ : IsTriangularDecomposition (P.cutTriangulation hsurj)
      ModelTriangle.triangulation.{u} ρ₁)
    {θ : StatedSkein (orientation (side := P.side)) R r →ₗ[R]
      StatedSkein (orientation (side := P.cutSide)) R r}
    (hθ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side),
      T.IsWallTransverse P.wall →
        θ (StatedSkein.mk (orientation (side := P.side)) R r T) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts P.proj T,
            StatedSkein.mk (orientation (side := P.cutSide)) R r T₁)
    (z : StatedSkein (orientation (side := P.side)) R r) : ρ z = ρ₁ (θ z) :=
  IsTriangularDecomposition.apply_eq_apply_of_isCutMap hρ hρ₁
    (IdealTriangulation.isFaceMapFamily_ofSide (P.side_surjective hsurj)
      (P.sideLeTwo_side hs₀.out))
    (IdealTriangulation.isFaceMapFamily_ofSide (P.cutSide_surjective hsurj)
      (P.sideLeTwo_cutSide hs₀.out))
    (P.isWallCut hsurj).isCutMap P.proj_map_cutSide
    (fun e _ => by
      obtain ⟨f, k, rfl⟩ := P.side_surjective hsurj e
      rintro ⟨p, -, huniq⟩
      exact P.not_isBoundarySide_side f k fun q hq =>
        (huniq q hq).trans (huniq (f, k) rfl).symm)
    (P.wall_eq_biUnion hsurj) hθ z

end ClosurePattern

end Surface
