/-
The cover of a Seifert fibred manifold by the plane times the circle.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveAt
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Canon.Lemmas.NormalSurfaces.SeifertClass.Turning
import Canon.Manifold3.SeifertFibred
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Covering.Quotient

/-!
# Covers by the plane times the circle

When the orbifold group of the base is infinite, the cover of a Seifert fibred manifold of the
subgroup of a regular fibre is the plane times the circle, the circles lying over the fibres,
and the orbifold group acts on it as the deck group.  Marked paths carry the generators.  A word
is read along them from the left, so its lift ends at its translate of the base point and the
path is the inverse of its class in the group of the manifold, where products of loops run from
the right.  In this reading the relator of the base turns once backwards about the orbit of the
centre of the regular tube and the powers of the cone generators do not turn about it.

## Main definitions

* `NormalSurfaces.SeifertClass.FibreCover`: such a cover.
* `NormalSurfaces.SeifertClass.MarkedCover`: such a cover with marked paths.

This file contains auxiliary definitions only.
-/

open Manifold3
open scoped Manifold unitInterval

universe u

noncomputable section

namespace NormalSurfaces.SeifertClass

/-- A quotient covering by the plane times the circle whose deck group permutes the circles,
these being mapped onto the fibres. -/
structure FibreCover {M : Type u} [TopologicalSpace M] (S : SeifertFibration M) (G : Type*)
    [Group G] where
  /-- The action of the deck group. -/
  action : MulAction G (ℂ × Circle)
  /-- The projection. -/
  proj : ℂ × Circle → M
  isQuotientCoveringMap : letI := action; IsQuotientCoveringMap proj G
  fst_smul : letI := action; ∀ (q : G) (z : ℂ) (w w' : Circle),
    (q • ((z, w) : ℂ × Circle)).1 = (q • ((z, w') : ℂ × Circle)).1
  fibres_iff : letI := action; ∀ a b : ℂ × Circle,
    S.fibres (proj a) (proj b) ↔ ∃ q : G, (q • a).1 = b.1

namespace FibreCover

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  (P : FibreCover S G)

/-- The deck transformations. -/
def deck (q : G) (a : ℂ × Circle) : ℂ × Circle :=
  letI := P.action
  q • a

/-- The action of the deck group on the plane. -/
def planeMap (q : G) (z : ℂ) : ℂ := (P.deck q (z, 1)).1

end FibreCover

/-- A cover by the plane times the circle that keeps the orientation, for the orbifold group of
normalised invariants, with the presentation of the group of the manifold read on it. -/
structure MarkedCover {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) (ε : Bool) (g : ℕ) {r : ℕ}
    (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) extends FibreCover S (OrbifoldGroup ε g α) where
  isPositiveAt : ∀ a, IsPositiveAt o proj a
  /-- The base point upstairs. -/
  basePoint : ℂ × Circle
  /-- A point over the centre of the regular tube. -/
  centre : ℂ
  /-- The paths of the inverses of the generators, from the base point to its translates. -/
  edge : (a : Gen ε g r) → Path basePoint (toFibreCover.deck (PresentedGroup.of a) basePoint)
  edge_ne : ∀ (a : Gen ε g r) (q q' : OrbifoldGroup ε g α) (t : I),
    (toFibreCover.deck q (edge a t)).1 ≠ toFibreCover.planeMap q' centre
  /-- The presentation of the group of the manifold. -/
  presentation : SeifertGroup ε g α β b ≃* FundamentalGroup M (proj basePoint)
  presentation_fibre : ∃ γ : Path (proj basePoint) (proj basePoint),
    (∀ t : I, γ t = proj (basePoint.1, basePoint.2 * Circle.exp (2 * Real.pi * (t : ℝ)))) ∧
      presentation (PresentedGroup.of none) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  presentation_gen : ∀ a : Gen ε g r, ∃ γ : Path (proj basePoint) (proj basePoint),
    (∀ t : I, γ t = proj (edge a t)) ∧
      (presentation (PresentedGroup.of (some a)))⁻¹ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  signedTotal_baseWord : signedTotal (orbifoldSign ε g α) PresentedGroup.of
    (fun a q => turning centre fun t => (toFibreCover.deck q (edge a t)).1) (baseWord ε g r) = -1
  signedTotal_coneWord : ∀ i, signedTotal (orbifoldSign ε g α) PresentedGroup.of
    (fun a q => turning centre fun t => (toFibreCover.deck q (edge a t)).1)
      (coneWord ε g α i) = 0

end NormalSurfaces.SeifertClass
