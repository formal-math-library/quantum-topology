import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsAlong
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# Charts of vacuum coefficients

The vacuum coefficient of half-twisted crystals is the maps from a sheaf on a chart of the stack of
bundles: an affine space of bundles with the torus bundle `ρ(ω)` and with roots of the determinant
line.

## Main definitions

* `MainEquivalence.VacuumUnique.rootSpace`, `MainEquivalence.VacuumUnique.rootMap`: a root as a map.
* `MainEquivalence.VacuumUnique.VacuumChart`: charts of a coefficient.
-/

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry InfinityCat ClassicalLanglands HopfAlgebra
  DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (QCoh point toPoint underlyingPullback structureSheaf sheafPullback)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointFunctor pointSpec)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

noncomputable section

namespace MainEquivalence.VacuumUnique

section Roots

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {L : StackLine Y}
  (r : SquareRootPoint L)

/-- The affine scheme over which a root of a line is given. -/
abbrev rootSpace : ClassicalPrestack k :=
  schemePointsPrestack (pointSpec (X := squareRootGerbe L) r)

/-- A root of a line as a map to the gerbe of roots. -/
abbrev rootMap : (rootSpace r).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  pointFunctor (squareRootGerbe L) (𝟙 (pointSpec (X := squareRootGerbe L) r))

end Roots

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))}

/-- **A chart of a vacuum coefficient**: an affine space of bundles with the torus bundle `ρ(ω)` and
with roots of the line, and an invertible sheaf on it, such that the coefficient is the maps from
this sheaf. -/
structure VacuumChart (P : Pinning k H Λ) (θ : X.left.Modules)
    {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)) where
  /-- The roots. -/
  root : SquareRootPoint L
  /-- The number of coordinates. -/
  dimension : ℕ
  /-- The coordinates. -/
  coordinates : CommAlgCat.of k (MvPolynomial (Fin dimension) k) ≅ (squareRootGerbe L).p.obj root
  /-- The torus bundle. -/
  torusBundle : SchemeTorsor P.toBorelTorus.torusGroup X
  /-- The bundles with this torus bundle. -/
  bundle : BunUnipotentPoint P.toBorelTorus X torusBundle
  /-- The sheaf. -/
  sheaf : (QCoh (rootSpace root).deRham : SSet.{u + 1}) _⦋0⦌
  /-- Its inverse. -/
  inverse : (QCoh (rootSpace root).deRham : SSet.{u + 1}) _⦋0⦌
  /-- A crystal on the gerbe of roots. -/
  crystal : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌
  /-- The universal arrow from the sheaf to its inverse image. -/
  arrow : hoObj sheaf ⟶ (sheafPullback (deRhamMap (rootMap root))).obj (hoObj crystal)
  isRhoTorsor : IsRhoTorsor P.toBorelTorus θ torusBundle
  point_eq : root.point = bundle.groupPoint
  isTensorWith : IsTensorWith inverse (SSet.const sheaf : Δ[0] ⟶ QCoh (rootSpace root).deRham)
    (SSet.const (structureSheaf (rootSpace root).deRham))
  isUniversalArrowTo : (sheafPullback (deRhamMap (rootMap root))).IsUniversalArrowTo arrow
  isMapsAlong : IsMapsAlong (toPoint (rootSpace root).deRham) sheaf
    ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (rootMap root))) coeff

end MainEquivalence.VacuumUnique

end
