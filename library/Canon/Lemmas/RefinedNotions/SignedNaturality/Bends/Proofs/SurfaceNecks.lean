/-
Theories of necks on all surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SurfaceTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusTurns

/-!
# Necks on all surfaces

A theory of surfaces has a theory of circles for each surface and each class of degree one.  When a
torus takes the place of a disc, a class of the surface is one of the new surface that is trivial on
the torus.  Each such pair of classes has a theory of necks, and its maps commute with the morphisms
of two diffeomorphisms that are sewn together.

## Main definitions

* `RefinedNotions.SignedNaturality.IsClassOver`: classes that are trivial on the torus.
* `RefinedNotions.SignedNaturality.SurfaceNecks`: theories of necks on all surfaces.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality Bruschlinsky
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The class `κ'` of the surface with a torus in the place of a disc is the class `κ` off the disc,
and it is trivial on the torus. -/
def IsClassOver {E : PointedDiagram} (c : BoundaryCoordinates E.Surface 1) (κ : H1 E.Surface)
    (κ' : H1 (ModelSurface c)) : Prop :=
  ∃ (u : C(E.Surface, Circle)) (u' : C(ModelSurface c, Circle)), cls u = κ ∧ cls u' = κ' ∧
    (∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x) ∧
      ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {C : Type u} [Category.{v} C]

/-- *Theories of necks* on all surfaces of a theory of surfaces. -/
structure SurfaceNecks (T : SurfaceTheory f C) where
  /-- The theory of necks of one surface. -/
  on {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
    (hc : IsShrunkCoordinate c N.coord (1 / 2)) (m : Fin E.k) {κ : H1 E.Surface}
    {κ' : H1 (N.model hc).Surface} (h : IsClassOver c κ κ') :
    NeckTheory hc (T.on E m κ) (T.on (N.model hc) m κ')
  /-- Diffeomorphisms that are sewn to a turn of the torus. -/
  comp_carry {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
    {hc : IsShrunkCoordinate c N.coord (1 / 2)} {m : Fin E.k} {κ κ₁ : H1 E.Surface}
    {κ' κ₁' : H1 (N.model hc).Surface} (h : IsClassOver c κ κ') (h₁ : IsClassOver c κ₁ κ₁')
    {X : SurfaceMotion E} {X' : SurfaceMotion (N.model hc)} {θ : AngleTorus → AngleTorus} {s : ℂ}
    (hθ : IsTorusTurn θ s)
    (hX : ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
      N.coord.coord 0 (X.map x) = s * N.coord.coord 0 x)
    (hXo : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
    (hXn : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (θ y)) {S S₁ : TupleSystem E}
    {a b : CircleFamily E} (hNa : N.Misses a) (hNb : N.Misses b) {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {ha₁ : IsDiagramFamily E (X.family a)}
    {hb₁ : IsDiagramFamily E (X.family b)} {hx₁ : CurveFamily.Crosses (X.family a) (X.family b)}
    {Z Z₁ : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    {r₁ : CirclePath S₁ ha₁ hb₁ hx₁ Z₁} {S' S₁' : TupleSystem (N.model hc)}
    {ha' : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
    {hb' : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
    {hx' : CurveFamily.Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
    {ha₁' : IsDiagramFamily (N.model hc) (N.addCircle hc (X.family a) torusLower)}
    {hb₁' : IsDiagramFamily (N.model hc) (N.addCircle hc (X.family b) torusUpper)}
    {hx₁' : CurveFamily.Crosses (N.addCircle hc (X.family a) torusLower)
      (N.addCircle hc (X.family b) torusUpper)} {W W₁ : MarkedSurface (N.model hc).Surface}
    {q : CirclePath (E := N.model hc) S' ha' hb' hx' W}
    {q₁ : CirclePath (E := N.model hc) S₁' ha₁' hb₁' hx₁' W₁} (hr : IsCarried X.map r r₁)
    (hq : IsCarried (P := N.model hc) (Q := N.model hc) X'.map q q₁) (hκ hκ') {g g₁}
    (hg : (on hc m h).IsNeck (AngleTorus.mk 1 1) r q g)
    (hg₁ : (on hc m h₁).IsNeck (AngleTorus.mk 1 1) r₁ q₁ g₁) :
    g ≫ T.carry (P := N.model hc) (Q := N.model hc) (κ := κ') (κ' := κ₁') m m hq hκ' =
      T.carry (κ := κ) (κ' := κ₁) m m hr hκ ≫ g₁

end RefinedNotions.SignedNaturality
