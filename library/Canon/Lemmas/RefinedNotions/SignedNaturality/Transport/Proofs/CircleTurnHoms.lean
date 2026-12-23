/-
Exchanges of the upper circles of a surface with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.TurnedFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms

/-!
# Exchanges of the upper circles with signs

For turned families of circles the upper circles of one handlebody can be exchanged for those of the
other one.  This gives morphisms of the signed groups of all paths, which commute with the
isomorphisms of paths and with the identifications over different marked surfaces.

## Main definitions

* `RefinedNotions.SignedNaturality.circleTurnHom`: the exchanges of the upper circles.

## Main results

* `RefinedNotions.SignedNaturality.circleTurnHom_eq`: the exchanges for regular paths.
* `RefinedNotions.SignedNaturality.circleTransport_comp_circleTurnHom`: other marked surfaces.
* `RefinedNotions.SignedNaturality.circleTurnHom_eq_circleUpperHom`: changes in one handlebody.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Three turned families have unique morphisms of hat tops. -/
theorem AreTurned.hasCircleHoms {E : PointedDiagram} {W : C(E.Surface, Circle)} {m : Fin E.k}
    {S S' : TupleSystem E} {c : Fin 3 → CircleFamily E} {σ : Fin 3 → Fin 3}
    (h : AreTurned W m S S' c σ) (h₀ : σ 0 = 0) (h₁ : σ 1 = 1) (h₂ : σ 2 = 2) :
    HasCircleHoms W m S S' c :=
  ⟨h.areFamilies, h.isUpperCorner h₀ h₁ h₂, h.hasChangedHoms h₀ h₁ h₂⟩

variable {E : PointedDiagram} (W : C(E.Surface, Circle)) (m : Fin E.k) {S S' : TupleSystem E}
  {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
  {Z : MarkedSurface E.Surface}

section Laws

variable (h : AreTurned W m S S' ![a, b, b'] ![0, 1, 2])

/-- **An exchange of the upper circles.** -/
def circleTurnHom (r : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Z) :
    (circleComplex W m r).group ⟶ (circleComplex W m q).group :=
  circleHom (h.hasCircleHoms rfl rfl rfl) r q

/-- Exchanges of the upper circles after changes of the path. -/
theorem circlePathIso_comp_circleTurnHom {hk hS} (r r' : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) :
    (circlePathIso W m hk hS r r').hom ≫ circleTurnHom W m h r' q =
      circleTurnHom W m h r q :=
  circlePathIso_comp_circleHom _ r r' q

/-- Exchanges of the upper circles before changes of the path. -/
theorem circleTurnHom_comp_circlePathIso {hk hS} (r : CirclePath S ha hb hx Z)
    (q q' : CirclePath S' ha hb' hx' Z) :
    circleTurnHom W m h r q ≫ (circlePathIso W m hk hS q q').hom =
      circleTurnHom W m h r q' :=
  circleHom_comp_circlePathIso _ r q q'

/-- Exchanges of the upper circles commute with the identifications. -/
theorem circleTransport_comp_circleTurnHom {Y : MarkedSurface E.Surface} {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Y)
    (q' : CirclePath S' ha hb' hx' Z) :
    (circleTransport W m hk hS hord r r').hom ≫ circleTurnHom W m h r' q' =
      circleTurnHom W m h r q ≫ (circleTransport W m hk hS' hord' q q').hom :=
  circleTransport_comp_circleHom _ r r' q q'

end Laws

/-- Exchanges of the upper circles of one handlebody are changes of the upper circles. -/
theorem circleTurnHom_eq_circleUpperHom (h : AreTurned W m S S ![a, b, b'] ![0, 1, 2])
    (h' : IsSided m .hat S ![a, b, b'] {0} {1, 2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S ha hb' hx' Z) : circleTurnHom W m h r q = circleUpperHom W m h' r q :=
  rfl

/-- **The exchange of the upper circles** for regular paths and any families with these three. -/
theorem circleTurnHom_eq {N : ℕ} {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {Δ : MultiAnalyticData hc.multi}
    {T : Set (Fin N)} (h : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2]) (hi : i ∈ T) (hj : j ∉ T)
    (hl : l ∉ T)
    {r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z}
    {q : CirclePath S' (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z}
    (hr : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i j hij r.2.1)
    (hq : (markedMultiData (M := hc.multi) Z Δ).IsRegularPath 3 i l hil q.2.1)
    {φ : (circleComplex W m r).group ⟶ (circleComplex W m q).group}
    (hφ : IsSurfaceUpperHom (M := hc.multi) W T m hij hjl hil (hc.gens S i j) (hc.gens S' i l) Δ
      r.2.1 q.2.1 φ) : circleTurnHom W m h r q = φ :=
  circleHom_eq hc _ hi hj hl hr hq hφ

end RefinedNotions.SignedNaturality
