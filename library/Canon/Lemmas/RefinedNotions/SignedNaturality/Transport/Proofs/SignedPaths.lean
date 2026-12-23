/-
Identifications of the signed groups of all paths of a diagram.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.TranslateIsos

/-!
# Identifications of signed groups

The groups of all paths of a pointed diagram over one marked surface have coherent isomorphisms,
which for regular paths are the classes of the signed strips.  The groups over different marked
surfaces are identified with each other as well.

## Main definitions

* `RefinedNotions.SignedNaturality.signedPathIso`: the isomorphisms over one marked surface.
* `RefinedNotions.SignedNaturality.signedTransport`: the identifications over any marked surfaces.

## Main results

* `RefinedNotions.SignedNaturality.signedTransport_eq_pathIso`: both agree over one marked surface.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram}

/-- Regular paths are regular for all data of which they are paths. -/
theorem isSurfaceRegular_of_isPath {X : MarkedSurface D.Surface} {A B : AnalyticData D}
    {P : SurfacePath D X} (h : IsSurfaceRegular A P) (hB : (markedData X B).IsPath P) :
    IsSurfaceRegular B P :=
  isRegularPath_of_isNearlySymmetricPathFor h (isPath_surfaceData_iff.2 hB)

variable (W : C(D.Surface, Circle)) (m : Fin D.k) {S : Set D.Generator} (hk : D.k = 1)

section Iso

variable (hS : IsDiscSetting D .hat S) {X : MarkedSurface D.Surface}

/-- **The isomorphism** of the signed groups of two paths over one marked surface. -/
def signedPathIso (r q : PathDatum S X) :
    (surfaceComplex D W m S r.2.1).group ≅ (surfaceComplex D W m S q.2.1).group :=
  (signedTheory (hasTranslateIsos W hk m hS) hk hS).pathIso r q

end Iso

section Transport

variable (hS : IsClassClosed D S) (hord : HasDomainOrder D S) {X Y Z : MarkedSurface D.Surface}

/-- The theory of all paths. -/
abbrev signedPathTheory : PathTheory S SignedGroup :=
  (isContinuous_signedTheory (hasTranslateIsos W hk m (hord.isDiscSetting hS)) hk
    (hord.isDiscSetting hS) hord).pathTheory

/-- **The identification** of the signed groups of two paths over any marked surfaces. -/
def signedTransport (r : PathDatum S X) (q : PathDatum S Y) :
    (surfaceComplex D W m S r.2.1).group ≅ (surfaceComplex D W m S q.2.1).group :=
  (signedPathTheory W m hk hS hord).transport hk hS hord r q

/-- The identifications compose. -/
theorem signedTransport_trans (r : PathDatum S X) (q : PathDatum S Y) (p : PathDatum S Z) :
    signedTransport W m hk hS hord r q ≪≫ signedTransport W m hk hS hord q p =
      signedTransport W m hk hS hord r p :=
  PathTheory.transport_trans _ hk hS hord r q p

/-- Over one marked surface they are the isomorphisms of paths. -/
theorem signedTransport_eq_pathIso (hS' : IsDiscSetting D .hat S) (r q : PathDatum S X) :
    signedTransport W m hk hS hord r q = signedPathIso W m hk hS' r q :=
  PathTheory.transport_eq_pathIso _ hk hS hord r q

end Transport

end RefinedNotions.SignedNaturality
