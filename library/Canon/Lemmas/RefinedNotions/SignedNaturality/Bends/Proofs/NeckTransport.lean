/-
The maps `x ↦ x × {p}` and changes of the complex structure.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.JoinedCrossings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.JoinedComplexes

/-!
# Adding a crossing and changes of the complex structure

Let a handle be added to a surface with a neck, and let two circles on it cross once at `p`.  The
maps `x ↦ x × {p}` from the signed groups of the surface to those of the surface with the torus
commute with changes of the complex structure of either surface, if the two structures are joined by
a family without small discs: near the two ends these changes are identities.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_transport_comp`: changes on the surface.
* `RefinedNotions.SignedNaturality.exists_nhds_comp_transport`: changes on the surface with the torus.
-/

open CategoryTheory Set Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {l : ℝ} {hc : IsShrunkCoordinate c N.coord l} {m : Fin E.k}
  {u : C(E.Surface, Circle)} {u' : C((N.model hc).Surface, Circle)}
  {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : Crosses a b} {S' : TupleSystem (N.model hc)}
  {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
  {hb' : IsDiagramFamily (N.model hc) b'} {hx' : Crosses a' b'}

/-- **Small changes of the complex structure of the surface.** -/
theorem exists_nhds_transport_comp {X : MarkedSurface (N.model hc).Surface}
    (q : CirclePath (E := N.model hc) S' ha' hb' hx' X)
    {P P' : PositiveDatum (D := withCircles ha hb hx) {x | x.1 ∈ S a b}} (h : P.IsJoined P') {hk}
    {hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}}
    {hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}} :
    ∃ O ∈ 𝓝 (datumPath P), ∃ O' ∈ 𝓝 (datumPath P'),
      ∀ (r : LowPath (D := withCircles ha hb hx) P.data 3 {x | x.1 ∈ S a b} P.surface)
        (r' : LowPath (D := withCircles ha hb hx) P'.data 3 {x | x.1 ∈ S a b} P'.surface),
        r.1 ∈ O → r'.1 ∈ O' → ∀ {p : AngleTorus} {g},
          IsCrossingHom m u u' p (⟨_, r'⟩ : CirclePath S ha hb hx _) q g →
            IsCrossingHom m u u' p ⟨_, r⟩ q ((circleTransport u m hk hS hord
              (⟨_, r⟩ : CirclePath S ha hb hx _) ⟨_, r'⟩).hom ≫ g) := by
  have hS' := hord.isDiscSetting (f := .hat) hS
  obtain ⟨O, hO, O', hO', H⟩ := exists_nhds_surfaceComplex_eq (D := withCircles ha hb hx) u m hk hS'
    (hasTranslateIsos (D := withCircles ha hb hx) u hk m hS') hord h
  refine ⟨O, hO, O', hO', fun r r' hr hr' p g hg => ?_⟩
  obtain ⟨e, he⟩ := H r r' hr hr'
  have e' : circleComplex u m (⟨_, r⟩ : CirclePath S ha hb hx _) =
    circleComplex u m (⟨_, r'⟩ : CirclePath S ha hb hx _) := e
  have he' : (circleTransport u m hk hS hord (⟨_, r⟩ : CirclePath S ha hb hx _) ⟨_, r'⟩).hom =
      eqToHom (congrArg ClassComplex.group e') := congrArg Iso.hom he
  have h' := IsCrossingHom.eqToHom_comp (N := N) (hc := hc) (q := q) e' hg
  rw [← he'] at h'
  exact h'

/-- **Small changes of the complex structure of the surface with the torus.** -/
theorem exists_nhds_comp_transport {Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx Z)
    {P P' : PositiveDatum (D := withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}} (h : P.IsJoined P')
    {hk} {hS : IsClassClosed (withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}}
    {hord : HasDomainOrder (withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}} :
    ∃ O ∈ 𝓝 (datumPath P), ∃ O' ∈ 𝓝 (datumPath P'),
      ∀ (q : LowPath (D := withCircles ha' hb' hx') P.data 3 {x | x.1 ∈ S' a' b'} P.surface)
        (q' : LowPath (D := withCircles ha' hb' hx') P'.data 3 {x | x.1 ∈ S' a' b'} P'.surface),
        q.1 ∈ O → q'.1 ∈ O' → ∀ {p : AngleTorus} {g},
          IsCrossingHom m u u' p r (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) g →
            IsCrossingHom m u u' p r ⟨_, q'⟩ (g ≫ (circleTransport (E := N.model hc) u' m hk hS
              hord (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) ⟨_, q'⟩).hom) := by
  have hD := hord.isDiscSetting (f := .hat) hS
  obtain ⟨O, hO, O', hO', H⟩ := exists_nhds_surfaceComplex_eq (D := withCircles ha' hb' hx') u' m hk
    hD (hasTranslateIsos (D := withCircles ha' hb' hx') u' hk m hD) hord h
  refine ⟨O, hO, O', hO', fun q q' hq hq' p g hg => ?_⟩
  obtain ⟨e, he⟩ := H q q' hq hq'
  have e' : circleComplex (E := N.model hc) u' m
      (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) =
        circleComplex (E := N.model hc) u' m ⟨_, q'⟩ := e
  have he' : (circleTransport (E := N.model hc) u' m hk hS hord
      (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) ⟨_, q'⟩).hom =
        eqToHom (congrArg ClassComplex.group e') := congrArg Iso.hom he
  have h' := IsCrossingHom.comp_eqToHom (N := N) (hc := hc) (r := r) e' hg
  rw [← he'] at h'
  exact h'

end RefinedNotions.SignedNaturality
