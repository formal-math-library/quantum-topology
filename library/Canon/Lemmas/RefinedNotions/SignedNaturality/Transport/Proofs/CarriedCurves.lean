/-
Diffeomorphisms carry the identifications of the signed groups of all paths to each other.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarrySigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedIsos

/-!
# Carried identifications of paths

A diffeomorphism carries each path over a surface to a path over another one, and gives a morphism
of their signed groups.  Along curves of marked surfaces these morphisms are constant, so they
commute with the identifications of paths over different marked surfaces.

## Main results

* `RefinedNotions.SignedNaturality.eventually_sigmaHom_circleCarry_eq`: curves of marked surfaces.
* `RefinedNotions.SignedNaturality.circleTransport_comp_circleCarry`: the identifications.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Equal morphisms with identities on the other two sides. -/
theorem comp_eq_comp_of_sigmaHom {C : Type*} [Category C] {A B A' B' : C} {t : A ≅ B} {t' : A' ≅ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} (ht : ∃ e, t = eqToIso e) (ht' : ∃ e, t' = eqToIso e)
    (h : sigmaHom f = sigmaHom g) : t.hom ≫ g = f ≫ t'.hom := by
  obtain ⟨e, rfl⟩ := ht
  obtain ⟨e', rfl⟩ := ht'
  exact eqToHom_comp_eq_of_sigmaHom_eq h e e'

/-- A square with identities on two sides. -/
theorem comp_eq_comp_of_eqToIso {C : Type*} [Category C] {A B A₀ B₀ A' B' : C} {t : A ≅ B}
    {t₀ : A₀ ≅ B₀} {t' : A' ≅ B'} {i : A ≅ A₀} {j : B ≅ B₀} {f : A ⟶ A'} {g : B ⟶ B'} {f₀ : A₀ ⟶ A'}
    {g₀ : B₀ ⟶ B'} (h : t ≪≫ j = i ≪≫ t₀) (hi : ∃ e, i = eqToIso e) (hj : ∃ e, j = eqToIso e)
    (hf : ∃ e, f = eqToHom e ≫ f₀) (hg : ∃ e, g = eqToHom e ≫ g₀)
    (h₀ : t₀.hom ≫ g₀ = f₀ ≫ t'.hom) : t.hom ≫ g = f ≫ t'.hom := by
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨rfl, rfl⟩ := hj
  obtain ⟨-, rfl⟩ := hf
  obtain ⟨-, rfl⟩ := hg
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl] at h
  simpa [h] using h₀

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The identifications the other way round. -/
theorem PathTheory.transport_symm {D : PointedDiagram} {S : Set D.Generator} {C : Type*}
    [Category C] (F : PathTheory S C) (hk : D.k = 1) (hS : IsClassClosed D S)
    (hord : HasDomainOrder D S) {X Y : MarkedSurface D.Surface} (r : PathDatum S X)
    (q : PathDatum S Y) :
    (F.transport hk hS hord r q).symm = F.transport hk hS hord q r := by
  simp [PathTheory.transport]

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  {S : TupleSystem P} {a b : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hx : Crosses a b} {S' : TupleSystem Q} {a' b' : CircleFamily Q}
  {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'} {hx' : Crosses a' b'}
  {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)} {m : Fin P.k} {m' : Fin Q.k}
  {hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (Bruschlinsky.cls W) (Bruschlinsky.cls W')}
  {hd : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha' hb' hx') Φ}
  {hm : ∀ x ∈ {x | x.1 ∈ S a b}, hd.generatorEquiv x ∈ {x | x.1 ∈ S' a' b'}}

/-- **Along continuous paths** the morphisms of a diffeomorphism are equal. -/
theorem eventually_sigmaHom_circleCarry_eq (hk : P.k = 1)
    (hS : IsDiscSetting (withCircles ha hb hx) .hat {x | x.1 ∈ S a b}) (hk' : Q.k = 1)
    (hS' : IsDiscSetting (withCircles ha' hb' hx') .hat {x | x.1 ∈ S' a' b'})
    {A : AnalyticData (withCircles ha' hb' hx')} {c : ℝ → MarkedSurface Q.Surface}
    {q : ∀ t, LowPath (D := withCircles ha' hb' hx') A 3 {x | x.1 ∈ S' a' b'} (c t)}
    (hq : IsContinuousCurve A.nearDiagonal c fun t => (q t).1)
    (h : ∀ t, IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) (S' := S') (ha' := ha')
      (hb' := hb') (hx' := hx') Φ (hd.datum hm ⟨A, q t⟩) ⟨A, q t⟩) :
    ∀ᶠ t in 𝓝 0, sigmaHom (circleCarry m m' (h t) hW) = sigmaHom (circleCarry m m' (h 0) hW) := by
  obtain ⟨ε, hε⟩ := (h 0).exists_isCarrySign hW
  have hq₀ := (hd.exists_data A).choose_spec.2 _ _ hq
  have e' := eventually_surfaceComplex_eq_zero (D := withCircles ha' hb' hx') hk' hS' hq W' m'
  have e := eventually_surfaceComplex_eq_zero (D := withCircles ha hb hx) hk hS
    (A := (hd.exists_data A).choose) (c := fun t => markedThrough hd.surface (c t))
    (r := fun t => (hd.datum hm ⟨A, q t⟩).2) hq₀ W m
  have he := IsCarrySign.eventually_mul_eq (D := withCircles ha hb hx)
    (D' := withCircles ha' hb' hx') hd A hq.isSurfaceFamily hε
  refine (e.and (e'.and he)).mono fun t ht => ?_
  obtain ⟨ε', hε'⟩ := (h t).exists_isCarrySign hW
  refine (sigmaHom_circleCarry_eq (h := h 0) (h₁ := h t) (hW := hW) hε hε' ?_ ?_ ?_).symm
  · exact ht.1.symm
  · exact ht.2.1.symm
  · exact fun {x y} hxy => ht.2.2 ε' hε' x.1 y.1 hxy

/-- The morphisms of a diffeomorphism are constant along continuous curves of paths. -/
theorem isLocallyConstant_circleCarry (hk : P.k = 1)
    (hS : IsDiscSetting (withCircles ha hb hx) .hat {x | x.1 ∈ S a b}) (hk' : Q.k = 1)
    (hS' : IsDiscSetting (withCircles ha' hb' hx') .hat {x | x.1 ∈ S' a' b'})
    (hc : ∀ {Y : MarkedSurface Q.Surface} (r : CirclePath S' ha' hb' hx' Y),
      IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) Φ (hd.datum hm r) r)
    {c : ℝ → MarkedSurface Q.Surface} {r : ∀ t, CirclePath S' ha' hb' hx' (c t)}
    (hr : ∀ t₀, IsContinuousDatum (D := withCircles ha' hb' hx') (fun t => c (t₀ + t))
      fun t => r (t₀ + t)) :
    IsLocallyConstant fun t => sigmaHom (circleCarry m m' (hc (r t)) hW) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
  obtain ⟨A, q, e, hq⟩ := hr t₀
  have he : ∀ t, sigmaHom (circleCarry m m' (hc (r (t₀ + t))) hW) =
      sigmaHom (circleCarry m m' (hc ⟨A, q t⟩) hW) := fun t =>
    congrArg (fun r => sigmaHom (circleCarry m m' (hc r) hW)) (congrFun e t)
  rw [← map_add_left_nhds_zero, eventually_map]
  filter_upwards [eventually_sigmaHom_circleCarry_eq hk hS hk' hS' hq fun t => hc ⟨A, q t⟩]
    with t ht
  have h₀ := he 0
  rw [add_zero] at h₀
  exact (he t).trans (ht.trans h₀.symm)

variable {hk : P.k = 1} {hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}}
  {hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}} {hk' : Q.k = 1}
  {hS' : IsClassClosed (withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}}
  {hord' : HasDomainOrder (withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}}

/-- The identification of the ends of a continuous curve of paths is the identity. -/
theorem exists_circleTransport_eq {c : ℝ → MarkedSurface P.Surface}
    {r : ∀ t, CirclePath S ha hb hx (c t)}
    (hr : ∀ t₀, IsContinuousDatum (D := withCircles ha hb hx) (fun t => c (t₀ + t))
      fun t => r (t₀ + t)) : ∃ e, circleTransport W m hk hS hord (r 0) (r 1) = eqToIso e :=
  (signedPathTheory (D := withCircles ha hb hx) W m hk hS hord).transport_eq_eqToIso hk hS hord
    hr 0 1

/-- The identifications the other way round. -/
theorem circleTransport_symm {Y Z : MarkedSurface P.Surface} (r : CirclePath S ha hb hx Y)
    (q : CirclePath S ha hb hx Z) :
    (circleTransport W m hk hS hord r q).symm = circleTransport W m hk hS hord q r :=
  PathTheory.transport_symm (D := withCircles ha hb hx) _ hk hS hord r q

/-- The identifications are carried along for paths over the surfaces of their images. -/
theorem circleTransport_datum_comp_circleCarry {Y Z : MarkedSurface Q.Surface}
    (r : CirclePath S' ha' hb' hx' Y) (q : CirclePath S' ha' hb' hx' Z)
    (h : IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) Φ (hd.datum hm r) r)
    (h' : IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) Φ (hd.datum hm q) q) :
    (circleTransport W m hk hS hord (hd.datum hm r) (hd.datum hm q)).hom ≫
        circleCarry m m' h' hW =
      circleCarry m m' h hW ≫ (circleTransport W' m' hk' hS' hord' r q).hom := by
  have hc : ∀ {Y : MarkedSurface Q.Surface} (r : CirclePath S' ha' hb' hx' Y),
      IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) Φ (hd.datum hm r) r :=
    isCarried_datum hd hm hS
  refine pathDatum_induction (D := withCircles ha' hb' hx') hk' hS' hord' (R := fun r q =>
    (circleTransport W m hk hS hord (hd.datum hm r) (hd.datum hm q)).hom ≫
        circleCarry m m' (hc q) hW =
      circleCarry m m' (hc r) hW ≫ (circleTransport W' m' hk' hS' hord' r q).hom)
    (fun {Y Z r q} e => ?_) (fun {X Y Z r q p} e e' => ?_) (fun {Y} r q => ?_)
    (fun {c r} hr => ?_) r q
  · have := inv_comp_eq_comp_inv e
    rwa [← Iso.symm_hom, ← Iso.symm_hom, circleTransport_symm, circleTransport_symm] at this
  · rw [← circleTransport_trans W m hk (hd.datum hm r) (hd.datum hm q) (hd.datum hm p),
      ← circleTransport_trans W' m' hk' r q p]
    exact ((CommSq.mk e).horiz_comp ⟨e'⟩).w
  · rw [circleTransport_eq_pathIso W m hk (hS' := hord.isDiscSetting hS) (hd.datum hm r)
      (hd.datum hm q), circleTransport_eq_pathIso W' m' hk' (hS' := hord'.isDiscSetting hS') r q]
    exact pathIso_comp_circleCarry _ _ _ _ _ _
  · have hr' : ∀ t₀, IsContinuousDatum (D := withCircles ha hb hx)
        (fun t => markedThrough hd.surface (c (t₀ + t))) fun t => hd.datum hm (r (t₀ + t)) :=
      fun t₀ => by
        obtain ⟨A, q, e, hq⟩ := hr t₀
        exact ⟨(hd.exists_data A).choose, fun t => (hd.datum hm ⟨A, q t⟩).2,
          funext fun t => congrArg (hd.datum hm) (congrFun e t),
          (hd.exists_data A).choose_spec.2 _ _ hq⟩
    exact comp_eq_comp_of_sigmaHom (exists_circleTransport_eq (P := P) (ha := ha) (hb := hb)
        (hx := hx) (c := fun t => markedThrough hd.surface (c t))
        (r := fun t => hd.datum hm (r t)) hr') (exists_circleTransport_eq (P := Q) (ha := ha')
        (hb := hb') (hx := hx') hr) ((isLocallyConstant_circleCarry hk (hord.isDiscSetting hS)
        hk' (hord'.isDiscSetting hS') hc hr).apply_eq_of_preconnectedSpace 0 1)

/-- The identification with a copy of a path is the identity. -/
theorem circleTransport_eq_eqToIso {Y Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Y}
    {q : CirclePath S ha hb hx Z} (h : IsCopy r.2.1 q.2.1) :
    ∃ e, circleTransport W m hk hS hord r q = eqToIso e :=
  isIdentity_of_isCopy (D := withCircles ha hb hx) hk hS hord h

/-- **The identifications of all paths** are carried along. -/
theorem circleTransport_comp_circleCarry {Y Z : MarkedSurface P.Surface}
    {r : CirclePath S ha hb hx Y} {q : CirclePath S ha hb hx Z} {Y' Z' : MarkedSurface Q.Surface}
    {r' : CirclePath S' ha' hb' hx' Y'} {q' : CirclePath S' ha' hb' hx' Z'} (h : IsCarried Φ r r')
    (h' : IsCarried Φ q q') :
    (circleTransport W m hk hS hord r q).hom ≫ circleCarry m m' h' hW =
      circleCarry m m' h hW ≫ (circleTransport W' m' hk' hS' hord' r' q').hom := by
  have hc : ∀ {Y : MarkedSurface Q.Surface} (r : CirclePath S' ha' hb' hx' Y),
      IsCarried (S := S) (ha := ha) (hb := hb) (hx := hx) Φ (h.diagram.datum h.mem r) r :=
    isCarried_datum h.diagram h.mem hS
  have t := circleTransport_trans W m hk (hS := hS) (hord := hord) r q
    (h.diagram.datum h.mem q')
  rw [← circleTransport_trans W m hk (hS := hS) (hord := hord) r (h.diagram.datum h.mem r')
    (h.diagram.datum h.mem q')] at t
  exact comp_eq_comp_of_eqToIso t (circleTransport_eq_eqToIso h.isCopy)
    (circleTransport_eq_eqToIso h'.isCopy) (h.circleCarry_eq_of_isCopy hk (hc r') h.isCopy)
    (h'.circleCarry_eq_of_isCopy hk (hc q') h'.isCopy)
    (circleTransport_datum_comp_circleCarry r' q' (hc r') (hc q'))

end RefinedNotions.SignedNaturality
