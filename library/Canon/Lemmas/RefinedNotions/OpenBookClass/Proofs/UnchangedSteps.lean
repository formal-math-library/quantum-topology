/-
Small changes of the paths do not change the complexes of related circles in the hat flavour.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ConstantStrips
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.NearbyRules
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.UnchangedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.HatDatum
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.CommonPaths

/-!
# Small changes in the system of related circles

Two paths over marked surfaces may be joined by continuous curves of paths without low discs for the
hat flavour.  Then the regular paths near one end have the same complexes in the hat flavour as
those near the other, and in the transitive system of related families of circles the identification
is the identity of the chains.

## Main definitions

* `RefinedNotions.OpenBookClass.HasThirdCircles`: strong circles for the data.
* `RefinedNotions.OpenBookClass.IsUnchangedNear`: the regular paths near two paths are unchanged.

## Main result

* `RefinedNotions.OpenBookClass.isUnchangedNear_of_isJoined`: joined paths.
-/

open CategoryTheory Set Function Filter Metric HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open RefinedNotions.SignedNaturality (HasNoLowHatDiscs HatDatum SurfacePath)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- Near every common path of two data there is one that is regular in low index. -/
theorem exists_common_mem {D : PointedDiagram} (S : Set D.Generator) {X : MarkedSurface D.Surface}
    {A A' : AnalyticData D} {P : SurfacePath D X} (hA : (markedData X A).IsPath P)
    (hA' : (markedData X A').IsPath P) {O : Set (SurfacePath D X)} (hO : O ∈ 𝓝 P) :
    ∃ q ∈ O, (markedData X A).IsPath q ∧ (markedData X A').IsPath q ∧
      IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) q := by
  set B := segmentData (markedData X A) (markedData X A') 0
  obtain ⟨q, ⟨hq, hqA, hqA'⟩, hqB, -, hlow⟩ := exists_mem_of_holdsForGenericPath
    B.toNearlySymmetricData (holdsForGenericPath_isLowRegular B (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top (markedGenerator D X '' S))
    (isNearlySymmetricPathFor_union_segment hA hA' 0) (inter_mem hO (inter_mem
      (eventually_isPath_of_subset (A := (markedData X A).toNearlySymmetricData)
        (B := B.toNearlySymmetricData) subset_union_left hA)
      (eventually_isPath_of_subset (A := (markedData X A').toNearlySymmetricData)
        (B := B.toNearlySymmetricData) subset_union_right hA')))
  exact ⟨q, hq, hqA hqB, hqA' hqB, hlow⟩

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E}

/-- There is a third family of circles that makes a strong pair with the lower circles of the vertex
`v`, with data of the three families that serve for the paths of the data `A`. -/
def HasThirdCircles (v : CircleVertex m .hat S Q a₀ b₀)
    (A : AnalyticData (withCircles v.isLower v.isUpper v.crosses)) : Prop :=
  ∃ b : CircleFamily E, AreEquivalentFamilies (E.w m) b₀ b ∧
    Q .hat ![v.lower, v.upper, b] {0} {1, 2} ∧ Q .minus ![v.lower, b] {0} {1} ∧
    ∃ (h : AreFamilies E ![v.lower, v.upper, b]) (Δ : MultiAnalyticData h.multi),
      Δ.nearDiagonal ⊆ A.nearDiagonal ∧ ∀ (Z : MarkedSurface E.Surface)
        (J : SurfacePath (withCircles v.isLower v.isUpper v.crosses) Z),
        (markedData (D := withCircles v.isLower v.isUpper v.crosses) Z A).IsPath J →
          (markedData (D := withCircles v.isLower v.isUpper v.crosses) Z
            (Δ.pairData 0 1 (by decide))).IsPath J

variable (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (v : CircleVertex m .hat S Q a₀ b₀) {X Y Z : MarkedSurface E.Surface}

/-- Near the paths `P` and `P'` of two data the complexes of regular paths are identified by the
identity of the chains. -/
def IsUnchangedNear (A A' : AnalyticData (withCircles v.isLower v.isUpper v.crosses))
    (P : SurfacePath (withCircles v.isLower v.isUpper v.crosses) X)
    (P' : SurfacePath (withCircles v.isLower v.isUpper v.crosses) Y) : Prop :=
  ∃ O ∈ 𝓝 P, ∃ O' ∈ 𝓝 P', ∀ (r : LowPath A 3 {x | x.1 ∈ S v.lower v.upper} X)
    (r' : LowPath A' 3 {x | x.1 ∈ S v.lower v.upper} Y), r.1 ∈ O → r'.1 ∈ O' →
      IsUnchanged hQ hR v ⟨A, r⟩ ⟨A', r'⟩

variable {hQ hR v} {A A' A'' : AnalyticData (withCircles v.isLower v.isUpper v.crosses)}
  {P : SurfacePath (withCircles v.isLower v.isUpper v.crosses) X}
  {P' : SurfacePath (withCircles v.isLower v.isUpper v.crosses) Y}
  {P'' : SurfacePath (withCircles v.isLower v.isUpper v.crosses) Z}

/-- The order of the two does not matter. -/
theorem IsUnchangedNear.symm (h : IsUnchangedNear hQ hR v A A' P P') :
    IsUnchangedNear hQ hR v A' A P' P := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  exact ⟨O', hO', O, hO, fun r r' hr hr' => (h r' r hr' hr).symm⟩

/-- The relation is transitive. -/
theorem IsUnchangedNear.trans (h : IsUnchangedNear hQ hR v A A' P P')
    (hP' : (markedData (D := withCircles v.isLower v.isUpper v.crosses) Y A').IsPath P')
    (h' : IsUnchangedNear hQ hR v A' A'' P' P'') : IsUnchangedNear hQ hR v A A'' P P'' := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  obtain ⟨O₁, hO₁, O₂, hO₂, h'⟩ := h'
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem (D := withCircles v.isLower v.isUpper v.crosses)
    {x | x.1 ∈ S v.lower v.upper} hP' (inter_mem hO' hO₁)
  exact ⟨O, hO, O₂, hO₂, fun r r' hr hr' => (h r q hr hq).trans (h' q r' hq' hr')⟩

variable (hQ v) in
include hQ in
/-- The discs of the circles of a vertex. -/
theorem isDiscSetting_vertex : IsDiscSetting (withCircles v.isLower v.isUpper v.crosses) .hat
    {x | x.1 ∈ S v.lower v.upper} :=
  (hQ.isSided v.isSetting).isDiscSetting (i := 0) (j := 1) (by simp) (by simp)

/-- Paths over one surface with the identity as class of continuation maps are unchanged. -/
theorem isUnchanged_of_pathIso {r r' : CirclePath S v.isLower v.isUpper v.crosses X} {hk hS}
    (h : ∃ h, (pathIso (D := withCircles v.isLower v.isUpper v.crosses) m .hat hk hS r r').hom =
      VariableComplex.homMk (C := circleComplex m .hat r) (C' := circleComplex m .hat r')
        (LinearMap.id (R := ZMod 2)
          (M := {x : (withCircles v.isLower v.isUpper v.crosses).Generator |
            x.1 ∈ S v.lower v.upper} × Flavour.hat.levels →₀ ZMod 2)) h) :
    IsUnchanged hQ hR v r r' :=
  h.imp fun _ h => (vertexIso_eq_pathIso hQ hR { v with surface := X, path := r } r').trans h

/-- Other data of one path. -/
theorem isUnchanged_data (r : CirclePath S v.isLower v.isUpper v.crosses X)
    (h : (markedData (D := withCircles v.isLower v.isUpper v.crosses) X A).IsPath r.2.1) :
    IsUnchanged hQ hR v r ⟨A, r.2.1, h, r.2.2.2⟩ :=
  isUnchanged_of_pathIso ⟨.id, congrArg Iso.hom
    (pathIso_data (D := withCircles v.isLower v.isUpper v.crosses) m .hat
      (hQ.isSided v.isSetting).choose_spec.one (isDiscSetting_vertex hQ v) r h)⟩

section Curve

variable {c : ℝ → MarkedSurface E.Surface}
  {P : ∀ t, SurfacePath (withCircles v.isLower v.isUpper v.crosses) (c t)}

/-- **One triangle map near a path without low discs**: over each surface of a continuous curve near
the time zero there is a regular path with the same discs and the same triangle map to continuous
paths of the third circles, from which the paths near those of the curve are unchanged. -/
theorem exists_eventually_isUnchanged {b : CircleFamily E}
    (h₁ : Q .hat ![v.lower, v.upper, b] {0} {1, 2}) (h : AreFamilies E ![v.lower, v.upper, b])
    {Δ : MultiAnalyticData h.multi} (hP : IsContinuousCurve Δ.nearDiagonal c P)
    (hA : ∀ t, (markedData (D := withCircles v.isLower v.isUpper v.crosses) (c t)
      (Δ.pairData 0 1 (by decide))).IsPath (P t))
    (hlow : HasNoLowHatDiscs (D := withCircles v.isLower v.isUpper v.crosses)
      {x | x.1 ∈ S v.lower v.upper} m (c 0) (P 0))
    {q : ∀ t, LowPath (D := h.multi.pair 0 2 (by decide)) (Δ.pairData 0 2 (by decide)) 3
      (h.gens S 0 2) (c t)} (hq : IsContinuousCurve Δ.nearDiagonal c fun t => (q t).1) :
    ∃ φ, ∃ κ : _ → _ → ZMod 2, ∀ᶠ t in 𝓝 0,
      ∃ r : LowPath (D := withCircles v.isLower v.isUpper v.crosses)
        (Δ.pairData 0 1 (by decide)) 3 {x | x.1 ∈ S v.lower v.upper} (c t),
      IsUpperRule (M := h.multi) (i := 0) (j := 1) (l := 2) (by decide) m .hat (h.gens S) (c t) Δ
        r.1 (q t).1 φ ∧
      (∀ x y, markedCount (D := withCircles v.isLower v.isUpper v.crosses) m
        {x | x.1 ∈ S v.lower v.upper} (c t) r.1 x y 0 = κ x y) ∧
      ∃ O ∈ 𝓝 (P t), ∀ r' : CirclePath S v.isLower v.isUpper v.crosses (c t),
        (markedData (D := withCircles v.isLower v.isUpper v.crosses) (c t)
          (Δ.pairData 0 1 (by decide))).IsPath r'.2.1 → r'.2.1 ∈ O →
            IsUnchanged hQ hR v r' ⟨Δ.pairData 0 1 (by decide), r⟩ := by
  have hij : (0 : Fin 3) ≠ 1 := by decide
  have hjl : (1 : Fin 3) ≠ 2 := by decide
  have H₁ := hQ.isSided h₁
  have hc := hP.isSurfaceFamily
  obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) hc
  have hS := isDiscSetting_vertex hQ v
  obtain ⟨O, hO, hid⟩ := exists_nhds_pathIso_hom_eq_id
    (D := withCircles v.isLower v.isUpper v.crosses) (A := Δ.pairData 0 1 hij)
    (hk := H₁.choose_spec.one) (hS := hS) (hA 0) hlow F.support_subset F.isTrivialisedFamily
  obtain ⟨φ, κ, hφ⟩ := exists_eventually_isUpperRule (i := 0) (j := 1) (l := 2) (hjl := hjl)
    (m := m) (S := h.gens S) F hc
    (H₁.choose_spec.isTopCorner (l := 2) (by simp) hjl (by simp) (by simp)) hij (by decide) hS
    ((isNearlySymmetricPathFor_markedMultiData (c 0) Δ hij).2 (hA 0)) hO hq
  refine ⟨φ, κ, F.eventually_of ?_⟩
  filter_upwards [hid, hφ, hP.tendsto F.time F.support F.map _ _ F.contDiff_time F.time_eq
    F.support_subset F.isTrivialisedFamily (interior_mem_nhds.2 hO)]
    with a hid ⟨r, hr, hrO, hrφ, hrκ⟩ hPa
  have hrp := (isNearlySymmetricPathFor_markedMultiData (c (F.time a)) Δ hij).1 hr.path
  obtain ⟨O', hO', h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (tendsto_pullbackPath (F.map a) (hA (F.time a)).1 (mem_interior_iff_mem_nhds.1 hPa))
  exact ⟨⟨r, hrp, (isLowPath_of_isRegularPath hr _).low⟩, hrφ, hrκ, O', hO', fun r' hr' hO =>
    isUnchanged_of_pathIso (hid r' ⟨_, _⟩ hr' hrp (h' ⟨hO, hr'.1⟩) hrO)⟩

/-- **Near a path without low discs** the complexes are unchanged along continuous curves. -/
theorem eventually_isUnchangedNear (H : HasThirdCircles v A)
    (hP : IsContinuousCurve A.nearDiagonal c P)
    (hA : ∀ t, (markedData (D := withCircles v.isLower v.isUpper v.crosses) (c t) A).IsPath (P t))
    (hlow : HasNoLowHatDiscs (D := withCircles v.isLower v.isUpper v.crosses)
      {x | x.1 ∈ S v.lower v.upper} m (c 0) (P 0)) :
    ∀ᶠ t in 𝓝 0, IsUnchangedNear hQ hR v A A (P 0) (P t) := by
  obtain ⟨b, hb, h₁, hs, h, Δ, hΔ, hpath⟩ := H
  have Hs := hQ.isSided hs
  have hb' : IsDiagramFamily E b := h.isDiagramFamily 2
  have hx : CurveFamily.Crosses v.lower b := h.crosses 0 2 (by decide)
  have hst := Hs.isStrong (i := 0) (j := 1) (ha := v.isLower) (hb := hb') (hx := hx) (by simp)
    (by simp)
  obtain ⟨q, hq⟩ := exists_lowPath_family (D := withCircles v.isLower hb' hx)
    (A := Δ.pairData 0 2 (by decide)) (p := 3) (S := {x | x.1 ∈ S v.lower b}) (by norm_num)
    ENNReal.ofNat_ne_top Hs.choose_spec.one (fun x hx y h => (hst.1 x y h).1 hx) hst.2
    hP.isSurfaceFamily (0 : ℝ)
  obtain ⟨δ, hδ, hq⟩ := Metric.eventually_nhds_iff_ball.1 hq
  obtain ⟨φ, κ, hev⟩ := exists_eventually_isUnchanged (hQ := hQ) (hR := hR) h₁ h (hP.mono hΔ)
    (fun t => hpath _ _ (hA t)) hlow (q := q) (hq 0 (mem_ball_self hδ) id contDiff_id rfl)
  obtain ⟨ρ₀, hφ₀, hκ₀, O, hO, h₀⟩ := hev.self_of_nhds
  filter_upwards [hev, ball_mem_nhds 0 hδ] with t ⟨ρ, hφ, hκ, O', hO', h'⟩ ht
  refine ⟨O, hO, O', hO', fun r r' hr hr' => (h₀ ⟨A, r⟩ (hpath _ _ r.2.1) hr).trans
    (IsUnchanged.trans ?_ (h' ⟨A, r'⟩ (hpath _ _ r'.2.1) hr').symm)⟩
  exact isUnchanged_of_isUpperRule hb h₁ hs h (hb' := hb') (hx := hx)
    (q := ⟨Δ.pairData 0 2 (by decide), q 0⟩) (q' := ⟨Δ.pairData 0 2 (by decide), q t⟩)
    (fun x y => (hκ₀ x y).trans (hκ x y).symm) ρ₀.2.1 ρ.2.1 (q 0).2.1 (q t).2.1 hφ₀ hφ
    (isIdentityTransport_of_mem_ball (D := withCircles v.isLower hb' hx) m .hat
      Hs.choose_spec.one hst.1 hst.2 hq ht)

/-- **Curves of paths without low discs** leave the complexes unchanged. -/
theorem isUnchangedNear_of_curve (H : HasThirdCircles v A)
    (hP : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => c (t₀ + t)) fun t => P (t₀ + t))
    (hA : ∀ t, (markedData (D := withCircles v.isLower v.isUpper v.crosses) (c t) A).IsPath (P t))
    {a b : ℝ} (hlow : ∀ t ∈ uIcc a b,
      HasNoLowHatDiscs (D := withCircles v.isLower v.isUpper v.crosses)
        {x | x.1 ∈ S v.lower v.upper} m (c t) (P t)) :
    IsUnchangedNear hQ hR v A A (P a) (P b) := by
  refine isPreconnected_uIcc.induction₂'
    (fun t t' => IsUnchangedNear hQ hR v A A (P t) (P t')) (fun t₀ ht₀ => ?_)
    (fun t t' t'' _ _ _ h h' => h.trans (hA t') h') left_mem_uIcc right_mem_uIcc
  have h := eventually_isUnchangedNear (hQ := hQ) (hR := hR) H (hP t₀) (fun t => hA (t₀ + t))
    (hlow _ (by rwa [add_zero]))
  have h0 : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
    (continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)
  refine eventually_nhdsWithin_of_eventually_nhds ((h0.eventually h).mono fun t ht => ?_)
  have key : ∀ s s', s = t₀ → s' = t → IsUnchangedNear hQ hR v A A (P s) (P s') →
      IsUnchangedNear hQ hR v A A (P t₀) (P t) ∧ IsUnchangedNear hQ hR v A A (P t) (P t₀) := by
    rintro _ _ rfl rfl h
    exact ⟨h, h.symm⟩
  exact key _ _ (add_zero t₀) (add_sub_cancel t₀ t) ht

end Curve

/-- **One path without low discs for two data.** -/
theorem isUnchangedNear_data
    (hA : (markedData (D := withCircles v.isLower v.isUpper v.crosses) X A).IsPath P)
    (hA' : (markedData (D := withCircles v.isLower v.isUpper v.crosses) X A').IsPath P)
    (hlow : HasNoLowHatDiscs (D := withCircles v.isLower v.isUpper v.crosses)
      {x | x.1 ∈ S v.lower v.upper} m X P) : IsUnchangedNear hQ hR v A A' P P := by
  have hk := (hQ.isSided v.isSetting).choose_spec.one
  have hS := isDiscSetting_vertex hQ v
  obtain ⟨O, hO, h⟩ := exists_nhds_pathIso_self_hom_eq_id
    (D := withCircles v.isLower v.isUpper v.crosses) (hk := hk) (hS := hS) hA hlow
  obtain ⟨O', hO', h'⟩ := exists_nhds_pathIso_self_hom_eq_id
    (D := withCircles v.isLower v.isUpper v.crosses) (hk := hk) (hS := hS) hA' hlow
  obtain ⟨q, ⟨hq, hq'⟩, hqA, hqA', hlow⟩ := exists_common_mem
    (D := withCircles v.isLower v.isUpper v.crosses) {x | x.1 ∈ S v.lower v.upper} hA hA'
      (inter_mem hO hO')
  refine ⟨O, hO, O', hO', fun r r' hr hr' => ?_⟩
  exact (isUnchanged_of_pathIso (h ⟨A, r⟩ ⟨A, q, hqA, hlow⟩ r.2.1 hqA hr hq)).trans
    ((isUnchanged_data ⟨A, q, hqA, hlow⟩ hqA').trans
      (isUnchanged_of_pathIso (h' ⟨A', q, hqA', hlow⟩ ⟨A', r'⟩ hqA' r'.2.1 hq' hr')))

variable (hQ hR) in
/-- **Joined paths** have unchanged complexes. -/
theorem isUnchangedNear_of_isJoined (H : ∀ A, HasThirdCircles v A)
    {p q : HatDatum (D := withCircles v.isLower v.isUpper v.crosses)
      {x | x.1 ∈ S v.lower v.upper} m} (h : p.IsJoined q) :
    IsUnchangedNear hQ hR v p.data q.data p.path q.path := by
  induction h with
  | refl => exact isUnchangedNear_data p.isPath p.isPath p.hasNoLowHatDiscs
  | tail _ hstep ih =>
    refine ih.trans (HatDatum.isPath _) ?_
    cases hstep with
    | curve c A P hP hA t t' hlow => exact isUnchangedNear_of_curve (H A) hP hA hlow
    | data X A A' P hA hA' hlow => exact isUnchangedNear_data hA hA' hlow

end RefinedNotions.OpenBookClass
