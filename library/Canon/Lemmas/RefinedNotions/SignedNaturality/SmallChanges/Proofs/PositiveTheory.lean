/-
The signed groups of regular paths near joined paths of positive index.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.NearIdentities
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.JoinedPaths

/-!
# The signed groups near paths without low discs

Along a curve of marked surfaces let a path without low discs for the hat flavour vary continuously.
The regular paths near the members of the curve all have one signed complex, and their isomorphisms
with the paths near another curve are constant.  So the theory of the regular paths is constant near
paths of positive index.

## Main results

* `RefinedNotions.SignedNaturality.exists_surfaceComplex_near`: the complexes.
* `RefinedNotions.SignedNaturality.exists_changeIso_near`: the isomorphisms.
* `RefinedNotions.SignedNaturality.isPositivelyContinuous_signedTheory`: the theory.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A morphism followed by an identity. -/
theorem sigmaHom_comp_eqToIso {C : Type*} [Category C] {A B B' : C} (φ : A ⟶ B) (e : B = B') :
    sigmaHom (φ ≫ (eqToIso e).hom) = sigmaHom φ := by
  subst e
  simp

/-- The identifications of nearby surfaces for a small translate are some for the diagram. -/
def nearbyOfTranslate {D : PointedDiagram} {A : AnalyticData D} (U : UpperTranslate A ∅)
    {c : ℝ → MarkedSurface D.Surface} (T : NearbyMulti U.data c) :
    NearbyMulti (M := twoFamilies D) (twoFamiliesData A) c where
  time := T.time
  support := T.support
  map := T.map
  contDiff_time := T.contDiff_time
  time_eq := T.time_eq
  support_subset := T.support_subset.trans (image_mono U.nearDiagonal_subset)
  isTrivialisedFamily :=
    { T.isTrivialisedFamily with
      invariant := fun a _ => (markedData (c (T.time a)) A).toNearlySymmetricData.metric_mul_I
      area_eq := fun a _ => metric_markedData_trans A (c 0) (c (T.time a)) }

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} {W : C(D.Surface, Circle)} {m : Fin D.k}
  {S : Set D.Generator} (H : HasTranslateIsos W m S) (hk : D.k = 1) (hS : IsDiscSetting D .hat S)
  {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {P : ∀ t, SurfacePath D (c t)}
  (hP : IsContinuousCurve A.nearDiagonal c P) (hA : ∀ t, (markedData (c t) A).IsPath (P t))
  (hlow : HasNoLowHatDiscs S m (c 0) (P 0))
include H hP hA hlow

/-- There is a regular path `Q` such that every regular path near a member of the curve has the
complex of some regular path near `Q`. -/
theorem exists_isSurfaceRegular_near
    (T : NearbyMulti (M := twoFamilies D) (twoFamiliesData A) c) :
    ∃ Q : SurfacePath D (c 0), IsSurfaceRegular A Q ∧ ∀ O ∈ 𝓝 Q, ∀ᶠ a in 𝓝 0,
      ∀ᶠ p in 𝓝 (P (T.time a)), ∀ h : IsSurfaceRegular A p, ∃ q, pullbackPath (T.map a) q ∈ O ∧
        ∃ g : IsSurfaceRegular A q, surfaceComplex D W m S q = surfaceComplex D W m S p ∧
          ∃ e, changeIso (W := W) (m := m) hk hS g h = eqToIso e := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨O, hO, h⟩ := exists_nhds_changeIso_eq_eqToIso H hk hS (hA 0) hlow
    T.support_subset T.isTrivialisedFamily
  obtain ⟨O₁, hO₁, hopen, hmem⟩ := mem_nhds_iff.1 hO
  obtain ⟨Q, hQO, hQ, -⟩ := exists_isSurfaceRegular_pair (hA 0) (hA 0) (hopen.mem_nhds hmem)
  refine ⟨Q, hQ, fun O' hO' => ?_⟩
  filter_upwards [h, T.eventually_exists_isRegularPath hP.isSurfaceFamily (i := 0) (j := 1)
    (by decide) hp ENNReal.ofNat_ne_top hQ.path (inter_mem (hopen.mem_nhds hQO) hO'),
    eventually_nhds_pullbackPath_mem (M := twoFamilies D) T subset_rfl hP (fun t => (hA t).1) hO]
    with a h ⟨q, hq, hqO⟩ ha
  filter_upwards [ha] with p hp hpr
  exact ⟨q, hqO.2, hq, h q p (hO₁ hqO.1) (hp hpr.path.1) hq hpr⟩

include hk hS in
/-- **The complexes near a path without low discs**, along a curve of marked surfaces, are equal. -/
theorem exists_surfaceComplex_near : ∃ Z : ClassComplex, ∀ᶠ t in 𝓝 0, ∀ᶠ p in 𝓝 (P t),
    IsSurfaceRegular A p → surfaceComplex D W m S p = Z := by
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := twoFamiliesData A) hP.isSurfaceFamily
  obtain ⟨Q, hQ, h⟩ := exists_isSurfaceRegular_near H hk hS hP hA hlow T
  obtain ⟨O, hO, h'⟩ := exists_nhds_haveSameDiscs (M := twoFamilies D) T (i := 0) (j := 1)
    (by decide) hk hS (isLowPath_of_isRegularPath hQ _)
  set good : ℝ → Prop := fun t => ∀ᶠ p in 𝓝 (P t), IsSurfaceRegular A p →
    surfaceComplex D W m S p = surfaceComplex D W m S Q
  refine ⟨surfaceComplex D W m S Q, show ∀ᶠ t in 𝓝 0, good t from ?_⟩
  filter_upwards [h O hO, h', T.time_eq] with a ha ha' hta
  rw [← hta]
  filter_upwards [ha] with p hp hpr
  obtain ⟨q, hq, g, e, -⟩ := hp hpr
  exact e.symm.trans ((ha' q g hq).surfaceComplex_eq (by decide) W m)

/-- **The isomorphisms near a path without low discs**, along a curve of marked surfaces, are
constant. -/
theorem exists_changeIso_near {q : ∀ t, LowPath A 3 S (c t)}
    (hq : IsContinuousCurve A.nearDiagonal c fun t => (q t).1) :
    ∃ (Z : SignedGroup) (e : (surfaceComplex D W m S (q 0).1).group ≅ Z), ∀ᶠ t in 𝓝 0,
      ∀ᶠ p in 𝓝 (q t).1 ×ˢ 𝓝 (P t), ∀ (h : IsSurfaceRegular A p.1) (h' : IsSurfaceRegular A p.2),
        sigmaIso (changeIso (W := W) (m := m) hk hS h h') = sigmaIso e := by
  have hc := hq.isSurfaceFamily
  obtain ⟨U⟩ := nonempty_translate A hk
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := U.data) hc
  obtain ⟨Q, hQ, h⟩ := exists_isSurfaceRegular_near H hk hS hP hA hlow (nearbyOfTranslate U T)
  obtain ⟨e, _, O, hO, O', hO', h₁⟩ := H.exists_nhds_change hk hS U hc T (q 0)
    ⟨Q, isPath_surfaceData_iff.1 hQ.path, isLowRegular_of_isRegularPath hQ _⟩
  set good : ℝ → Prop := fun t => ∀ᶠ p in 𝓝 (q t).1 ×ˢ 𝓝 (P t), ∀ (h : IsSurfaceRegular A p.1)
    (h' : IsSurfaceRegular A p.2), sigmaIso (changeIso (W := W) (m := m) hk hS h h') =
      sigmaIso (asIso e)
  refine ⟨_, asIso e, show ∀ᶠ t in 𝓝 0, good t from ?_⟩
  filter_upwards [h₁, eventually_nhds_pullbackPath_mem (M := U.multi) T U.nearDiagonal_subset hq
    (fun t => (q t).2.1.1) hO, h O' hO', T.time_eq] with a h₁ hn hn' hta
  rw [← hta]
  filter_upwards [hn.prod_mk hn'] with p hp g g'
  obtain ⟨q', hq', k, -, e', he⟩ := hp.2 g'
  refine sigmaIso_eq_of_sigmaHom_eq (Eq.trans ?_ (h₁ p.1 q' g k (hp.1 g.path.1) hq' _
    (isSurfaceChange_changeIso hk hS g k)))
  rw [← H.comp_change hk hS (isSurfaceChange_changeIso hk hS g k)
    (isSurfaceChange_changeIso hk hS k g') (isSurfaceChange_changeIso hk hS g g'), he]
  exact sigmaHom_comp_eqToIso _ e'

omit hP hA hlow in
/-- **The theory of the regular paths** is constant near paths of positive index. -/
theorem isPositivelyContinuous_signedTheory (hord : HasDomainOrder D S) :
    (signedTheory H hk hS).IsPositivelyContinuous where
  toIsContinuous := isContinuous_signedTheory H hk hS hord
  exists_common_near r r' h _ hO := exists_isSurfaceRegular_pair r.2.1 (h ▸ r'.2.1) hO
  exists_change_near hq _ hP hA hpos :=
    exists_changeIso_near H hk hS hP hA (.of_isPositivePath hpos) hq

end RefinedNotions.SignedNaturality
