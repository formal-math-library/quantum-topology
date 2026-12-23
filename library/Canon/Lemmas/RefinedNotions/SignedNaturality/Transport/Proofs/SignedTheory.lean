/-
The theory of the regular paths of two families of circles, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.TranslateHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedPlainNecks

/-!
# The theory of regular paths with signs

The signed strips of any two regular paths of a pointed diagram over a marked surface make an
isomorphism of the groups of the paths.  It does not depend on the data, these isomorphisms compose,
and along curves of marked surfaces they are locally constant.  So the groups are a theory of
regular paths, and extend to all paths.

## Main definitions

* `RefinedNotions.SignedNaturality.signedTheory`: the theory.

## Main results

* `RefinedNotions.SignedNaturality.HasTranslateIsos.eq_change`: the isomorphisms are unique.
* `RefinedNotions.SignedNaturality.isContinuous_signedTheory`: they extend to all paths.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Equal isomorphisms. -/
theorem sigmaIso_eq_of_sigmaHom_eq {C : Type*} [Category C] {A B A' B' : C} {e : A ≅ B}
    {e' : A' ≅ B'} (h : sigmaHom e.hom = sigmaHom e'.hom) : sigmaIso e = sigmaIso e' := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  rw [Iso.ext (eq_of_heq h₂)]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} {W : C(D.Surface, Circle)} {m : Fin D.k}
  {S : Set D.Generator} {X : MarkedSurface D.Surface} {A A' : AnalyticData D}
  {P P' P'' : SurfacePath D X}

/-- Paths that are regular for two data are regular for data with the union of their open sets. -/
theorem isSurfaceRegular_union {B : AnalyticData D}
    (hV : B.nearDiagonal = A.nearDiagonal ∪ A'.nearDiagonal) (hg : B.metric = A.metric)
    (h : IsSurfaceRegular A P) (h' : IsSurfaceRegular A' P) : IsSurfaceRegular B P :=
  isRegularPath_of_isNearlySymmetricPathFor h (isPath_surfaceData_iff.2
    (isPath_union hV hg (isPath_surfaceData_iff.1 h.path) (isPath_surfaceData_iff.1 h'.path)))

/-- Changes of paths for data with a larger open set. -/
theorem IsSurfaceChange.of_subset {B : AnalyticData D} (hV : A.nearDiagonal ⊆ B.nearDiagonal)
    (hg : B.metric = A.metric)
    {φ : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S P').group}
    (h : IsSurfaceChange W m S B P P' φ) : IsSurfaceChange W m S A P P' φ := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, IsRegularJoining.of_pair (M := twoFamilies D) (i := 0) (j := 1) (hij := by decide)
    (Δ := twoFamiliesData A) hg.symm hV hK, h⟩

variable (H : HasTranslateIsos W m S) (hk : D.k = 1) (hS : IsDiscSetting D .hat S)
include H hk hS

/-- Changes of paths are equal for two data with one open set. -/
theorem HasTranslateIsos.eq_change_of_eq (hA : A'.nearDiagonal = A.nearDiagonal)
    {φ φ' : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S P').group}
    (hφ : IsSurfaceChange W m S A P P' φ) (hφ' : IsSurfaceChange W m S A' P P' φ') : φ = φ' := by
  obtain ⟨K, hK, -⟩ := id hφ
  obtain ⟨K', hK', -⟩ := id hφ'
  obtain ⟨Z, θ, hθ⟩ := H.exists_anchor hk hS hA X
  obtain ⟨_, h⟩ := hθ P hK.bot hK'.bot
  exact (cancel_epi _).1 ((h P' hK.top hK'.top φ (.inl hφ)).trans
    (h P' hK.top hK'.top φ' (.inr hφ')).symm)

/-- **Changes of paths are unique**, for any two data. -/
theorem HasTranslateIsos.eq_change
    {φ φ' : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S P').group}
    (hφ : IsSurfaceChange W m S A P P' φ) (hφ' : IsSurfaceChange W m S A' P P' φ') : φ = φ' := by
  obtain ⟨K, hK, -⟩ := id hφ
  obtain ⟨K', hK', -⟩ := id hφ'
  obtain ⟨B, -, hV, hg, -⟩ :=
    A.exists_refinement_union A'.toNearlySymmetricData A'.disjoint_closure
  obtain ⟨B', -, hV', hg', -⟩ :=
    A'.exists_refinement_union A.toNearlySymmetricData A.disjoint_closure
  obtain ⟨ψ, hψ⟩ := exists_isSurfaceChange hk hS W m
    (isSurfaceRegular_union hV hg hK.bot hK'.bot) (isSurfaceRegular_union hV hg hK.top hK'.top)
  obtain ⟨ψ', hψ'⟩ := exists_isSurfaceChange hk hS W m
    (isSurfaceRegular_union hV' hg' hK'.bot hK.bot) (isSurfaceRegular_union hV' hg' hK'.top hK.top)
  rw [H.eq_change_of_eq hk hS rfl hφ (hψ.of_subset (hV ▸ subset_union_left) hg),
    H.eq_change_of_eq hk hS rfl hφ' (hψ'.of_subset (hV' ▸ subset_union_left) hg'),
    H.eq_change_of_eq hk hS (by rw [hV, hV', union_comm]) hψ hψ']

/-- **Changes of paths compose.** -/
theorem HasTranslateIsos.comp_change
    {φ : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S P').group}
    {ψ : (surfaceComplex D W m S P').group ⟶ (surfaceComplex D W m S P'').group}
    {χ : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S P'').group}
    (hφ : IsSurfaceChange W m S A P P' φ) (hψ : IsSurfaceChange W m S A P' P'' ψ)
    (hχ : IsSurfaceChange W m S A P P'' χ) : φ ≫ ψ = χ := by
  obtain ⟨K, hK, -⟩ := id hφ
  obtain ⟨K', hK', -⟩ := id hψ
  obtain ⟨Z, θ, hθ⟩ := H.exists_anchor hk hS (A := A) rfl X
  obtain ⟨_, h⟩ := hθ P hK.bot hK.bot
  refine (cancel_epi (θ P hK.bot hK.bot)).1 ?_
  rw [← Category.assoc, h P' hK.top hK.top φ (.inl hφ), h P'' hK'.top hK'.top χ (.inl hχ)]
  exact (hθ P' hK.top hK.top).2 P'' hK'.top hK'.top ψ (.inl hψ)

omit H in
/-- The isomorphism of two regular paths. -/
def changeIso (h : IsSurfaceRegular A P) (h' : IsSurfaceRegular A P') :
    (surfaceComplex D W m S P).group ≅ (surfaceComplex D W m S P').group :=
  @asIso _ _ _ _ _ ((exists_isSurfaceChange hk hS W m h h').choose_spec.isIso hk hS)

omit H in
/-- It is the change of the paths. -/
theorem isSurfaceChange_changeIso (h : IsSurfaceRegular A P) (h' : IsSurfaceRegular A P') :
    IsSurfaceChange W m S A P P' (changeIso hk hS h h').hom :=
  (exists_isSurfaceChange hk hS W m h h').choose_spec

/-- Along curves of marked surfaces the isomorphisms of regular paths are locally constant. -/
theorem HasTranslateIsos.exists_eventually_changeIso {c : ℝ → MarkedSurface D.Surface}
    {r r' : ∀ t, LowPath A 3 S (c t)} (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1)
    (hr' : IsContinuousCurve A.nearDiagonal c fun t => (r' t).1) :
    ∃ e : (surfaceComplex D W m S (r 0).1).group ≅ (surfaceComplex D W m S (r' 0).1).group,
      ∀ᶠ t in 𝓝 0, ∀ᶠ q in 𝓝 (r t).1 ×ˢ 𝓝 (r' t).1, ∀ (h : IsSurfaceRegular A q.1)
        (h' : IsSurfaceRegular A q.2),
          sigmaIso (changeIso (W := W) (m := m) hk hS h h') = sigmaIso e := by
  obtain ⟨e, _, he⟩ := H.exists_eventually_change hk hS hr hr'
  refine ⟨asIso e, ?_⟩
  filter_upwards [he] with t ht
  filter_upwards [ht] with q hq h h'
  exact sigmaIso_eq_of_sigmaHom_eq (hq h h' _ (isSurfaceChange_changeIso hk hS h h'))

/-- **The theory of the regular paths** of a diagram: the groups of the signed complexes. -/
def signedTheory : RegularTheory S SignedGroup where
  obj P := (surfaceComplex D W m S P).group
  IsRegular A _ P := IsSurfaceRegular A P
  exists_isRegular {X A} r O hO := by
    obtain ⟨P, hP, h⟩ := exists_isSurfaceRegular_forall (A := fun _ : Unit => A) (B := A)
      (fun _ => subset_rfl) r.2.1 (fun _ => r.2.1) hO
    exact ⟨P, hP, h ()⟩
  exists_common X A A' A'' := by
    obtain ⟨P, hP⟩ := exists_isSurfaceRegular_common ![A, A', A''] X
    exact ⟨P, hP 0, hP 1, hP 2⟩
  change h h' := changeIso hk hS h h'
  change_trans h h' h'' := Iso.ext (H.comp_change hk hS (isSurfaceChange_changeIso hk hS h h')
    (isSurfaceChange_changeIso hk hS h' h'') (isSurfaceChange_changeIso hk hS h h''))
  change_eq h h' g g' := Iso.ext (H.eq_change hk hS (isSurfaceChange_changeIso hk hS h h')
    (isSurfaceChange_changeIso hk hS g g'))
  exists_change_eq r r' := by
    obtain ⟨e, he⟩ := H.exists_eventually_changeIso hk hS (isContinuousCurve_const r.2.1)
      (r := fun _ => r) (r' := fun _ => r') (isContinuousCurve_const r'.2.1)
    exact ⟨e, he.self_of_nhds⟩

/-- The isomorphisms of regular paths extend to all paths and marked surfaces. -/
theorem isContinuous_signedTheory (hord : HasDomainOrder D S) :
    (signedTheory H hk hS).IsContinuous where
  exists_common A A' _ hc := exists_isContinuousCurve_common A A' hk hS.closed hord hc
  eventually_change_eq hr hr' := H.exists_eventually_changeIso hk hS hr hr'

end RefinedNotions.SignedNaturality
