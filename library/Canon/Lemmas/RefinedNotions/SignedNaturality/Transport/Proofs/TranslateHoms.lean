/-
Changes of the upper circles to small translates determine the changes of paths.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.UpperHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CommonRegularPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.HatTranslates

/-!
# Changes of paths and small translates

Hat tops of a small translate of the upper circles make isomorphisms between the groups of the
regular paths over a marked surface that commute with the changes of paths.  So the changes of two
paths are unique and compose, and along curves of marked surfaces they are locally constant.

## Main definitions

* `RefinedNotions.SignedNaturality.HasTranslateIsos`: all small translates make unique isomorphisms.

## Main results

* `RefinedNotions.SignedNaturality.HasTranslateIsos.exists_anchor`: isomorphisms of one object with the
  groups of all regular paths.
* `RefinedNotions.SignedNaturality.HasTranslateIsos.exists_eventually_change`: changes of paths are
  locally constant.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Sigma

variable {C : Type*} [Category C]

/-- Morphisms with equal composites. -/
theorem sigmaHom_eq_inv_comp {Z A B Z' A' B' : C} {θ : Z ⟶ A} {θ' : Z ⟶ B} {φ : A ⟶ B}
    {e : Z' ⟶ A'} {e' : Z' ⟶ B'} [IsIso e] (h : sigmaHom θ = sigmaHom e)
    (h' : sigmaHom θ' = sigmaHom e') (hφ : θ ≫ φ = θ') : sigmaHom φ = sigmaHom (inv e ≫ e') := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain ⟨h₁', h₂'⟩ := Sigma.mk.inj h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  obtain rfl : B = B' := congrArg Prod.snd h₁'
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₂'
  rw [← hφ, IsIso.inv_hom_id_assoc]

/-- Equal morphisms are isomorphisms together. -/
theorem isIso_of_sigmaHom_eq {A B A' B' : C} {φ : A ⟶ B} {e : A' ⟶ B'}
    (h : sigmaHom φ = sigmaHom e) (hφ : IsIso φ) : IsIso e := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  exact eq_of_heq h₂ ▸ hφ

end Sigma

/-- The paths near those of a continuous curve are near that at the time zero. -/
theorem eventually_nhds_pullbackPath_mem {N : ℕ} {M : MultiDiagram N} {Δ : MultiAnalyticData M}
    {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c)
    {V : Set (SymmetricProductSpace M.Surface M.d)} (hV : Δ.nearDiagonal ⊆ V)
    {r : ∀ t, MarkedPath (M := M) (c t)} (hr : IsContinuousCurve V c r)
    (hac : ∀ t, IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ) (r t)) {O : Set (MarkedPath (M := M) (c 0))}
    (hO : O ∈ 𝓝 (r 0)) : ∀ᶠ a in 𝓝 0, ∀ᶠ P : MarkedPath (M := M) (c (T.time a)) in
      𝓝 (r (T.time a)), IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ) P → pullbackPath (T.map a) P ∈ O := by
  filter_upwards [hr.tendsto T.time T.support T.map _ _ T.contDiff_time T.time_eq
    (T.support_subset.trans (image_mono hV)) T.isTrivialisedFamily (eventually_mem_nhds_iff.2 hO)]
    with a ha
  have h : ∀ᶠ P in 𝓝[{P | IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ) P}] r (T.time a),
    pullbackPath (T.map a) P ∈ O := tendsto_pullbackPath (T.map a) (hac _) ha
  exact eventually_nhdsWithin_iff.1 h

/-- Data of a multi-diagram with another Hermitian metric. -/
def withMetric {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : M.Surface => TangentSpace 𝓘(ℝ, ℂ) x} (hg : IsInvariantI g) : MultiAnalyticData M where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := g
  exists_isNearlySymmetric := by
    obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
    refine ⟨complexStructure (SymmetricProductSpace M.Surface M.d), fun i j => ?_⟩
    obtain ⟨hfin, hoff, hV, hdiag, hB, hT, -⟩ := (hJ i j).1
    exact ⟨⟨hfin, hoff, hV, hdiag, hB, hT, hg⟩,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g⟩
  meetsEveryRegion := Δ.meetsEveryRegion
  w_mem := Δ.w_mem
  disjoint_closure := Δ.disjoint_closure

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram}

section Translate

variable {B : AnalyticData D} (U : UpperTranslate B ∅)

/-- The path `R` of the lower circles and the translate is regular for the data `Δ`. -/
abbrev IsTranslateRegular (Δ : MultiAnalyticData U.multi) {X : MarkedSurface D.Surface}
    (R : SurfacePath D X) : Prop :=
  (markedMultiData (M := U.multi) X Δ).IsRegularPath 3 0 2 (by decide) R

/-- The complex of a path of the lower circles and the translate, on the generators in `G`. -/
abbrev translateComplex (W : C(D.Surface, Circle)) (m : Fin D.k) (G : Set (U.multi.Generator 0 2))
    {X : MarkedSurface D.Surface} (R : SurfacePath D X) : ClassComplex :=
  surfaceComplex (U.multi.pair 0 2 (by decide)) W m G R

/-- The morphism `φ` is a change of the upper circles from the translate to those of the diagram. -/
abbrev IsTranslateHom (W : C(D.Surface, Circle)) (m : Fin D.k) (G : Set (U.multi.Generator 0 2))
    (S : Set D.Generator) (Δ : MultiAnalyticData U.multi) {X : MarkedSurface D.Surface}
    (R P : SurfacePath D X)
    (φ : (translateComplex U W m G R).group ⟶ (surfaceComplex D W m S P).group) : Prop :=
  IsSurfaceUpperHom (M := U.multi) (i := 0) (j := 2) (l := 1) W {0} m (by decide) (by decide)
    (by decide) G S Δ R P φ

/-- For the small translate, over the marked surface `X`, hat tops make exactly one morphism of any
two regular paths. -/
abbrev HasTranslateHoms (W : C(D.Surface, Circle)) (m : Fin D.k) (G : Set (U.multi.Generator 0 2))
    (S : Set D.Generator) (X : MarkedSurface D.Surface) : Prop :=
  (sideRule (M := U.multi) W {0} X).HasUpperHoms (D := markedMulti U.multi X) m (i := 0) (j := 2)
    (l := 1) (by decide) (by decide) (by decide) (markedPoint U.multi X 0 2 '' G)
    (markedPoint U.multi X 0 1 '' S)

variable {U} {A : AnalyticData D} {G : Set (U.multi.Generator 0 2)} {Δ : MultiAnalyticData U.multi}
  {W : C(D.Surface, Circle)} {m : Fin D.k} {S : Set D.Generator} {X : MarkedSurface D.Surface}
  {P P' R : SurfacePath D X}

/-- Changes of the upper circles to a small translate, followed by changes of paths. -/
theorem HasTranslateHoms.comp_change (H : HasTranslateHoms U W m G S X) (hg : Δ.metric = A.metric)
    (hV : Δ.nearDiagonal ⊆ A.nearDiagonal) (hR : IsTranslateRegular U Δ R)
    {θ : (translateComplex U W m G R).group ⟶ (surfaceComplex D W m S P).group}
    {θ' : (translateComplex U W m G R).group ⟶ (surfaceComplex D W m S P').group}
    (hθ : IsTranslateHom U W m G S Δ R P θ) (hθ' : IsTranslateHom U W m G S Δ R P' θ')
    {φ : (surfaceComplex D W m S P).group ⟶ (surfaceComplex D W m S P').group}
    (hφ : IsSurfaceChange W m S A P P' φ) : θ ≫ φ = θ' := by
  have hl : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
  obtain ⟨K, hK, -⟩ := id hφ
  have hP' := IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A)
    hg hV hK.top
  exact H.eq_surface hR hP' hR hP' (IsSurfaceUpperHom.comp_change (M := U.multi) (i := 0) (j := 2)
    (l := 1) hg hV (mem_singleton _) hl hφ H.corner hR hθ) hθ'

end Translate

/-- For every small translate of the upper circles and over every marked surface, hat tops make
exactly one morphism of any two regular paths, and it is an isomorphism. -/
structure HasTranslateIsos (W : C(D.Surface, Circle)) (m : Fin D.k) (S : Set D.Generator) :
    Prop where
  /-- The morphisms are unique. -/
  hasTranslateHoms {B : AnalyticData D} (U : UpperTranslate B ∅) {G : Set (U.multi.Generator 0 2)} :
    MatchesAlong (D := U.multi) (i := 0) U.top G S →
    IsDiscSetting (U.multi.pair 0 2 (by decide)) .hat G → ∀ X, HasTranslateHoms U W m G S X
  /-- They are isomorphisms. -/
  isIso {B : AnalyticData D} {U : UpperTranslate B ∅} {G : Set (U.multi.Generator 0 2)}
    {Δ : MultiAnalyticData U.multi} {X : MarkedSurface D.Surface} {R P : SurfacePath D X}
    {θ : (translateComplex U W m G R).group ⟶ (surfaceComplex D W m S P).group} :
    MatchesAlong (D := U.multi) (i := 0) U.top G S →
    IsDiscSetting (U.multi.pair 0 2 (by decide)) .hat G → IsTranslateRegular U Δ R →
    (markedMultiData (M := U.multi) X Δ).IsRegularPath 3 0 1 (by decide) P →
    IsTranslateHom U W m G S Δ R P θ → IsIso θ

variable {W : C(D.Surface, Circle)} {m : Fin D.k} {S : Set D.Generator}

/-- **Anchors**: over a marked surface there are isomorphisms of one object with those of all common
regular paths of two data with the same open set that commute with all changes of paths. -/
theorem HasTranslateIsos.exists_anchor (H : HasTranslateIsos W m S) (hk : D.k = 1)
    (hS : IsDiscSetting D .hat S) {A A' : AnalyticData D} (hA : A'.nearDiagonal = A.nearDiagonal)
    (X : MarkedSurface D.Surface) :
    ∃ (Z : SignedGroup) (θ : ∀ P : SurfacePath D X, IsSurfaceRegular A P → IsSurfaceRegular A' P →
      (Z ⟶ (surfaceComplex D W m S P).group)), ∀ P h h', IsIso (θ P h h') ∧ ∀ P' g g' φ,
        IsSurfaceChange W m S A P P' φ ∨ IsSurfaceChange W m S A' P P' φ →
          θ P h h' ≫ φ = θ P' g g' := by
  obtain ⟨U⟩ := nonempty_translate A hk
  obtain ⟨G, hG, hG'⟩ := exists_matching U hk hS.closed
  have HX := H.hasTranslateHoms U hG (hG' _ hS) X
  let Δ' := withMetric U.data A'.metric_mul_I
  obtain ⟨R, hR, hR'⟩ := exists_isRegularPath_common (markedMultiData (M := U.multi) X U.data)
    (markedMultiData (M := U.multi) X Δ') (i := 0) (j := 2) (by decide)
  have hV : Δ'.nearDiagonal ⊆ A'.nearDiagonal := hA ▸ U.nearDiagonal_subset
  have h₁ : ∀ P : SurfacePath D X, IsSurfaceRegular A P →
      (markedMultiData (M := U.multi) X U.data).IsRegularPath 3 0 1 (by decide) P := fun P h =>
    IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A)
      U.metric_eq U.nearDiagonal_subset h
  have h₂ : ∀ P : SurfacePath D X, IsSurfaceRegular A' P →
      (markedMultiData (M := U.multi) X Δ').IsRegularPath 3 0 1 (by decide) P := fun P h =>
    IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A') rfl hV h
  have hl : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
  have hj : (2 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
  choose θ hθ using fun P (h : IsSurfaceRegular A P) =>
    HX.exists_isSurfaceUpperHom hR (h₁ P h) (mem_singleton _) hj hl
  choose θ' hθ' using fun P (h : IsSurfaceRegular A' P) =>
    HX.exists_isSurfaceUpperHom hR' (h₂ P h) (mem_singleton _) hj hl
  have e : ∀ P h h', θ P h = θ' P h' := fun P h h' =>
    HX.eq_surface hR (h₁ P h) hR' (h₂ P h') (hθ P h) (hθ' P h')
  refine ⟨_, fun P h _ => θ P h, fun P h h' => ⟨H.isIso hG (hG' _ hS) hR (h₁ P h) (hθ P h),
    fun P' g g' φ hφ => hφ.elim (fun hφ => ?_) fun hφ => ?_⟩⟩
  · exact HX.comp_change U.metric_eq U.nearDiagonal_subset hR (hθ P h) (hθ P' g) hφ
  · exact (congrArg (· ≫ φ) (e P h h')).trans
      ((HX.comp_change rfl hV hR' (hθ' P h') (hθ' P' g') hφ).trans (e P' g g').symm)

/-- Along curves of marked surfaces the changes of the upper circles to a small translate are
locally constant isomorphisms. -/
theorem HasTranslateIsos.exists_nhds_isTranslateHom (H : HasTranslateIsos W m S) (hk : D.k = 1)
    (hS : IsDiscSetting D .hat S) {A : AnalyticData D} (U : UpperTranslate A ∅)
    {G : Set (U.multi.Generator 0 2)} (hGS : MatchesAlong (D := U.multi) (i := 0) U.top G S)
    (hG : IsDiscSetting (U.multi.pair 0 2 (by decide)) .hat G) {c : ℝ → MarkedSurface D.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map) (T : NearbyMulti U.data c)
    {R₀ : SurfacePath D (c 0)} (hR₀ : IsTranslateRegular U U.data R₀) (r : LowPath A 3 S (c 0)) :
    ∃ e : (translateComplex U W m G R₀).group ⟶ (surfaceComplex D W m S r.1).group, IsIso e ∧
      ∃ O ∈ 𝓝 R₀, ∃ O' ∈ 𝓝 r.1, ∀ᶠ a in 𝓝 0, ∀ R P : SurfacePath D (c (T.time a)),
        IsTranslateRegular U U.data R →
        (markedMultiData (M := U.multi) (c (T.time a)) U.data).IsRegularPath 3 0 1 (by decide) P →
        pullbackPath (T.map a) R ∈ O → pullbackPath (T.map a) P ∈ O' →
        ∃ φ, IsTranslateHom U W m G S U.data R P φ ∧ sigmaHom φ = sigmaHom e := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have HX := H.hasTranslateHoms U hGS hG
  have HU : IsUpperCorner U.multi (i := 0) (j := 2) (l := 1) m G S :=
    isUpperCorner_of_isWaveTranslate U.data (by decide) (by decide) (by decide) U.isWaveTranslate hk
      m U.top_eq hG hS hGS
  obtain ⟨Q₀, hQ₀⟩ := exists_regularPath (markedMultiData (M := U.multi) (c 0) U.data)
    (show (2 : Fin 3) ≠ 1 by decide)
  have hr : IsLowPath (markedMultiData (M := U.multi) (c 0) U.data) 3 (i := 0) (j := 1) (by decide)
    (markedPoint U.multi (c 0) 0 1 '' S) r.1 := ⟨U.isPath r.2.1, r.2.2⟩
  obtain ⟨e, O, hO, O', hO', h⟩ := exists_nhds_isSurfaceUpperHom (M := U.multi) T (W := W) hc HU
    (fun X => (HX X).corner) hQ₀ ((HX (c 0)).hasHatTop _ hQ₀) (isLowPath_of_isRegularPath hR₀ _) hr
  refine ⟨e, ?_, O, hO, O', hO', h⟩
  obtain ⟨a, ha, ⟨R, hR, hRO⟩, P, hP, hPO⟩ := (h.and
    ((T.eventually_exists_isRegularPath hc (i := 0) (j := 2) (by decide) hp hp' hR₀.path hO).and
      (T.eventually_exists_isRegularPath hc (i := 0) (j := 1) (by decide) hp hp' hr.path
        hO'))).exists
  obtain ⟨φ, hφ, e'⟩ := ha R P hR hP hRO hPO
  exact isIso_of_sigmaHom_eq e' (H.isIso hGS hG hR hP hφ)

/-- **Changes of paths over nearby surfaces** are constant near two paths. -/
theorem HasTranslateIsos.exists_nhds_change (H : HasTranslateIsos W m S) (hk : D.k = 1)
    (hS : IsDiscSetting D .hat S) {A : AnalyticData D} (U : UpperTranslate A ∅)
    {c : ℝ → MarkedSurface D.Surface} (hc : IsSurfaceFamily univ fun t => (c t).map)
    (T : NearbyMulti U.data c) (r r' : LowPath A 3 S (c 0)) :
    ∃ e : (surfaceComplex D W m S r.1).group ⟶ (surfaceComplex D W m S r'.1).group, IsIso e ∧
      ∃ O ∈ 𝓝 r.1, ∃ O' ∈ 𝓝 r'.1, ∀ᶠ a in 𝓝 0, ∀ P P' : SurfacePath D (c (T.time a)),
        IsSurfaceRegular A P → IsSurfaceRegular A P' → pullbackPath (T.map a) P ∈ O →
        pullbackPath (T.map a) P' ∈ O' → ∀ φ, IsSurfaceChange W m S A P P' φ →
          sigmaHom φ = sigmaHom e := by
  obtain ⟨G, hGS, hG⟩ := exists_matching U hk hS.closed
  obtain ⟨R₀, hR₀⟩ := exists_regularPath (markedMultiData (M := U.multi) (c 0) U.data)
    (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨e₁, _, O₁, hO₁, O₂, hO₂, h₁⟩ :=
    H.exists_nhds_isTranslateHom hk hS U hGS (hG _ hS) hc T hR₀ r
  obtain ⟨e₂, _, O₁', hO₁', O₂', hO₂', h₂⟩ :=
    H.exists_nhds_isTranslateHom hk hS U hGS (hG _ hS) hc T hR₀ r'
  refine ⟨inv e₁ ≫ e₂, inferInstance, O₂, hO₂, O₂', hO₂', ?_⟩
  filter_upwards [h₁, h₂, T.eventually_exists_isRegularPath hc (i := 0) (j := 2) (by decide)
    (show (2 : ℝ≥0∞) < 3 by norm_num) ENNReal.ofNat_ne_top hR₀.path (inter_mem hO₁ hO₁')]
    with a h₁ h₂ ⟨R, hR, hRO⟩ P P' hP hP' hPO hPO' φ hφ
  have h := fun P => IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide)
    (A := A) (X := c (T.time a)) (P := P) U.metric_eq U.nearDiagonal_subset
  obtain ⟨θ, hθ, e⟩ := h₁ R P hR (h _ hP) hRO.1 hPO
  obtain ⟨θ', hθ', e'⟩ := h₂ R P' hR (h _ hP') hRO.2 hPO'
  exact sigmaHom_eq_inv_comp e e' ((H.hasTranslateHoms U hGS (hG _ hS) _).comp_change U.metric_eq
    U.nearDiagonal_subset hR hθ hθ' hφ)

/-- **Changes of paths are locally constant** along curves of marked surfaces. -/
theorem HasTranslateIsos.exists_eventually_change (H : HasTranslateIsos W m S) (hk : D.k = 1)
    (hS : IsDiscSetting D .hat S) {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
    {r r' : ∀ t, LowPath A 3 S (c t)} (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1)
    (hr' : IsContinuousCurve A.nearDiagonal c fun t => (r' t).1) :
    ∃ e : (surfaceComplex D W m S (r 0).1).group ⟶ (surfaceComplex D W m S (r' 0).1).group,
      IsIso e ∧ ∀ᶠ t in 𝓝 0, ∀ᶠ q in 𝓝 (r t).1 ×ˢ 𝓝 (r' t).1, IsSurfaceRegular A q.1 →
        IsSurfaceRegular A q.2 → ∀ φ, IsSurfaceChange W m S A q.1 q.2 φ →
          sigmaHom φ = sigmaHom e := by
  have hc := hr.isSurfaceFamily
  obtain ⟨U⟩ := nonempty_translate A hk
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := U.data) hc
  obtain ⟨e, he, O, hO, O', hO', h⟩ := H.exists_nhds_change hk hS U hc T (r 0) (r' 0)
  have near := fun {r : ∀ t, LowPath A 3 S (c t)}
      (hr : IsContinuousCurve A.nearDiagonal c fun t => (r t).1) {O} (hO : O ∈ 𝓝 (r 0).1) =>
    eventually_nhds_pullbackPath_mem (M := U.multi) T U.nearDiagonal_subset hr
      (fun t => (r t).2.1.1) hO
  refine ⟨e, he, ?_⟩
  set p : ℝ → Prop := fun t => ∀ᶠ q in 𝓝 (r t).1 ×ˢ 𝓝 (r' t).1, IsSurfaceRegular A q.1 →
    IsSurfaceRegular A q.2 → ∀ φ, IsSurfaceChange W m S A q.1 q.2 φ → sigmaHom φ = sigmaHom e
  show ∀ᶠ t in 𝓝 0, p t
  filter_upwards [h, near hr hO, near hr' hO', T.time_eq] with a h hn hn' hta
  rw [← hta]
  filter_upwards [hn.prod_mk hn'] with q hq hP hP' φ hφ
  exact h q.1 q.2 hP hP' (hq.1 hP.path.1) (hq.2 hP'.path.1) φ hφ

end RefinedNotions.SignedNaturality
