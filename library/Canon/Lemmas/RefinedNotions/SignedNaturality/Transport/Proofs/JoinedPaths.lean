/-
Regular paths near joined paths of positive index have the identity as identification.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.RegularTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.JoinedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Copies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough

/-!
# Identifications near joined paths

Let two paths over marked surfaces be joined by continuous curves of paths whose discs have positive
index; the paths on the way need not be regular.  In a theory of regular paths whose isomorphisms
are constant near such paths, the regular paths near one end have the same object as those near the
other, and the identification is the identity.

## Main definitions

* `RefinedNotions.SignedNaturality.RegularTheory.IsPositivelyContinuous`: the condition on the theory.
* `RefinedNotions.SignedNaturality.PathTheory.IsIdentity`: two paths with one object, identified by the
  identity.
* `RefinedNotions.SignedNaturality.PathTheory.IsIdentityNear`: the regular paths near two given paths.

## Main results

* `RefinedNotions.SignedNaturality.RegularTheory.IsPositivelyContinuous.isIdentityNear`: joined paths.
* `RefinedNotions.SignedNaturality.RegularTheory.IsPositivelyContinuous.exists_isIdentity`: paths
  carried along by a diffeomorphism that fixes the circles.
-/

open CategoryTheory Set Filter Metric Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ContDiff ENNReal Manifold

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Isomorphisms that are equal up to an identity of their sources are equal up to one of their
targets. -/
theorem exists_symm_trans_trans_eq {C : Type u} [Category.{v} C] {A B A' B' : C} {e : A ≅ B}
    {e' : A' ≅ B'} {g : A ≅ A'} (h : sigmaIso e = sigmaIso e') (hg : ∃ h, g = eqToIso h) :
    ∃ h, e.symm ≪≫ g ≪≫ e' = eqToIso h := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  obtain rfl := eq_of_heq h₂
  obtain ⟨h, rfl⟩ := hg
  exact ⟨rfl, by simp⟩

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator} {C : Type u}
  [Category.{v} C] {X Y Z : MarkedSurface D.Surface}

namespace PathTheory

variable (F : PathTheory S C) (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- The two paths have one object, and their identification is the identity. -/
def IsIdentity (r : PathDatum S X) (r' : PathDatum S Y) : Prop :=
  ∃ h : F.obj r = F.obj r', F.transport hk hS hord r r' = eqToIso h

variable {F hk hS hord} {r : PathDatum S X} {r' : PathDatum S Y} {r'' : PathDatum S Z}

/-- A path with itself. -/
theorem IsIdentity.refl (r : PathDatum S X) : F.IsIdentity hk hS hord r r :=
  ⟨rfl, Iso.symm_self_id _⟩

/-- The identifications compose. -/
theorem IsIdentity.symm_trans (h : F.IsIdentity hk hS hord r r')
    (h' : F.IsIdentity hk hS hord r r'') : F.IsIdentity hk hS hord r' r'' := by
  obtain ⟨h, e⟩ := h
  obtain ⟨h', e'⟩ := h'
  have := F.transport_trans hk hS hord r r' r''
  rw [e, e'] at this
  exact ⟨h.symm.trans h', by rw [← eqToIso_trans h.symm h', ← this, ← Iso.trans_assoc,
    eqToIso_trans, eqToIso_refl, Iso.refl_trans]⟩

/-- The reversed identification. -/
theorem IsIdentity.symm (h : F.IsIdentity hk hS hord r r') : F.IsIdentity hk hS hord r' r :=
  h.symm_trans (.refl r)

/-- The identifications compose. -/
theorem IsIdentity.trans (h : F.IsIdentity hk hS hord r r') (h' : F.IsIdentity hk hS hord r' r'') :
    F.IsIdentity hk hS hord r r'' :=
  h.symm.symm_trans h'

/-- Along continuous regular paths near a time the identifications are identities. -/
theorem isIdentity_of_mem_ball {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
    {J : ∀ t, LowPath A 3 S (c t)} {t₀ δ : ℝ}
    (hJ : ∀ t ∈ ball t₀ δ, ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → γ 0 = t →
      IsContinuousCurve A.nearDiagonal (fun s => c (γ s)) fun s => (J (γ s)).1) {t : ℝ}
    (ht : t ∈ ball t₀ δ) :
    F.IsIdentity hk hS hord (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, J t⟩ := by
  have hr : ∀ s₀, IsContinuousDatum
      (fun s => c (t₀ + Real.smoothTransition (s₀ + s) * (t - t₀)))
      (fun s => (⟨A, J (t₀ + Real.smoothTransition (s₀ + s) * (t - t₀))⟩ : PathDatum S _)) := by
    intro s₀
    refine ⟨A, _, rfl, hJ (t₀ + Real.smoothTransition s₀ * (t - t₀)) ?_
      (fun s => t₀ + Real.smoothTransition (s₀ + s) * (t - t₀)) ?_ (by simp)⟩
    · rw [mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht
    · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
        (contDiff_const.add contDiff_id)).mul contDiff_const)
  have key : ∀ a b, a = t₀ → b = t →
      F.IsIdentity hk hS hord (⟨A, J a⟩ : PathDatum S (c a)) ⟨A, J b⟩ →
        F.IsIdentity hk hS hord (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, J t⟩ := by
    rintro _ _ rfl rfl h
    exact h
  exact key _ _ (by simp) (by simp) (F.transport_eq_eqToIso hk hS hord
    (c := fun s => c (t₀ + Real.smoothTransition s * (t - t₀)))
    (r := fun s => ⟨A, J (t₀ + Real.smoothTransition s * (t - t₀))⟩) hr 0 1)

/-- The identification with a copy of a path, for the same data, is the identity. -/
theorem isIdentity_of_isCopy {A : AnalyticData D} (q : LowPath A 3 S X) (q' : LowPath A 3 S Y)
    (h : IsCopy q.1 q'.1) :
    F.IsIdentity hk hS hord (⟨A, q⟩ : PathDatum S X) (⟨A, q'⟩ : PathDatum S Y) := by
  obtain ⟨φ, h₀, h₁⟩ : ∃ φ : ℝ → {W : Σ Y : MarkedSurface D.Surface, LowPath A 3 S Y //
      IsCopy q.1 W.2.1}, φ 0 = ⟨⟨X, q⟩, .refl q.1⟩ ∧ φ 1 = ⟨⟨Y, q'⟩, h⟩ := by
    classical
    exact ⟨fun t => if t ≤ 0 then ⟨⟨X, q⟩, .refl q.1⟩ else ⟨⟨Y, q'⟩, h⟩, if_pos le_rfl,
      if_neg (not_le.2 one_pos)⟩
  have hcont : ∀ t₀, IsContinuousDatum (fun t => (φ (t₀ + t)).1.1)
      fun t => (⟨A, (φ (t₀ + t)).1.2⟩ : PathDatum S (φ (t₀ + t)).1.1) := fun t₀ =>
    ⟨A, fun t => (φ (t₀ + t)).1.2, rfl, isContinuousCurve_of_isCopy
      A.toNearlySymmetricData.isOpen_nearDiagonal A.toNearlySymmetricData.diagonal_subset q.2.1.1
      (fun t => (φ (t₀ + t)).2) fun t s hs x hx v =>
        (φ (t₀ + t)).1.2.2.1.2.1 s hs x (nearDiagonal_markedData _ A ▸ hx) v⟩
  have key := F.transport_eq_eqToIso hk hS hord (r := fun t => ⟨A, (φ t).1.2⟩) hcont 0 1
  rw [h₀, h₁] at key
  exact key

variable (F hk hS hord) in
/-- Near the paths `P` and `P'` of two data the identifications of regular paths are identities. -/
def IsIdentityNear (A A' : AnalyticData D) (P : SurfacePath D X) (P' : SurfacePath D Y) : Prop :=
  ∃ O ∈ 𝓝 P, ∃ O' ∈ 𝓝 P', ∀ (r : LowPath A 3 S X) (r' : LowPath A' 3 S Y), r.1 ∈ O → r'.1 ∈ O' →
    F.IsIdentity hk hS hord ⟨A, r⟩ ⟨A', r'⟩

/-- The relation is transitive. -/
theorem IsIdentityNear.trans {A A' A'' : AnalyticData D} {P : SurfacePath D X}
    {P' : SurfacePath D Y} {P'' : SurfacePath D Z} (h : F.IsIdentityNear hk hS hord A A' P P')
    (hP' : (markedData Y A').IsPath P') (h' : F.IsIdentityNear hk hS hord A' A'' P' P'') :
    F.IsIdentityNear hk hS hord A A'' P P'' := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  obtain ⟨O₁, hO₁, O₂, hO₂, h'⟩ := h'
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem S hP' (inter_mem hO' hO₁)
  exact ⟨O, hO, O₂, hO₂, fun r r' hr hr' => (h r q hr hq).trans (h' q r' hq' hr')⟩

/-- The order of the two does not matter. -/
theorem IsIdentityNear.symm {A A' : AnalyticData D} {P : SurfacePath D X} {P' : SurfacePath D Y}
    (h : F.IsIdentityNear hk hS hord A A' P P') : F.IsIdentityNear hk hS hord A' A P' P := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  exact ⟨O', hO', O, hO, fun r r' hr hr' => (h r' r hr' hr).symm⟩

end PathTheory

namespace RegularTheory

variable (F : RegularTheory S C)

/-- The isomorphism of two paths of one datum is that of the regular paths near them. -/
theorem sigmaIso_pathIso_eq {A : AnalyticData D} {r r' : LowPath A 3 S X} {B B' : C} {e : B ≅ B'}
    (he : ∀ᶠ q in 𝓝 r.1 ×ˢ 𝓝 r'.1, ∀ (h : F.IsRegular A q.1) (h' : F.IsRegular A q.2),
      sigmaIso (F.change h h') = sigmaIso e) :
    sigmaIso (F.pathIso (⟨A, r⟩ : PathDatum S X) ⟨A, r'⟩) = sigmaIso e := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 he
  obtain ⟨U', hU', V', hV', hUV'⟩ := mem_prod_iff.1
    (F.eventually_iso_eq_pathIso (⟨A, r⟩ : PathDatum S X) ⟨A, r'⟩)
  obtain ⟨R, hR, h⟩ := F.exists_isRegular r (inter_mem hU hU')
  obtain ⟨R', hR', h'⟩ := F.exists_isRegular r' (inter_mem hV hV')
  rw [← hUV' (mk_mem_prod hR.2 hR'.2) h h', F.iso_eq_change]
  exact hUV (mk_mem_prod hR.1 hR'.1) h h'

/-- The isomorphism of one path of two data is the identity, if there are common regular paths near
it. -/
theorem pathIso_eq_refl {A A' : AnalyticData D} {P : SurfacePath D X}
    (hP : ∀ O ∈ 𝓝 P, ∃ Q ∈ O, F.IsRegular A Q ∧ F.IsRegular A' Q) (h h') :
    F.pathIso (X := X) ⟨A, P, h⟩ ⟨A', P, h'⟩ = Iso.refl _ := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1
    (F.eventually_iso_eq_pathIso (X := X) ⟨A, P, h⟩ ⟨A', P, h'⟩)
  obtain ⟨R, hR, g, g'⟩ := hP _ (inter_mem hU hV)
  have e := hUV (mk_mem_prod hR.1 hR.2) g g'
  rw [F.iso_self] at e
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
  have key : ∀ {B B' : C} (g : B' ≅ B'), B = B' → HEq (Iso.refl B) g → g = Iso.refl B' := by
    rintro B _ g rfl h
    exact (eq_of_heq h).symm
  exact key _ (congrArg Prod.fst e₁) e₂

/-- The isomorphisms of regular paths are constant near continuous paths of which the second has
positive index, and a regular path of two data is a limit of common regular paths. -/
structure IsPositivelyContinuous : Prop extends F.IsContinuous where
  exists_common_near {X : MarkedSurface D.Surface} {A A' : AnalyticData D} (r : LowPath A 3 S X)
    (r' : LowPath A' 3 S X) (h : r.1 = r'.1) {O : Set (SurfacePath D X)} (hO : O ∈ 𝓝 r.1) :
    ∃ P ∈ O, F.IsRegular A P ∧ F.IsRegular A' P
  exists_change_near {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
    {q : ∀ t, LowPath A 3 S (c t)} (hq : IsContinuousCurve A.nearDiagonal c fun t => (q t).1)
    {P : ∀ t, SurfacePath D (c t)} (hP : IsContinuousCurve A.nearDiagonal c P)
    (hA : ∀ t, (markedData (c t) A).IsPath (P t))
    (hpos : IsPositivePath (D := markedDiagram D (c 0)) (markedGenerator D (c 0) '' S) (P 0)) :
    ∃ (Z : C) (e : F.obj (q 0).1 ≅ Z), ∀ᶠ t in 𝓝 0, ∀ᶠ p in 𝓝 (q t).1 ×ˢ 𝓝 (P t),
      ∀ (h : F.IsRegular A p.1) (h' : F.IsRegular A p.2), sigmaIso (F.change h h') = sigmaIso e

namespace IsPositivelyContinuous

variable {F} (hF : F.IsPositivelyContinuous)

include hF in
/-- Near a path of positive index the isomorphisms of all paths are constant too. -/
theorem exists_pathIso_near {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
    {q : ∀ t, LowPath A 3 S (c t)} (hq : IsContinuousCurve A.nearDiagonal c fun t => (q t).1)
    {P : ∀ t, SurfacePath D (c t)} (hP : IsContinuousCurve A.nearDiagonal c P)
    (hA : ∀ t, (markedData (c t) A).IsPath (P t))
    (hpos : IsPositivePath (D := markedDiagram D (c 0)) (markedGenerator D (c 0) '' S) (P 0)) :
    ∃ (Z : C) (e : F.obj (q 0).1 ≅ Z), ∀ᶠ t in 𝓝 0, ∃ O ∈ 𝓝 (P t), ∀ r : LowPath A 3 S (c t),
      r.1 ∈ O → sigmaIso (F.pathIso ⟨A, q t⟩ ⟨A, r⟩) = sigmaIso e := by
  obtain ⟨Z, e, he⟩ := hF.exists_change_near hq hP hA hpos
  refine ⟨Z, e, he.mono fun t ht => ?_⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 ht
  obtain ⟨O, hOV, hO, hmem⟩ := mem_nhds_iff.1 hV
  exact ⟨O, hO.mem_nhds hmem, fun r hr => F.sigmaIso_pathIso_eq <|
    mem_of_superset (prod_mem_prod hU (hO.mem_nhds hr)) fun p hp => hUV ⟨hp.1, hOV hp.2⟩⟩

variable (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- **Curves of paths with discs of positive index.** -/
theorem isIdentityNear_of_curve {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
    {P : ∀ t, SurfacePath D (c t)}
    (hP : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => c (t₀ + t)) fun t => P (t₀ + t))
    (hA : ∀ t, (markedData (c t) A).IsPath (P t)) {a b : ℝ} (hpos : ∀ t ∈ uIcc a b,
      IsPositivePath (D := markedDiagram D (c t)) (markedGenerator D (c t) '' S) (P t)) :
    hF.pathTheory.IsIdentityNear hk hS hord A A (P a) (P b) := by
  have hc : IsSurfaceFamily univ fun t => (c t).map := by
    have key : ∀ c' : ℝ → MarkedSurface D.Surface, c' = c →
        (IsSurfaceFamily univ fun t => (c' t).map) → IsSurfaceFamily univ fun t => (c t).map := by
      rintro _ rfl h
      exact h
    exact key _ (funext fun t => congrArg c (zero_add t)) (hP 0).isSurfaceFamily
  refine isPreconnected_uIcc.induction₂'
    (fun t t' => hF.pathTheory.IsIdentityNear hk hS hord A A (P t) (P t')) (fun t₀ ht₀ => ?_)
    (fun t t' t'' _ _ _ h h' => h.trans (hA t') h') left_mem_uIcc right_mem_uIcc
  obtain ⟨J, hJ⟩ := exists_lowPath_family (A := A) (p := 3) (S := S) (by norm_num)
    ENNReal.ofNat_ne_top hk (fun x hx y h => (hS x y h).1 hx) hord hc t₀
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.1 hJ
  obtain ⟨Z, e, hev⟩ := hF.exists_pathIso_near (hJ t₀ (mem_ball_self hδ)
      (fun t => t₀ + t) (contDiff_const.add contDiff_id) (add_zero t₀)) (hP t₀)
    (fun t => hA (t₀ + t)) (hpos _ (by rwa [add_zero]))
  set G : ℝ → Prop := fun t => ∃ O ∈ 𝓝 (P t), ∀ r : LowPath A 3 S (c t), r.1 ∈ O →
    sigmaIso (F.pathIso ⟨A, J t⟩ ⟨A, r⟩) = sigmaIso e with hG
  have hev' : ∀ᶠ t in 𝓝 t₀, G t := by
    have h0 : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
      (continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)
    refine (h0.eventually hev).mono fun t ht => ?_
    have : G (t₀ + (t - t₀)) := ht
    rwa [add_sub_cancel] at this
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [hev', ball_mem_nhds t₀ hδ] with t ht htδ
  suffices h : hF.pathTheory.IsIdentityNear hk hS hord A A (P t₀) (P t) from ⟨h, h.symm⟩
  obtain ⟨O, hO, h⟩ := hev'.self_of_nhds
  obtain ⟨O', hO', h'⟩ := ht
  refine ⟨O, hO, O', hO', fun r r' hr hr' => ?_⟩
  have e : hF.pathTheory.transport hk hS hord (⟨A, r⟩ : PathDatum S (c t₀)) ⟨A, r'⟩ =
      (F.pathIso ⟨A, J t₀⟩ ⟨A, r⟩).symm ≪≫
        hF.pathTheory.transport hk hS hord (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, J t⟩ ≪≫
          F.pathIso ⟨A, J t⟩ ⟨A, r'⟩ := by
    have h₁ := hF.pathTheory.transport_eq_pathIso hk hS hord
      (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, r⟩
    have h₂ := hF.pathTheory.transport_eq_pathIso hk hS hord
      (⟨A, J t⟩ : PathDatum S (c t)) ⟨A, r'⟩
    refine Eq.trans ?_ (congrArg₂ (fun a b => a.symm ≪≫ _ ≪≫ b) h₁ h₂)
    rw [PathTheory.transport_trans, ← PathTheory.transport_trans _ hk hS hord ⟨A, J t₀⟩ ⟨A, r⟩
      ⟨A, r'⟩, Iso.symm_self_id_assoc]
  rw [PathTheory.IsIdentity, e]
  exact exists_symm_trans_trans_eq ((h r hr).trans (h' r' hr').symm)
    (PathTheory.isIdentity_of_mem_ball (F := hF.pathTheory) (hk := hk) (hS := hS) (hord := hord) hJ
      htδ)

include hF in
/-- The isomorphism of a regular path of two data is the identity. -/
theorem pathIso_eq_refl {A A' : AnalyticData D} {P : SurfacePath D X}
    (hA : (markedData X A).IsPath P)
    (hA' : (markedData X A').IsPath P)
    (hlow : IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P) :
    F.pathIso (X := X) ⟨A, P, hA, hlow⟩ ⟨A', P, hA', hlow⟩ = Iso.refl _ :=
  F.pathIso_eq_refl (fun _ hO => hF.exists_common_near (A := A) (A' := A') ⟨P, hA, hlow⟩
    ⟨P, hA', hlow⟩ rfl hO) _ _

/-- **One path with discs of positive index.** -/
theorem isIdentityNear_self {A : AnalyticData D} {P : SurfacePath D X}
    (hA : (markedData X A).IsPath P)
    (hpos : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) P) :
    hF.pathTheory.IsIdentityNear hk hS hord A A P P := by
  obtain ⟨K, hK, hev⟩ := exists_continuedPath (X := fun _ : ℝ => X) (X.isSurfaceFamily_const univ)
    (g := fun _ => (markedData X A).metric)
    (fun _ => (markedData X A).toNearlySymmetricData.metric_mul_I)
    (fun _ => metric_markedData X A) A.toNearlySymmetricData.isOpen_nearDiagonal
    A.toNearlySymmetricData.diagonal_subset (b₀ := 0) (J₀ := P) (nearDiagonal_markedData X A ▸ hA)
  obtain ⟨hK0, hcont⟩ := hev.self_of_nhds
  have hc : IsContinuousCurve A.nearDiagonal (fun _ => X) fun _ => K 0 :=
    isContinuousCurve_of_isContinuousPath (X.isSurfaceFamily_const univ)
      (hcont (fun _ => 0) contDiff_const rfl)
  have hAK : (markedData X A).IsPath (K 0) := by
    rw [← nearDiagonal_markedData] at hK0
    exact hK0
  have h := hF.isIdentityNear_of_curve hk hS hord (A := A) (c := fun _ => X) (P := fun _ => K 0)
    (fun _ => hc) (fun _ => hAK) (a := 0) (b := 0) fun _ _ => ?_
  · rwa [PathTheory.IsIdentityNear, nhds_eq_of_eqOn_Icc hK] at h
  · refine ⟨hpos.mem, ?_⟩
    rintro x hx y hy φ μ hμ u ⟨-, hW, hφ, hsm, heq⟩
    refine hpos.one_le x hx y hy φ μ hμ u ⟨hA.1, hW, hφ, hsm, fun z hz => ?_⟩
    rw [← hK _ (Conjugation.stripCoordinate_mem_Icc (mem_ball_zero_iff.1 hz))]
    exact heq z hz

/-- **One path with discs of positive index for two data.** -/
theorem isIdentityNear_data {A A' : AnalyticData D} {P : SurfacePath D X}
    (hA : (markedData X A).IsPath P) (hA' : (markedData X A').IsPath P)
    (hpos : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) P) :
    hF.pathTheory.IsIdentityNear hk hS hord A A' P P := by
  obtain ⟨O₁, hO₁, O₂, hO₂, h⟩ := hF.isIdentityNear_self hk hS hord hA hpos
  obtain ⟨O₁', hO₁', O₂', hO₂', h'⟩ := hF.isIdentityNear_self hk hS hord hA' hpos
  set B := segmentData (markedData X A) (markedData X A') 0 with hB
  have hPB : B.IsPath P := isNearlySymmetricPathFor_union_segment hA hA' 0
  obtain ⟨q, ⟨⟨hq, hq'⟩, hqA, hqA'⟩, hqB, -, hlow⟩ := exists_mem_of_holdsForGenericPath
    B.toNearlySymmetricData (holdsForGenericPath_isLowRegular B (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top (markedGenerator D X '' S)) hPB (inter_mem (inter_mem hO₂ hO₁')
        (inter_mem (eventually_isPath_of_subset (A := (markedData X A).toNearlySymmetricData)
          (B := B.toNearlySymmetricData) subset_union_left hA)
          (eventually_isPath_of_subset (A := (markedData X A').toNearlySymmetricData)
            (B := B.toNearlySymmetricData) subset_union_right hA')))
  refine ⟨O₁, hO₁, O₂', hO₂', fun r r' hr hr' => ?_⟩
  refine (h r ⟨q, hqA hqB, hlow⟩ hr hq).trans (PathTheory.IsIdentity.trans ?_
    (h' ⟨q, hqA' hqB, hlow⟩ r' hq' hr'))
  exact ⟨rfl, (hF.pathTheory.transport_eq_pathIso hk hS hord (X := X) ⟨A, q, hqA hqB, hlow⟩
    ⟨A', q, hqA' hqB, hlow⟩).trans (hF.pathIso_eq_refl (hqA hqB) (hqA' hqB) hlow)⟩

/-- **Joined paths** have the identity as identification of the regular paths near them. -/
theorem isIdentityNear {p q : PositiveDatum S} (h : p.IsJoined q) :
    hF.pathTheory.IsIdentityNear hk hS hord p.data q.data p.path q.path := by
  induction h with
  | refl => exact hF.isIdentityNear_self hk hS hord p.isPath p.isPositive
  | tail _ hstep ih =>
    refine ih.trans (PositiveDatum.isPath _) ?_
    cases hstep with
    | curve c A P hP hA t t' hpos => exact hF.isIdentityNear_of_curve hk hS hord hP hA hpos
    | data X A A' P hA hA' hpos => exact hF.isIdentityNear_data hk hS hord hA hA' hpos

/-- **Biholomorphic marked surfaces**: paths that are carried to each other are identified by the
identity. -/
theorem isIdentity_of_intertwinesPaths {r : PathDatum S X} {r' : PathDatum S Y}
    {κ : X.Carrier ≃ₜ Y.Carrier}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hmap : ∀ p, κ (X.map p) = Y.map p) (hr : IntertwinesPaths κ r.2.1 r'.2.1) :
    hF.pathTheory.IsIdentity hk hS hord r r' := by
  have h := IsCopy.of_intertwinesPaths hκ hmap hr
  let q' : LowPath r.1 3 S Y := ⟨r'.2.1, h.isPath r.2.2.1, r'.2.2.2⟩
  refine (PathTheory.isIdentity_of_isCopy (F := hF.pathTheory) r.2 q' h).trans ⟨rfl, ?_⟩
  exact (hF.pathTheory.transport_eq_pathIso hk hS hord (X := Y) ⟨r.1, q'⟩ r').trans
    (hF.pathIso_eq_refl q'.2.1 r'.2.2.1 r'.2.2.2)

/-- **Diffeomorphisms that fix the circles.**  If a path over a marked surface is joined to itself
over the surface that is marked by the diffeomorphism first, there is a regular path that is
identified with itself by the identity. -/
theorem exists_isIdentity {e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hor : IsOrientationPreservingOn e univ) (hl : ∀ i t, e (D.lower i t) = D.lower i t)
    (hu : ∀ i t, e (D.upper i t) = D.upper i t) (hw : ∀ m, e (D.w m) = D.w m)
    {A A' : AnalyticData D} {J : SurfacePath D Y} {h₀ h₁ h₂ h₃}
    (h : PositiveDatum.IsJoined (S := S) ⟨Y, A, J, h₀, h₁⟩
      ⟨markedThrough ⟨D.Surface, e, hor⟩ Y, A', J, h₂, h₃⟩) :
    ∃ (r : PathDatum S Y) (q : PathDatum S (markedThrough ⟨D.Surface, e, hor⟩ Y)),
      q.2.1 = r.2.1 ∧ hF.pathTheory.IsIdentity hk hS hord q r := by
  have hl' : (range fun i => range (e ∘ D.lower i)) = range (range ∘ D.lower) :=
    congrArg range (funext fun i => congrArg range (funext fun t => hl i t))
  have hu' : (range fun i => range (e ∘ D.upper i)) = range (range ∘ D.upper) :=
    congrArg range (funext fun i => congrArg range (funext fun t => hu i t))
  obtain ⟨B, hB, -⟩ := exists_data_through hor rfl hl' hu' (fun m => ⟨m, (hw m).symm⟩) A
  obtain ⟨O, hO, O', hO', H⟩ := hF.isIdentityNear hk hS hord
    (h.tail (.data (markedThrough ⟨D.Surface, e, hor⟩ Y) A' B J h₂ (hB Y J h₀) h₃))
  obtain ⟨r, hr, hr'⟩ := exists_lowPath_mem S h₀ (inter_mem hO hO')
  have hlow := isLowRegular_through hor rfl hl' hu' (T := S) (fun x hx => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    have hep : e ∘ p = p := funext fun k => by
      obtain ⟨t, ht⟩ := hp k
      exact (congrArg e ht.symm).trans ((hl k t).trans ht)
    exact ⟨x, hx, p, .refl _, hpx, (congrArg _ hep).trans hpx⟩) r.2.2
  let q : LowPath B 3 S (markedThrough ⟨D.Surface, e, hor⟩ Y) := ⟨r.1, hB Y r.1 r.2.1, hlow⟩
  exact ⟨⟨A, r⟩, ⟨B, q⟩, rfl, (H r q hr hr').symm⟩

end IsPositivelyContinuous

end RegularTheory

end RefinedNotions.SignedNaturality
