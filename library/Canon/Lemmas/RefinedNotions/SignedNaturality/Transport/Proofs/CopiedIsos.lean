/-
Paths over biholomorphic marked surfaces have the same isomorphisms.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.JoinedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.StripChanges

/-!
# Copied paths

A path over a marked surface has copies over all biholomorphic ones.  Copies have the same signed
groups, the isomorphisms of two paths are those of their copies, and the identification of a path
with a copy is the identity.

## Main results

* `RefinedNotions.SignedNaturality.HasTranslateIsos.sigmaIso_pathIso_eq_of_isCopy`: the isomorphisms.
* `RefinedNotions.SignedNaturality.isIdentity_of_isCopy`: the identifications.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} {S : Set D.Generator}
  {X Y : MarkedSurface D.Surface}

/-- Copies of two paths have the same isomorphism, if this holds for paths of one datum and the
isomorphism of one path of two data is the identity. -/
theorem RegularTheory.sigmaIso_pathIso_eq_of_isCopy {C : Type*} [Category C] (F : RegularTheory S C)
    (hF : ∀ {X : MarkedSurface D.Surface} {A A' : AnalyticData D} {P : SurfacePath D X}
      (h : (markedData X A).IsPath P ∧ IsLowRegular (D := markedDiagram D X) 3
        (markedGenerator D X '' S) P) (h' : (markedData X A').IsPath P ∧
          IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P),
      F.pathIso (X := X) ⟨A, P, h⟩ ⟨A', P, h'⟩ = Iso.refl _)
    (hc : ∀ {A : AnalyticData D} {r q : LowPath A 3 S X} {r' q' : LowPath A 3 S Y},
      IsCopy r.1 r'.1 → IsCopy q.1 q'.1 →
      sigmaIso (F.pathIso (⟨A, r⟩ : PathDatum S X) ⟨A, q⟩) =
        sigmaIso (F.pathIso (⟨A, r'⟩ : PathDatum S Y) ⟨A, q'⟩))
    {r q : PathDatum S X} {r' q' : PathDatum S Y} (hr : IsCopy r.2.1 r'.2.1)
    (hq : IsCopy q.2.1 q'.2.1) : sigmaIso (F.pathIso r q) = sigmaIso (F.pathIso r' q') := by
  have tr : ∀ {X : MarkedSurface D.Surface} {A B A' B' : AnalyticData D} {P Q K : SurfacePath D X}
      (h₁ h₂ h₃ h₄ h₅ h₆), F.pathIso (X := X) ⟨A', P, h₁⟩ ⟨B', Q, h₂⟩ =
        F.pathIso (X := X) ⟨A, P, h₃⟩ ⟨A, K, h₄⟩ ≪≫
          F.pathIso (X := X) ⟨B, K, h₅⟩ ⟨B, Q, h₆⟩ := by
    intro X A B A' B' P Q K h₁ h₂ h₃ h₄ h₅ h₆
    rw [← F.pathIso_trans (X := X) ⟨A', P, h₁⟩ ⟨A, P, h₃⟩ ⟨B', Q, h₂⟩,
      ← F.pathIso_trans (X := X) ⟨A, P, h₃⟩ ⟨A, K, h₄⟩ ⟨B', Q, h₂⟩,
      ← F.pathIso_trans (X := X) ⟨A, K, h₄⟩ ⟨B, K, h₅⟩ ⟨B', Q, h₂⟩,
      ← F.pathIso_trans (X := X) ⟨B, K, h₅⟩ ⟨B, Q, h₆⟩ ⟨B', Q, h₂⟩,
      hF, hF, hF, Iso.refl_trans, Iso.refl_trans, Iso.trans_refl]
  obtain ⟨A, r⟩ := r
  obtain ⟨B, q⟩ := q
  obtain ⟨A', r'⟩ := r'
  obtain ⟨B', q'⟩ := q'
  obtain ⟨K, hK, hA, hB, -⟩ := FurtherProofs.FloerNaturality.exists_common S X A B B
  obtain ⟨K', h⟩ := hr.exists_isCopy K
  have hK' := h.isLowRegular hK
  have e := hc (r' := ⟨r'.1, hr.isPath r.2.1, r'.2.2⟩) (q := ⟨K, hA, hK⟩)
    (q' := ⟨K', h.isPath hA, hK'⟩) hr h
  have e' := hc (q' := ⟨q'.1, hq.isPath q.2.1, q'.2.2⟩) (r := ⟨K, hB, hK⟩)
    (r' := ⟨K', h.isPath hB, hK'⟩) h hq
  exact (congrArg sigmaIso (tr _ _ _ _ _ _)).trans ((CoherentFamily.sigma_comp_eq e e').trans
    (congrArg sigmaIso (tr (A := A) (B := B) r'.2 q'.2 _ _ _ _)).symm)

variable {W : C(D.Surface, Circle)} {m : Fin D.k} (H : HasTranslateIsos W m S) (hk : D.k = 1)
  (hS : IsDiscSetting D .hat S)

/-- Copies of two paths of one datum have the same isomorphism. -/
theorem HasTranslateIsos.sigmaIso_pathIso_eq_of_data {A : AnalyticData D} {r q : LowPath A 3 S X}
    {r' q' : LowPath A 3 S Y} (hr : IsCopy r.1 r'.1) (hq : IsCopy q.1 q'.1) :
    sigmaIso ((signedTheory H hk hS).pathIso (⟨A, r⟩ : PathDatum S X) ⟨A, q⟩) =
      sigmaIso ((signedTheory H hk hS).pathIso (⟨A, r'⟩ : PathDatum S Y) ⟨A, q'⟩) := by
  obtain ⟨φ, h₀, h₁⟩ : ∃ φ : ℝ → {W : Σ Y : MarkedSurface D.Surface,
      LowPath A 3 S Y × LowPath A 3 S Y // IsCopy r.1 W.2.1.1 ∧ IsCopy q.1 W.2.2.1},
      φ 0 = ⟨⟨X, r, q⟩, .refl r.1, .refl q.1⟩ ∧ ∀ t ≠ 0, φ t = ⟨⟨Y, r', q'⟩, hr, hq⟩ := by
    classical
    exact ⟨fun t => if t = 0 then ⟨⟨X, r, q⟩, .refl r.1, .refl q.1⟩ else ⟨⟨Y, r', q'⟩, hr, hq⟩,
      if_pos rfl, fun t ht => if_neg ht⟩
  have hc : ∀ (K : ∀ t, LowPath A 3 S (φ t).1.1) (k : LowPath A 3 S X), (∀ t, IsCopy k.1 (K t).1) →
      IsContinuousCurve A.nearDiagonal (fun t => (φ t).1.1) fun t => (K t).1 := fun K k hK =>
    isContinuousCurve_of_isCopy A.toNearlySymmetricData.isOpen_nearDiagonal
      A.toNearlySymmetricData.diagonal_subset k.2.1.1 hK fun t s hs x hx v =>
        (K t).2.1.2.1 s hs x (nearDiagonal_markedData _ A ▸ hx) v
  obtain ⟨e, he⟩ := H.exists_eventually_changeIso hk hS (hc (fun t => (φ t).1.2.1) r
    fun t => (φ t).2.1) (hc (fun t => (φ t).1.2.2) q fun t => (φ t).2.2)
  obtain ⟨s, key⟩ : ∃ s, ∀ᶠ t in 𝓝 0, sigmaIso ((signedTheory H hk hS).pathIso
      (⟨A, (φ t).1.2.1⟩ : PathDatum S (φ t).1.1) ⟨A, (φ t).1.2.2⟩) = s :=
    ⟨_, he.mono fun t ht => (signedTheory H hk hS).sigmaIso_pathIso_eq ht⟩
  obtain ⟨t, ht, ht0⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have e₀ := key.self_of_nhds
  rw [h₀] at e₀
  rw [h₁ t ht0] at ht
  exact e₀.trans ht.symm

/-- The isomorphism of one path of two data is the identity. -/
theorem HasTranslateIsos.pathIso_eq_refl {A A' : AnalyticData D} {P : SurfacePath D X}
    (h : (markedData X A).IsPath P ∧ IsLowRegular (D := markedDiagram D X) 3
      (markedGenerator D X '' S) P) (h' : (markedData X A').IsPath P ∧
        IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P) :
    (signedTheory H hk hS).pathIso (X := X) ⟨A, P, h⟩ ⟨A', P, h'⟩ = Iso.refl _ :=
  (signedTheory H hk hS).pathIso_eq_refl
    (fun _ hO => exists_isSurfaceRegular_pair h.1 h'.1 hO) h h'

/-- **Copies** of two paths over another marked surface have the same isomorphism. -/
theorem HasTranslateIsos.sigmaIso_pathIso_eq_of_isCopy {r q : PathDatum S X} {r' q' : PathDatum S Y}
    (hr : IsCopy r.2.1 r'.2.1) (hq : IsCopy q.2.1 q'.2.1) :
    sigmaIso ((signedTheory H hk hS).pathIso r q) =
      sigmaIso ((signedTheory H hk hS).pathIso r' q') :=
  (signedTheory H hk hS).sigmaIso_pathIso_eq_of_isCopy (fun h h' => H.pathIso_eq_refl hk hS h h')
    (H.sigmaIso_pathIso_eq_of_data hk hS) hr hq

section Transport

variable (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- **The identification with a copy** of a path is the identity. -/
theorem isIdentity_of_isCopy {r : PathDatum S X} {q : PathDatum S Y} (h : IsCopy r.2.1 q.2.1) :
    (signedPathTheory W m hk hS hord).IsIdentity hk hS hord r q := by
  let q' : LowPath r.1 3 S Y := ⟨q.2.1, h.isPath r.2.2.1, q.2.2.2⟩
  refine (PathTheory.isIdentity_of_isCopy r.2 q' h).trans ⟨rfl, ?_⟩
  exact (PathTheory.transport_eq_pathIso _ hk hS hord ⟨r.1, q'⟩ q).trans
    ((hasTranslateIsos W hk m (hord.isDiscSetting hS)).pathIso_eq_refl hk _ q'.2 q.2.2)

end Transport

end RefinedNotions.SignedNaturality
