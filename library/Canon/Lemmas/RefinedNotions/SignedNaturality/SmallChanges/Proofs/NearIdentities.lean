/-
Regular paths near a path without low discs have one signed complex.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.Proofs.SlowJoining
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.ConstantStrips
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.NearJoinings
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.Openness

/-!
# Regular paths near a path without low discs

Let a path over a marked surface have no low discs for the hat flavour; it need not be regular.  Two
regular paths near it are joined by a slow family of paths that are all near it, and the strips of
this family are constant.  So the two have one signed complex, and their isomorphism is the
identity.  The same holds over the marked surfaces near the given one.

## Main result

* `RefinedNotions.SignedNaturality.exists_nhds_changeIso_eq_eqToIso`: the complexes and the
  isomorphisms.
-/

open CategoryTheory Set Filter Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} {W : C(D.Surface, Circle)} {m : Fin D.k}
  {S : Set D.Generator} (H : HasTranslateIsos W m S) (hk : D.k = 1) (hS : IsDiscSetting D .hat S)
  {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {τ : ℝ → ℝ}
  {V : Set (SymmetricProductSpace (c 0).Carrier D.d)}
  {Φ : ∀ a, SymmetricProductSpace (c 0).Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (c (τ a)).Carrier D.d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : (c 0).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : (c (τ a)).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
  {P : SurfacePath D (c 0)}

include H in
/-- **Regular paths near a path without low discs** have one complex, and their isomorphism is the
identity, over each marked surface near that of the path. -/
theorem exists_nhds_changeIso_eq_eqToIso (hP : (markedData (c 0) A).IsPath P)
    (hlow : HasNoLowHatDiscs S m (c 0) P) (hV : V ⊆ symmetricHomeomorph (c 0).map '' A.nearDiagonal)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ g g' univ 0 V) :
    ∃ O ∈ 𝓝 P, ∀ᶠ a in 𝓝 0, ∀ q q' : SurfacePath D (c (τ a)), pullbackPath (Φ a) q ∈ O →
      pullbackPath (Φ a) q' ∈ O → ∀ (h : IsSurfaceRegular A q) (h' : IsSurfaceRegular A q'),
        surfaceComplex D W m S q = surfaceComplex D W m S q' ∧
          ∃ e, changeIso (W := W) (m := m) hk hS h h' = eqToIso e := by
  have hF' : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric
      (fun a => (markedData (c (τ a)) A).metric) univ 0 V :=
    { hF with
      invariant := fun a _ => (markedData (c (τ a)) A).toNearlySymmetricData.metric_mul_I
      area_eq := fun a _ => metric_markedData_trans A (c 0) (c (τ a)) }
  obtain ⟨O, hO, hev⟩ := exists_nhds_hasNoLowHatDiscs hk (fun x hx y h => (hS.closed x y h).1 hx)
    hS.antichain A.toNearlySymmetricData.isOpen_nearDiagonal A.toNearlySymmetricData.diagonal_subset
    subset_rfl hP hlow hV hF'
  obtain ⟨O', hO', hj⟩ := exists_nhds_joining hV hF' hP hO
  refine ⟨O', hO', ?_⟩
  filter_upwards [hev, hj] with a ha hj q q' hq hq' h h'
  have hp := isPath_surfaceData_iff.1 h.path
  have hp' := isPath_surfaceData_iff.1 h'.path
  obtain ⟨K, hK, hKp⟩ := hj q q' hp hp' hq hq'
  have hS' := isDiscSetting_marked (c (τ a)) hS
  obtain ⟨L, T, hL, hc⟩ := exists_slowJoining (D := markedDiagram D (c (τ a)))
    (A := markedData (c (τ a)) A) (S := markedGenerator D (c (τ a)) '' S) (b := m) (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top hK (fun t => (hKp t).1)
    (fun t => ha A (K t) (hKp t).1 (nearDiagonal_markedData (c (τ a)) A ▸ (hKp t).1.2.1) (hKp t).2)
    hk (fun x hx y h => (hS'.closed x y h).1 hx) hS'.antichain
    (isLowRegular_of_isRegularPath h _) (isLowRegular_of_isRegularPath h' _)
  exact ⟨surfaceComplex_eq_of_hasConstantStrips hS hL hc H hk h h',
    exists_changeIso_eq_eqToIso hS hL hc H hk h h'⟩

end RefinedNotions.SignedNaturality
