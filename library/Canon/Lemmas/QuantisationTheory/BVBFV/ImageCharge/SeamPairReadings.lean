/-
The joined propagator read near two seam points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamPairCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReadingSharp
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Two seam points

Near two different seam points the joined propagator, with its values on the seam, is read with
the kernel of the joined representatives as its differential, by the seam coordinates and the
heights, from a form of sharp orders below one half.

## Main results

* `QuantisationTheory.BVBFV.SeamPointData.isHalfReading_joinedEta`: the reading near two points.
* `QuantisationTheory.BVBFV.isHalfReading_joinedEta_both`: at every two seam points.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}

variable {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ} {s s' : G.S}
  {N N' : Set P.M} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {e : X ≃L[ℝ] SeamVector n × SeamVector n}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n}

section Pair

variable (hC : IsSeamCollar (k := n) G.seam V B p t δ)
  (D : SeamPointData G gf₁ gf₂ B s N) (D' : SeamPointData G gf₁ gf₂ B s' N')
include hC D D'

/-- **The values near two seam points.** -/
theorem SeamPointData.seamExtendedEta_eq_pullback (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    {g₁ g₂ : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {F : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin n]→L[ℝ] ℝ}
    (hg₁ : ∀ q ∈ pairQuadrant, g₁ q = (D.cut q.1 * D'.cut q.2) • piecePairForm c₁.gaugeData.eta
      (seamPointFst G s) D.Φ₁ (seamPointFst G s') D'.Φ₁ q)
    (hg₂ : ∀ q ∈ pairQuadrant, g₂ q = (D.cut q.1 * D'.cut q.2) • piecePairForm c₂.gaugeData.eta
      (seamPointSnd G s) D.Φ₂ (seamPointSnd G s') D'.Φ₂ q)
    (hF : (∀ z, 0 < z.2 0 → 0 < z.2 1 → F z = linearPullback (signedPairMap e 1 1) g₁ z) ∧
      (∀ z, z.2 0 < 0 → z.2 1 < 0 → F z = linearPullback (signedPairMap e (-1) (-1)) g₂ z) ∧
      (∀ z, 0 < z.2 0 → z.2 1 < 0 → F z = 0) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → z.2 0 < 0 → 0 < z.2 1 → |z.2 0| < D.width →
        |z.2 1| < D'.width → F z = (fibrePairing G.seamOrientation
            (seamPairForm c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s) D.Φ₂)
            (seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s')
              D'.Φ₁) (signedPairMap e (-1) 1 z)).compContinuousLinearMap
              (signedPairMap e (-1) 1))
    (hF₀ : (∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → z.2 0 = 0 → 0 < z.2 1 →
        F z = linearPullback (signedPairMap e 0 1) g₁ z) ∧
      (∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → z.2 0 < 0 → z.2 1 = 0 →
        F z = linearPullback (signedPairMap e (-1) 0) g₂ z) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → ((z.2 0 = 0 ∧ z.2 1 < 0) ∨ (0 < z.2 0 ∧ z.2 1 = 0) ∨
        (z.2 0 = 0 ∧ z.2 1 = 0)) → F z = 0)
    {x x' : P.M} (hx : x ∈ D.domain V p t) (hx' : x' ∈ D'.domain V p t) :
    seamExtendedEta G c₁ c₂ p eta (x, x') = Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      𝓘(ℝ, X × (Fin 2 → ℝ)) (seamPairCoordinates e p t s s') F (x, x') := by
  obtain ⟨hpp, hmm, hpm, hmp⟩ := hF
  obtain ⟨hp0, h0m, hzero⟩ := hF₀
  have hU : (seamPairCoordinates e p t s s' (x, x')).1 ∈ e ⁻¹' (D.near ×ˢ D'.near) := by
    simp only [seamPairCoordinates, pairHeightMap_apply, mem_preimage, e.apply_symm_apply]
    exact ⟨hx.1.2.2, hx'.1.2.2⟩
  have h2 : (seamPairCoordinates e p t s s' (x, x')).2 = ![t x, t x'] := by
    simp [seamPairCoordinates]
  rcases lt_trichotomy (t x) 0 with h | h | h
  · obtain ⟨z, hz, rfl, hk, hz', hT⟩ := D.snd_point hC hx h
    rcases lt_trichotomy (t x') 0 with h' | h' | h'
    · obtain ⟨w, hw, rfl, hk', hw', hT'⟩ := D'.snd_point hC hx' h'
      rw [seamExtendedEta_off G c₁ c₂ p eta
        (z := (G.fold (Sum.inr z), G.fold (Sum.inr w))) (inr_notMem_preimage_seam G hz)
        (inr_notMem_preimage_seam G hw)]
      refine (hJ.eta_inr_inr hz hw).trans (pullback_seamPairCoordinates_eq_piece hC
        c₂.gaugeData.eta (-1) (-1) hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
        (hmm _ (by simpa [h2] using h) (by simpa [h2] using h')) ?_ hz' hw'
          (foldTangentSnd G z).inverse
          (foldTangentSnd G w).inverse hT hT').symm
      rw [hg₂ _ ⟨by simpa using h.le, by simpa using h'.le⟩, hk, hk', one_mul, one_smul]
    · obtain ⟨⟨hk', -, hw'⟩, -, hT'⟩ := D'.seam_polarPoint hC hx'
      rw [seamExtendedEta_inr_seam G c₁ c₂ p eta hz ((hC.height_eq_zero_iff hx'.1.1).1 h')]
      refine (pullback_seamPairCoordinates_eq_piece hC
        c₂.gaugeData.eta (-1) 0 hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
        (h0m _ hU (by simpa [h2] using h) (by simpa [h2] using h')) ?_ hz' hw'
          (foldTangentSnd G z).inverse
          ((seamTangentSnd G (p x')).comp (footTangent G p x')) hT hT').symm
      rw [hg₂ _ ⟨by simpa using h.le, by simp⟩, hk, hk', one_mul, one_smul]
    · obtain ⟨w, hw, rfl, hk', hw', hT'⟩ := D'.fst_point hC hx' h'
      rw [seamExtendedEta_off G c₁ c₂ p eta
        (z := (G.fold (Sum.inr z), G.fold (Sum.inl w))) (inr_notMem_preimage_seam G hz)
        (inl_notMem_preimage_seam G hw)]
      refine ContinuousAlternatingMap.ext fun v => Eq.symm ?_
      refine (pullback_seamPairCoordinates_apply hC _ (-1) 1 hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
        (hmp _ hU (by simpa [h2] using h) (by simpa [h2] using h') (by simpa [h2] using hx.2)
          (by simpa [h2] using hx'.2)) v).trans ?_
      rw [fibrePairing_seamPairForm G c₁ c₂ _ (by rw [hz']; exact hz) (by rw [hw']; exact hw),
        hz', hw']
      refine Eq.trans ?_ (DFunLike.congr_fun (hJ.eta_inr_inl hz hw) v).symm
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
        ContinuousLinearMap.coe_prodMap', Prod.map]
      exact congrArg _ (funext fun i => Prod.ext (hT (v i).1) (hT' (v i).2))
  · have hz : x ∈ range G.seam := (hC.height_eq_zero_iff hx.1.1).1 h
    rcases lt_trichotomy (t x') 0 with h' | h' | h'
    · obtain ⟨w, hw, rfl, -⟩ := D'.snd_point hC hx' h'
      rw [seamExtendedEta_seam_inr G c₁ c₂ p eta hz hw]
      exact (pullback_seamPairCoordinates_eq_zero (hzero _ hU (by simp [h2, h, h']))).symm
    · rw [seamExtendedEta_seam_seam G c₁ c₂ p eta hz ((hC.height_eq_zero_iff hx'.1.1).1 h')]
      exact (pullback_seamPairCoordinates_eq_zero (hzero _ hU (by simp [h2, h, h']))).symm
    · obtain ⟨w, hw, rfl, hk', hw', hT'⟩ := D'.fst_point hC hx' h'
      obtain ⟨⟨hk, hz', -⟩, hT, -⟩ := D.seam_polarPoint hC hx
      rw [seamExtendedEta_seam_inl G c₁ c₂ p eta hz hw]
      refine (pullback_seamPairCoordinates_eq_piece hC
        c₁.gaugeData.eta 0 1 hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
        (hp0 _ hU (by simpa [h2] using h) (by simpa [h2] using h')) ?_ hz' hw'
          ((seamTangentFst G (p x)).comp (footTangent G p x))
          (foldTangentFst G w).inverse hT hT').symm
      rw [hg₁ _ ⟨by simp, by simpa using h'.le⟩, hk, hk', one_mul, one_smul]
  · obtain ⟨z, hz, rfl, hk, hz', hT⟩ := D.fst_point hC hx h
    rcases lt_trichotomy (t x') 0 with h' | h' | h'
    · obtain ⟨w, hw, rfl, -⟩ := D'.snd_point hC hx' h'
      rw [seamExtendedEta_off G c₁ c₂ p eta
        (z := (G.fold (Sum.inl z), G.fold (Sum.inr w))) (inl_notMem_preimage_seam G hz)
        (inr_notMem_preimage_seam G hw)]
      exact (hJ.eta_opposite z w hz hw).trans (pullback_seamPairCoordinates_eq_zero
        (hpm _ (by simpa [h2] using h) (by simpa [h2] using h'))).symm
    · rw [seamExtendedEta_inl_seam G c₁ c₂ p eta hz ((hC.height_eq_zero_iff hx'.1.1).1 h')]
      exact (pullback_seamPairCoordinates_eq_zero (hzero _ hU (by simp [h2, h, h']))).symm
    · obtain ⟨w, hw, rfl, hk', hw', hT'⟩ := D'.fst_point hC hx' h'
      rw [seamExtendedEta_off G c₁ c₂ p eta
        (z := (G.fold (Sum.inl z), G.fold (Sum.inl w))) (inl_notMem_preimage_seam G hz)
        (inl_notMem_preimage_seam G hw)]
      refine (hJ.eta_inl_inl hz hw).trans (pullback_seamPairCoordinates_eq_piece hC
        c₁.gaugeData.eta 1 1 hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
        (hpp _ (by simpa [h2] using h) (by simpa [h2] using h')) ?_ hz' hw'
          (foldTangentFst G z).inverse
          (foldTangentFst G w).inverse hT hT').symm
      rw [hg₁ _ ⟨by simpa using h.le, by simpa using h'.le⟩, hk, hk', one_mul, one_smul]

/-- **The differentials near two seam points**, on the strata. -/
theorem SeamPointData.leafKernel_eq_pullback (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual)
    {g₁ g₂ : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ}
    {A : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hg₁ : ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, D.cut r.1 = 1 ∧ D'.cut r.2 = 1) →
      extDeriv g₁ q = piecePairForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        c₁.gaugeData.eta) (seamPointFst G s) D.Φ₁ (seamPointFst G s') D'.Φ₁ q)
    (hg₂ : ∀ q ∈ pairQuadrant, (∀ᶠ r in 𝓝[pairQuadrant] q, D.cut r.1 = 1 ∧ D'.cut r.2 = 1) →
      extDeriv g₂ q = piecePairForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        c₂.gaugeData.eta) (seamPointSnd G s) D.Φ₂ (seamPointSnd G s') D'.Φ₂ q)
    (hA : (∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → z.2 0 = 0 → 0 < z.2 1 →
        A z = linearPullback (signedPairMap e 0 1) (extDeriv g₁) z) ∧
      (∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → z.2 0 < 0 → z.2 1 = 0 →
        A z = linearPullback (signedPairMap e (-1) 0) (extDeriv g₂) z) ∧
      ∀ z, z.1 ∈ e ⁻¹' (D.near ×ˢ D'.near) → ((z.2 0 = 0 ∧ z.2 1 < 0) ∨ (0 < z.2 0 ∧ z.2 1 = 0) ∨
        (z.2 0 = 0 ∧ z.2 1 = 0)) → A z = 0)
    {x x' : P.M} (hx : x ∈ D.domain V p t) (hx' : x' ∈ D'.domain V p t)
    (hxx : t x = 0 ∨ t x' = 0) :
    leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual (x, x') =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, X × (Fin 2 → ℝ))
        (seamPairCoordinates e p t s s') A (x, x') := by
  obtain ⟨hp0, h0m, hzero⟩ := hA
  have hU : (seamPairCoordinates e p t s s' (x, x')).1 ∈ e ⁻¹' (D.near ×ˢ D'.near) := by
    simp only [seamPairCoordinates, pairHeightMap_apply, mem_preimage, e.apply_symm_apply]
    exact ⟨hx.1.2.2, hx'.1.2.2⟩
  have h2 : (seamPairCoordinates e p t s s' (x, x')).2 = ![t x, t x'] := by
    simp [seamPairCoordinates]
  rcases lt_trichotomy (t x) 0 with h | h | h
  · have h' : t x' = 0 := hxx.resolve_left h.ne
    obtain ⟨z, hz, rfl, -, hz', hT⟩ := D.snd_point hC hx h
    obtain ⟨⟨-, -, hw'⟩, -, hT'⟩ := D'.seam_polarPoint hC hx'
    rw [hval.leafKernel_inr_seam hJ hz ((hC.height_eq_zero_iff hx'.1.1).1 h')
      fun he => hz (he ▸ mem_range_self _)]
    refine (pullback_seamPairCoordinates_eq_piece hC _ (-1) 0 hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
      (h0m _ hU (by simpa [h2] using h) (by simpa [h2] using h')) ?_ hz' hw'
          (foldTangentSnd G z).inverse
          ((seamTangentSnd G (p x')).comp (footTangent G p x')) hT hT').symm
    exact hg₂ _ ⟨by simpa using h.le, by simp⟩ (eventually_pair_eq_one
      (D.eventually_domain hx (by norm_num)) (D'.eventually_domain hx' (by norm_num)))
  · have hz : x ∈ range G.seam := (hC.height_eq_zero_iff hx.1.1).1 h
    rcases lt_trichotomy (t x') 0 with h' | h' | h'
    · obtain ⟨w, hw, rfl, -⟩ := D'.snd_point hC hx' h'
      rw [hval.leafKernel_seam_inr hJ hz hw]
      exact (pullback_seamPairCoordinates_eq_zero (hzero _ hU (by simp [h2, h, h']))).symm
    · rw [hval.leafKernel_seam_seam hz ((hC.height_eq_zero_iff hx'.1.1).1 h')]
      exact (pullback_seamPairCoordinates_eq_zero (hzero _ hU (by simp [h2, h, h']))).symm
    · obtain ⟨w, hw, rfl, -, hw', hT'⟩ := D'.fst_point hC hx' h'
      obtain ⟨⟨-, hz', -⟩, hT, -⟩ := D.seam_polarPoint hC hx
      rw [hval.leafKernel_seam_inl hJ hz hw fun he => hw (he ▸ mem_range_self _)]
      refine (pullback_seamPairCoordinates_eq_piece hC _ 0 1 hx.1.1 hx.1.2.1 hx'.1.1 hx'.1.2.1
        (hp0 _ hU (by simpa [h2] using h) (by simpa [h2] using h')) ?_ hz' hw'
          ((seamTangentFst G (p x)).comp (footTangent G p x))
          (foldTangentFst G w).inverse hT hT').symm
      exact hg₁ _ ⟨by simp, by simpa using h'.le⟩ (eventually_pair_eq_one
        (D.eventually_domain hx (by norm_num)) (D'.eventually_domain hx' (by norm_num)))
  · have h' : t x' = 0 := hxx.resolve_left h.ne'
    obtain ⟨z, hz, rfl, -⟩ := D.fst_point hC hx h
    rw [hval.leafKernel_inl_seam hJ hz ((hC.height_eq_zero_iff hx'.1.1).1 h')]
    exact (pullback_seamPairCoordinates_eq_zero (hzero _ hU (by simp [h2, h, h']))).symm

/-- **The reading near two seam points.** -/
theorem SeamPointData.isHalfReading_joinedEta (hflux : HasUnitFlux G B gf₁ gf₂)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (hval : IsSeamValued G c₁ c₂ p chi chiDual)
    (hNN' : Disjoint N N') {χ : G.S → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ)
    (h0 : ∀ a ∈ tsupport χ, G.seam a ∉ N)
    (h1 : ∀ a ∈ tsupport (fun a => 1 - χ a), G.seam a ∉ N') :
    IsHalfReading ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map p p)
      (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
      (G.seam s, G.seam s') (![fun x => t x.1, fun x => t x.2] : Fin 2 → P.M × P.M → ℝ) := by
  let e : EuclideanSpace ℝ (Fin (n + n)) ≃L[ℝ] SeamVector n × SeamVector n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨g₁, g₂, F, hF, ⟨hg₁v, hg₁d⟩, ⟨hg₂v, hg₂d⟩, hquad, hp0, h0m, hzero⟩ :=
    exists_seamPairSharp c₁ c₂ hC hflux D D' hNN' hχ h0 h1 e
      (finBasis ℝ (EuclideanSpace ℝ (Fin (n + n))))
      (U := e ⁻¹' (D.near ×ˢ D'.near))
      ((D.isOpen_near.prod D'.isOpen_near).preimage e.continuous) (fun x hx => hx)
  have hseam : ∀ {s₀ : G.S} {M : Set P.M} (E : SeamPointData G gf₁ gf₂ B s₀ M) {x : P.M},
      x ∈ E.domain V p t → G.seam (p x) ∈ M := fun E x hx => by
    simpa only [(extChartAt (𝓡 n) _).left_inv hx.1.2.1] using E.seam_mem hC hx.1.2.2
  have hc : ∀ {s₀ : G.S} {M : Set P.M} (E : SeamPointData G gf₁ gf₂ B s₀ M),
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) ∞ (fun x => extChartAt (𝓡 n) s₀ (p x))
        (E.domain V p t) := fun E =>
    contMDiffOn_extChartAt.comp (hC.contMDiffOn_retraction.mono fun x hx => hx.1.1)
      fun x hx => by simpa using hx.1.2.1
  let φ : P.M × P.M → EuclideanSpace ℝ (Fin (n + n)) :=
    fun y => e.symm (extChartAt (𝓡 n) s (p y.1), extChartAt (𝓡 n) s' (p y.2))
  have hΘ : (fun y => (φ y, fun i => (![fun x => t x.1, fun x => t x.2] :
      Fin 2 → P.M × P.M → ℝ) i y)) = seamPairCoordinates e p t s s' := funext fun y => by
    refine Prod.ext (by simp [φ, seamPairCoordinates]) (funext fun i => ?_)
    fin_cases i <;> simp [seamPairCoordinates]
  refine hF.isHalfReading (φ := φ) (by norm_num)
    ((D.isOpen_domain hC).1.prod (D'.isOpen_domain hC).1)
    ⟨(D.isOpen_domain hC).2, (D'.isOpen_domain hC).2⟩ (add_pos D.width_pos D'.width_pos)
    (fun y hy => Fin.forall_fin_two.2 ⟨hy.1.2.trans (lt_add_of_pos_right _ D'.width_pos),
      hy.2.2.trans (lt_add_of_pos_left _ D.width_pos)⟩)
    (Fin.forall_fin_two.2 ⟨(hC.contMDiff_height.comp contMDiff_fst).contMDiffOn,
      (hC.contMDiff_height.comp contMDiff_snd).contMDiffOn⟩) ?_
    (fun y hy => by simpa [φ] using ⟨hy.1.1.2.2, hy.2.1.2.2⟩)
    (fun y _ y' _ he => congrArg (fun q : G.S × G.S =>
      e.symm (extChartAt (𝓡 n) s q.1, extChartAt (𝓡 n) s' q.2)) he)
    (fun y hy => ?_) (fun y hy hy0 => ?_) (fun y hy hy0 => ?_)
  · exact (e.symm : SeamVector n × SeamVector n →L[ℝ] EuclideanSpace ℝ (Fin (n + n))
      ).contMDiff.comp_contMDiffOn (((hc D).comp contMDiff_fst.contMDiffOn fun y hy => hy.1
        ).prodMk_space ((hc D').comp contMDiff_snd.contMDiffOn fun y hy => hy.2))
  · rw [hΘ]
    exact D.seamExtendedEta_eq_pullback c₁ c₂ hC D' hJ hg₁v hg₂v hquad
      ⟨fun z a b c => (hp0 z a b c).1, fun z a b c => (h0m z a b c).1,
        fun z a b => (hzero z a b).1⟩ hy.1 hy.2
  · have hy₁ : y.1 ∉ range G.seam := fun h => hy0 0 ((hC.height_eq_zero_iff hy.1.1.1).2 h)
    have hy₂ : y.2 ∉ range G.seam := fun h => hy0 1 ((hC.height_eq_zero_iff hy.2.1.1).2 h)
    have hne : y.1 ≠ y.2 := fun he =>
      disjoint_left.1 hNN' (hseam D hy.1) (he ▸ hseam D' hy.2)
    exact (Manifold.extDeriv_congr_of_eventuallyEq (eventually_of_mem
      (((isClosed_range_joinedSeam G).isOpen_compl.prod
        (isClosed_range_joinedSeam G).isOpen_compl).mem_nhds
        (show y ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ from ⟨hy₁, hy₂⟩))
      fun z hz => seamExtendedEta_off G c₁ c₂ p eta hz.1 hz.2)).trans
        (hJ.extDeriv_eta hy₁ hy₂ hne)
  · rw [hΘ]
    exact D.leafKernel_eq_pullback c₁ c₂ hC D' hJ hval hg₁d hg₂d
      ⟨fun z a b c => (hp0 z a b c).2, fun z a b c => (h0m z a b c).2,
        fun z a b => (hzero z a b).2⟩ hy.1 hy.2 (Fin.exists_fin_two.1 hy0)


end Pair

/-- **The reading at every two seam points.** -/
theorem isHalfReading_joinedEta_both (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) {s s' : G.S} (hne : s ≠ s') :
    IsHalfReading ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map p p)
      (seamExtendedEta G c₁ c₂ p eta)
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
      (G.seam s, G.seam s') (![fun x => t x.1, fun x => t x.2] : Fin 2 → P.M × P.M → ℝ) := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n) (n := ⊤)
    (isClosed_singleton (x := s)) (isClosed_singleton (x := s'))
    (disjoint_singleton.2 hne)
  rw [nhdsSet_singleton] at h0 h1
  let N : Set P.M := V ∩ p ⁻¹' (tsupport χ)ᶜ
  let N' : Set P.M := V ∩ p ⁻¹' (tsupport fun a => 1 - χ a)ᶜ
  have hmem : ∀ {a : G.S} {T : Set G.S}, a ∉ T → G.seam a ∈ V ∩ p ⁻¹' Tᶜ := fun h =>
    ⟨hC.range_subset (mem_range_self _), by rwa [mem_preimage, hC.retraction_seam]⟩
  have hnot : ∀ {a : G.S} {T : Set G.S}, a ∈ T → G.seam a ∉ V ∩ p ⁻¹' Tᶜ := fun h h' => by
    rw [mem_inter_iff, mem_preimage, hC.retraction_seam] at h'
    exact h'.2 h
  obtain ⟨D⟩ := exists_seamPointData (gf₁ := gf₁) (gf₂ := gf₂) hC hpos hneg s (N := N)
    (hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen
      (isClosed_tsupport _).isOpen_compl)
    (hmem fun h => (notMem_tsupport_iff_eventuallyEq.2 h0) h)
  obtain ⟨D'⟩ := exists_seamPointData (gf₁ := gf₁) (gf₂ := gf₂) hC hpos hneg s' (N := N')
    (hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen
      (isClosed_tsupport _).isOpen_compl)
    (hmem fun h => (notMem_tsupport_iff_eventuallyEq.2
      (h1.mono fun a ha => show 1 - χ a = 0 by rw [ha, sub_self])) h)
  refine D.isHalfReading_joinedEta c₁ c₂ hC D' hflux hJ hval ?_ χ.contMDiff
    (fun a ha => hnot ha) (fun a ha => hnot ha)
  refine disjoint_left.2 fun x hx hx' => hx'.2 (subset_tsupport _ ?_)
  simp [image_eq_zero_of_notMem_tsupport hx.2]

end QuantisationTheory.BVBFV

end
