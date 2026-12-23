/-
The fields along a holomorphic disc at its edges, in the collars of the circles.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# Velocities at the edges of a disc

A field along a disc in a symmetric product of a surface moves the points of its tuples.  Near an
edge of the disc these points are different, and on the edge each of them is on a circle.  We
compute the velocity of such a point in the coordinates of a collar of the circle.  It is smooth,
and real on the edge.

## Main definition

* `SeibergWitten.HeegaardPlug.edgePoint`: the point of the strip with a given distance from an edge.

## Main results

* `SeibergWitten.HeegaardPlug.exists_contDiffOn_velocity`: the velocities in a collar are smooth.
* `SeibergWitten.HeegaardPlug.im_velocity_eq_zero`: on the edge they are real.
* `SeibergWitten.HeegaardPlug.exists_edgeVelocity`: the bounds.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Metric
open Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A collar in a chart. -/
theorem IsCollar.contDiffAt_comp {C : Set S} {w δ : ℝ} {P : ℂ → S} (h : IsCollar C w δ P)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {z : ℂ}
    (hz : |z.im| < δ) (hzφ : P z ∈ φ.source) :
    ContDiffAt ℝ ∞ (φ ∘ P) z ∧ (fderiv ℝ (φ ∘ P) z).IsInvertible := by
  have hU : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h1 := h.contMDiffOn.contMDiffAt (hU.mem_nhds hz)
  have h2 : ContDiffAt ℝ ∞ (φ ∘ P) z := ((contMDiffAt_of_mem_maximalAtlas
    (mem_maximalAtlas_real hφ) hzφ).comp z h1).contDiffAt
  have h3 : P =ᶠ[𝓝 z] φ.symm ∘ (φ ∘ P) := by
    filter_upwards [h1.continuousAt.eventually (φ.open_source.mem_nhds hzφ)] with y hy
    exact (φ.left_inv hy).symm
  have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm ((φ ∘ P) z) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hzφ))).mdifferentiableAt (by simp)
  have h5 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm ((φ ∘ P) z)).comp (fderiv ℝ (φ ∘ P) z) := by
    rw [h3.mfderiv_eq, mfderiv_comp z h4 (h2.differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv]
    rfl
  have h6 : Function.Injective (fderiv ℝ (φ ∘ P) z).toLinearMap := fun v w hvw =>
    h.injective_mfderiv z hz (by
      rw [h5]
      exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm ((φ ∘ P) z)) hvw)
  exact ⟨h2, (LinearEquiv.ofInjectiveEndo _ h6).toContinuousLinearEquiv, rfl⟩

/-- A collar in a chart: the velocity of a point that moves along the curve is real. -/
theorem IsCollar.im_eq_zero {C : Set S} {w δ : ℝ} {P : ℂ → S} (h : IsCollar C w δ P)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {z : ℂ}
    (hz : |z.im| < δ) (hzφ : P z ∈ φ.source) {γ : ℝ → ℂ} {v : ℂ}
    (hγ : HasDerivAt γ (fderiv ℝ (φ ∘ P) z v) 0) (h0 : γ 0 = φ (P z))
    (hC : ∀ᶠ s in 𝓝 0, φ.symm (γ s) ∈ C) : v.im = 0 := by
  obtain ⟨h1, A, hA⟩ := h.contDiffAt_comp hφ hz hzφ
  have h2 : HasStrictFDerivAt (φ ∘ P) (A : ℂ →L[ℝ] ℂ) z := hA ▸ h1.hasStrictFDerivAt (by simp)
  have h3 : HasDerivAt (fun s => h2.localInverse (φ ∘ P) A z (γ s)) v 0 := by
    have h4 := (show HasFDerivAt (h2.localInverse (φ ∘ P) A z) (A.symm : ℂ →L[ℝ] ℂ) (γ 0) from
      h0 ▸ h2.to_localInverse.hasFDerivAt).comp_hasDerivAt 0 hγ
    rwa [← hA, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
      at h4
  have h4 : h2.localInverse (φ ∘ P) A z (γ 0) = z := h0 ▸ h2.localInverse_apply_image
  have hU : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h5 : ∀ᶠ s in 𝓝 0, (h2.localInverse (φ ∘ P) A z (γ s)).im = 0 := by
    have h6 := h3.continuousAt.eventually (h4.symm ▸ hU.mem_nhds hz)
    have h7 : ∀ᶠ s in 𝓝 0, φ (P (h2.localInverse (φ ∘ P) A z (γ s))) = γ s :=
      hγ.continuousAt.tendsto.eventually (by
        rw [h0]
        exact h2.eventually_right_inverse)
    have h8 : ContinuousAt P z := (h.contMDiffOn.contMDiffAt (hU.mem_nhds hz)).continuousAt
    have h9 := h3.continuousAt.eventually (h4.symm ▸ h8.eventually (φ.open_source.mem_nhds hzφ))
    filter_upwards [h6, h7, h9, hC] with s h6 h7 h9 h10
    rw [← h7, φ.left_inv h9] at h10
    exact (h.mem_iff _ h6).1 h10
  have h6 := (imCLM.hasFDerivAt.comp_hasDerivAt 0 h3)
  exact h6.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h5)

variable [RiemannSurface S] [Nonempty S] {g : ℕ} {Tα Tβ : Set (SymmetricProductSpace S g)}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- The velocity of a point in the coordinates of a collar. -/
theorem exists_collarVelocity {C : Set S} {w δ : ℝ} {P : ℂ → S} (hP : IsCollar C w δ P)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : (ℝ × ℝ) × (Fin g → ℂ)} (hq : q ∈ V)
    (hn : (points (Φ q)).Nodup) {z : ℂ} (hz : |z.im| < δ) (hzq : P z ∈ points (Φ q)) :
    ∃ L : (Fin g → ℂ) →L[ℝ] ℂ, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → Φ q ∈ onePoint φ c r g →
      P z = φ.symm (c + coordinate φ c r (Φ q)) →
      pointVelocity Φ φ c r q = (fderiv ℝ (φ ∘ P) z).comp L := by
  set φ := chartAt ℂ (P z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hzφ : P z ∈ φ.source := mem_chart_source ℂ _
  obtain ⟨r, hr, hc, hqr⟩ := exists_mem_onePoint hn hzq hzφ
  have h1 := coordinate_eq_of_mem hqr hzq hzφ (by simpa using hr)
  obtain ⟨t, hpt, -, hpr, ht⟩ := exists_points_eq_cons_coordinate hqr
    (by rw [h1, add_sub_cancel, φ.left_inv hzφ])
  obtain ⟨h2, A, hA⟩ := hP.contDiffAt_comp hφ hz hzφ
  refine ⟨(A.symm : ℂ →L[ℝ] ℂ).comp (pointVelocity Φ φ (φ (P z)) r q),
    fun φ' hφ' c' r' hc' hqr' hz' => ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨t', hpt', hzφ', hpr', ht'⟩ := exists_points_eq_cons_coordinate hqr' hz'
  obtain rfl := (Multiset.cons_inj_right (P z)).1 (hpt.symm.trans hpt')
  have h3 : DifferentiableAt ℂ (φ' ∘ φ.symm) (φ (P z)) := by
    have h4 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm (φ (P z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hzφ))
    have h5 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ' (φ.symm (φ (P z))) := by
      rw [φ.left_inv hzφ]
      exact contMDiffAt_of_mem_maximalAtlas hφ' hzφ'
    exact (h5.comp _ h4).contDiffAt.differentiableAt (by simp)
  have h4 : φ' ∘ P =ᶠ[𝓝 z] (φ' ∘ φ.symm) ∘ (φ ∘ P) := by
    have hU : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [(hP.contMDiffOn.contMDiffAt (hU.mem_nhds hz)).continuousAt.eventually
      (φ.open_source.mem_nhds hzφ)] with y hy
    exact congrArg φ' (φ.left_inv hy).symm
  have h5 : fderiv ℝ (φ' ∘ P) z = deriv (φ' ∘ φ.symm) (φ (P z)) • (A : ℂ →L[ℝ] ℂ) := by
    rw [h4.fderiv_eq]
    exact (h3.hasDerivAt.complexToReal_fderiv.comp z
      (hA ▸ (h2.differentiableAt (by simp)).hasFDerivAt)).fderiv.trans (by ext; simp)
  rw [pointVelocity_eq h hφ hc hφ' hc' hq hpt ⟨hzφ, hpr⟩ ⟨hzφ', hpr'⟩
    (fun p hp => ⟨ht p hp, ht' p hp⟩), h5]
  simp

omit [Nonempty S] in
/-- Where the points of a disc are different, one that moves in a collar is the only one in a
coordinate disc. -/
theorem IsCollar.exists_onePoint {C : Set S} {w δ : ℝ} {P : ℂ → S} (hP : IsCollar C w δ P)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) {H : Set ℂ} {E : ℂ → ℝ × ℝ}
    (hE : ContinuousOn E H) (hEs : MapsTo E H strip) {F : ℂ → ℂ} (hF : ContinuousOn F H)
    (hFu : ∀ z ∈ H, (points (stripForm u (E z))).Nodup ∧ |(F z).im| < δ ∧
      P (F z) ∈ points (stripForm u (E z))) {z₀ : ℂ} (hz₀ : z₀ ∈ H) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∃ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target ∧
      ∀ᶠ z in 𝓝[H] z₀, stripForm u (E z) ∈ onePoint φ c r g ∧ P (F z) ∈ φ.source ∧
        P (F z) = φ.symm (c + coordinate φ c r (stripForm u (E z))) := by
  obtain ⟨hn, hzδ, hzu⟩ := hFu z₀ hz₀
  set φ := chartAt ℂ (P (F z₀))
  have hzφ : P (F z₀) ∈ φ.source := mem_chart_source ℂ _
  obtain ⟨r, hr, hc, hqr⟩ := exists_mem_onePoint hn hzu hzφ
  refine ⟨φ, IsManifold.chart_mem_maximalAtlas _, φ (P (F z₀)), r, hc, ?_⟩
  have hδo : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hPF : ContinuousWithinAt (fun z => P (F z)) H z₀ :=
    (hP.contMDiffOn.contMDiffAt (hδo.mem_nhds hzδ)).continuousAt.comp_continuousWithinAt (hF z₀ hz₀)
  have h2 : ContinuousWithinAt (fun z => stripForm u (E z)) H z₀ :=
    (StripDisc.continuousOn_stripForm u).comp hE hEs z₀ hz₀
  have h3 : {p | p ∈ φ.source ∧ ‖φ p - φ (P (F z₀))‖ < r} ∈ 𝓝 (P (F z₀)) := by
    have h4 : ContinuousAt (fun p => ‖φ p - φ (P (F z₀))‖) (P (F z₀)) :=
      ((φ.continuousAt hzφ).sub continuousAt_const).norm
    exact inter_mem (φ.open_source.mem_nhds hzφ) (h4.eventually (gt_mem_nhds (by simpa)))
  filter_upwards [h2.eventually ((isOpen_onePoint hc).mem_nhds hqr), hPF.eventually h3,
    self_mem_nhdsWithin] with z h4 h5 hz
  rw [coordinate_eq_of_mem h4 (hFu z hz).2.2 h5.1 h5.2, add_sub_cancel, φ.left_inv h5.1]
  exact ⟨h4, h5.1, rfl⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {ξ : StripSections g p}

/-- The velocities of a point along a disc in the coordinates of a collar are smooth. -/
theorem exists_contDiffOn_velocity {C : Set S} {w δ : ℝ} {P : ℂ → S} (hP : IsCollar C w δ P)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hξ : IsSectionOf Φ ρ ξ u) {H : Set ℂ} {E : ℂ → ℝ × ℝ} (hE : ContDiff ℝ ∞ E)
    (hEs : MapsTo E H strip) {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F H)
    (hFu : ∀ z ∈ H, (points (stripForm u (E z))).Nodup ∧ |(F z).im| < δ ∧
      P (F z) ∈ points (stripForm u (E z))) :
    ∃ L : ℂ → (Fin g → ℂ) →L[ℝ] ℂ, ContDiffOn ℝ ∞ L H ∧
      ∀ z ∈ H, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u (E z) ∈ onePoint φ c r g →
        P (F z) = φ.symm (c + coordinate φ c r (stripForm u (E z))) →
        pointVelocity Φ φ c r (E z, CR.rep ξ (E z)) = (fderiv ℝ (φ ∘ P) (F z)).comp (L z) := by
  have hV (z : ℂ) (hz : z ∈ H) : (E z, CR.rep ξ (E z)) ∈ V :=
    h.subset_source ⟨hEs hz, hξ.mem_ball _⟩
  have h1 (z : ℂ) : ∃ L : (Fin g → ℂ) →L[ℝ] ℂ, z ∈ H →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target →
        stripForm u (E z) ∈ onePoint φ c r g →
        P (F z) = φ.symm (c + coordinate φ c r (stripForm u (E z))) →
        pointVelocity Φ φ c r (E z, CR.rep ξ (E z)) = (fderiv ℝ (φ ∘ P) (F z)).comp L := by
    by_cases hz : z ∈ H
    · obtain ⟨hn, hzδ, hzu⟩ := hFu z hz
      rw [hξ.2 _ (hEs hz)] at hn hzu ⊢
      obtain ⟨L, hL⟩ := exists_collarVelocity hP h (hV z hz) hn hzδ hzu
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose L hL using h1
  refine ⟨L, fun z₀ hz₀ => ?_, hL⟩
  obtain ⟨φ, hφ, c, r, hc, hnear⟩ :=
    hP.exists_onePoint u hE.continuous.continuousOn hEs hF.continuousOn hFu hz₀
  obtain ⟨hqr, hzφ, -⟩ := hnear.self_of_nhdsWithin hz₀
  obtain ⟨h2, A, hA⟩ := hP.contDiffAt_comp hφ (hFu z₀ hz₀).2.1 hzφ
  have h3 : ContDiffWithinAt ℝ ∞ (fun z => (fderiv ℝ (φ ∘ P) (F z)).inverse) H z₀ := by
    have h4 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ (φ ∘ P) (F z₀)) :=
      hA ▸ contDiffAt_map_inverse A
    exact h4.comp_contDiffWithinAt z₀ ((h2.fderiv_right (m := ∞) (by simp)).comp_contDiffWithinAt z₀
      (hF z₀ hz₀))
  have h4 : ContDiffWithinAt ℝ ∞ (fun z => pointVelocity Φ φ c r (E z, CR.rep ξ (E z))) H z₀ := by
    have h5 : ContDiffOn ℝ ∞ (CR.rep ξ) strip := by
      refine (contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk
        (contMDiffOn_stripForm_of_smooth hsm)) fun q hq => (hξ.eq_inverse h hq).1)).congr
          fun q hq => (hξ.eq_inverse h hq).2.symm
    have h6 : ContDiffAt ℝ ∞ (pointVelocity Φ φ c r) (E z₀, CR.rep ξ (E z₀)) :=
      (contDiffOn_pointVelocity h hφ hc).contDiffAt
        ((h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
          (isOpen_onePoint hc)).mem_nhds ⟨hV z₀ hz₀,
            show Φ _ ∈ _ from hξ.2 _ (hEs hz₀) ▸ hqr⟩)
    exact h6.comp_contDiffWithinAt z₀ (hE.contDiffWithinAt.prodMk
      ((h5.comp hE.contDiffOn hEs) z₀ hz₀))
  refine (h3.clm_comp h4).congr_of_eventuallyEq_of_mem ?_ hz₀
  filter_upwards [hnear, self_mem_nhdsWithin] with z h5 hz
  obtain ⟨-, B, hB⟩ := hP.contDiffAt_comp hφ (hFu z hz).2.1 h5.2.1
  rw [hL z hz φ hφ c r hc h5.1 h5.2.2, ← hB, ContinuousLinearMap.inverse_equiv]
  ext
  simp

/-- On an edge of a disc the real fields move its points along the circles. -/
theorem im_velocity_eq_zero {b : Fin g → Circle → S} (hb : IsCurveFamily b) {i : Fin g} {w δ : ℝ}
    {P : ℂ → S} (hP : IsCollar (range (b i)) w δ P) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {q : ℝ × ℝ} (hq : q ∈ strip)
    (hT : ∀ v ∈ ball (0 : Fin g → ℂ) ρ, v ∈ realVectors g → Φ (q, v) ∈ torus (range ∘ b))
    {v₀ v : Fin g → ℂ} (hv₀ : v₀ ∈ ball (0 : Fin g → ℂ) ρ) (hr₀ : v₀ ∈ realVectors g)
    (hr : v ∈ realVectors g) {z : ℂ} (hz : |z.im| < δ) (hz0 : z.im = 0)
    (hn : (points (Φ (q, v₀))).Nodup) (hzq : P z ∈ points (Φ (q, v₀)))
    {L : (Fin g → ℂ) →L[ℝ] ℂ}
    (hL : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target →
      Φ (q, v₀) ∈ onePoint φ c r g → P z = φ.symm (c + coordinate φ c r (Φ (q, v₀))) →
      pointVelocity Φ φ c r (q, v₀) = (fderiv ℝ (φ ∘ P) z).comp L) : (L v).im = 0 := by
  have hV : (q, v₀) ∈ V := h.subset_source ⟨hq, hv₀⟩
  set φ := chartAt ℂ (P z)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hzφ : P z ∈ φ.source := mem_chart_source ℂ _
  obtain ⟨r, hr1, hc, hqr⟩ := exists_mem_onePoint hn hzq hzφ
  set c := φ (P z)
  have h1 : coordinate φ c r (Φ (q, v₀)) = 0 := by
    rw [coordinate_eq_of_mem hqr hzq hzφ (by simpa [c] using hr1), sub_self]
  have h2 := hL φ hφ c r hc hqr (by rw [h1, add_zero, φ.left_inv hzφ])
  -- the moved tuple
  set γ : ℝ → SymmetricProductSpace S g := fun s => Φ (q, v₀ + s • v)
  have hγ0 : γ 0 = Φ (q, v₀) := by simp [γ]
  have hd : DifferentiableAt ℝ (fun v => coordinate φ c r (Φ (q, v))) v₀ :=
    ((contDiffAt_coordinate h hφ hc hV hqr).differentiableAt (by simp)).comp v₀
      (hasFDerivAt_prodMk_right q v₀).differentiableAt
  have hline : HasDerivAt (fun s : ℝ => v₀ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add v₀
  have h3 : HasDerivAt (fun s => c + coordinate φ c r (γ s))
      (fderiv ℝ (φ ∘ P) z (L v)) 0 := by
    have h4 := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).const_add c
    rwa [show fderiv ℝ (fun v => coordinate φ c r (Φ (q, v))) v₀ v = fderiv ℝ (φ ∘ P) z (L v) from
      congrArg (fun l => l v) h2] at h4
  refine hP.im_eq_zero hφ hz hzφ h3 (by rw [hγ0, h1, add_zero]) ?_
  -- its point is on one of the circles, and the others are far
  have h4 : ContinuousAt γ 0 := by
    have h5 := (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV)).continuousAt
    exact ContinuousAt.comp_of_eq h5 (continuousAt_const.prodMk hline.continuousAt) (by simp)
  have h5 : ContinuousAt (fun s => φ.symm (c + coordinate φ c r (γ s))) 0 :=
    ContinuousAt.comp_of_eq (φ.continuousAt_symm (φ.map_source hzφ)) h3.continuousAt
      (by rw [hγ0, h1, add_zero])
  have h6 : ∀ᶠ s in 𝓝 0, ∀ k ≠ i, φ.symm (c + coordinate φ c r (γ s)) ∉ range (b k) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = i
    · exact .of_forall fun s h => (h hk).elim
    have h7 : P z ∉ range (b k) :=
      disjoint_left.1 (hb.disjoint (Ne.symm hk)) ((hP.mem_iff z hz).2 hz0)
    have h8 : IsClosed (range (b k)) := (isCompact_range (hb.continuous k)).isClosed
    filter_upwards [h5.eventually (h8.isOpen_compl.mem_nhds (show φ.symm _ ∈ (range (b k))ᶜ by
      rwa [hγ0, h1, add_zero, φ.left_inv hzφ]))] with s hs _ using hs
  have h7 : ∀ᶠ s : ℝ in 𝓝 0, v₀ + s • v ∈ ball (0 : Fin g → ℂ) ρ :=
    hline.continuousAt.eventually (isOpen_ball.mem_nhds (by simpa using hv₀))
  filter_upwards [h6, h7, h4.eventually ((isOpen_onePoint hc).mem_nhds (hγ0.symm ▸ hqr))]
    with s h6 h7 h8
  obtain ⟨a, ha, h9⟩ := hT _ h7 fun k => by simp [hr₀ k, hr k]
  obtain ⟨t, h10, -⟩ := exists_points_eq_cons_coordinate h8 rfl
  have h11 : φ.symm (c + coordinate φ c r (γ s)) ∈ points (mk a) := by
    rw [h9]
    exact h10 ▸ Multiset.mem_cons_self _ _
  obtain ⟨k, hk⟩ := mem_points_mk.1 h11
  by_cases hki : k = i
  · exact hk ▸ hki ▸ ha k
  · exact (h6 k hki (hk ▸ ha k)).elim

/-- The point of the strip with the distance `re z` from an edge. -/
def edgePoint (σ : ℝ) (z : ℂ) : ℝ × ℝ := (1 / 2 + σ * (1 / 2 - z.re), z.im)

/-- The point of the strip is a smooth function. -/
theorem contDiff_edgePoint (σ : ℝ) : ContDiff ℝ ∞ (edgePoint σ) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_const.sub reCLM.contDiff))).prodMk
    imCLM.contDiff

/-- The circles at an edge of a disc, and the collar of one of them.  Near the edge the points of
the tuples are different. -/
theorem exists_edgeCurves {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {δ κ ℓ : ℝ} {C : ℕ → ℝ} {j : Fin g ⊕ Fin g} {P : ℂ → S}
    {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ} (hℓ : 0 < ℓ) (hf : IsEdge (zeroSign j) κ ℓ C ν f)
    (hfu : ∀ s, ∀ r ∈ Ico 0 ℓ, |(f (s, r)).im| < δ ∧
      P (f (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) :
    ∃ (c : Fin g → Circle → S) (i : Fin g), IsCurveFamily c ∧ Sum.elim a b j = c i ∧
      (∀ z : ℂ, z.re = 0 → let q := edgePoint (zeroSign j) z
        (q = (0, z.im) ∨ q = (1, z.im)) ∧ CR.rep ξ q ∈ realVectors g ∧
          ∀ v ∈ ball (0 : Fin g → ℂ) ρ, Φ (q, v) ∈ torus (range ∘ c) ↔ v ∈ realVectors g) ∧
      ∃ ℓ' ∈ Ioc 0 ℓ, MapsTo (edgePoint (zeroSign j)) {z | z.re ∈ Ico 0 ℓ'} strip ∧
        ContDiffOn ℝ ∞ (fun z : ℂ => f (z.im, z.re)) {z | z.re ∈ Ico 0 ℓ'} ∧
        ∀ z : ℂ, z.re ∈ Ico 0 ℓ' → let q := edgePoint (zeroSign j) z
          (points (stripForm u q)).Nodup ∧ |(f (z.im, z.re)).im| < δ ∧
            P (f (z.im, z.re)) ∈ points (stripForm u q) := by
  have hx : u ⟨-I, by simp⟩ = x := hu.1 _ rfl
  have hy : u ⟨I, by simp⟩ = y := hu.2.1 _ rfl
  obtain ⟨c, i, hc, hci, hσ, hxT, hyT, hT⟩ : ∃ (c : Fin g → Circle → S) (i : Fin g),
      IsCurveFamily c ∧ Sum.elim a b j = c i ∧ (zeroSign j = 1 ∨ zeroSign j = -1) ∧
      x ∈ torus (range ∘ c) ∧ y ∈ torus (range ∘ c) ∧ ∀ t : ℝ,
        let q : ℝ × ℝ := (1 / 2 + zeroSign j * (1 / 2 - 0), t)
        (q = (0, t) ∨ q = (1, t)) ∧ CR.rep ξ q ∈ realVectors g ∧
          ∀ v ∈ ball (0 : Fin g → ℂ) ρ, Φ (q, v) ∈ torus (range ∘ c) ↔ v ∈ realVectors g := by
    cases j with
    | inl i =>
      refine ⟨a, i, ha, rfl, .inl rfl, hx ▸ hu.2.2.1 _ (by simp) (by simp),
        hy ▸ hu.2.2.1 _ (by simp) (by simp), fun t => ?_⟩
      rw [show (1 / 2 + zeroSign (.inl i : Fin g ⊕ Fin g) * (1 / 2 - 0) : ℝ) = 1 by
        norm_num [zeroSign]]
      exact ⟨.inr rfl, CR.rep_mem_right ξ t, h.edge_one t⟩
    | inr i =>
      refine ⟨b, i, hb, rfl, .inr rfl, hx ▸ hu.2.2.2 _ (by simp) (by simp),
        hy ▸ hu.2.2.2 _ (by simp) (by simp), fun t => ?_⟩
      rw [show (1 / 2 + zeroSign (.inr i : Fin g ⊕ Fin g) * (1 / 2 - 0) : ℝ) = 0 by
        norm_num [zeroSign]]
      exact ⟨.inl rfl, CR.rep_mem_left ξ t, h.edge_zero t⟩
  refine ⟨c, i, hc, hci, fun z hz => ?_, ?_⟩
  · rw [edgePoint, hz]
    exact hT z.im
  have hnT (s : SymmetricProductSpace S g) (hs : s ∈ torus (range ∘ c)) : (points s).Nodup := by
    obtain ⟨p, hp, rfl⟩ := hs
    refine nodup_points_mk.2 fun k l hkl => ?_
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) (hp k) (hkl ▸ hp l)
  have hstrip (t : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
      (1 / 2 + zeroSign j * (1 / 2 - r), t) ∈ strip := by
    refine ⟨?_, mem_univ _⟩
    rcases hσ with h3 | h3 <;> constructor <;> simp only [h3] <;> linarith [hr.1, hr.2]
  obtain ⟨r, hr, hO⟩ := exists_forall_stripForm_mem hu hσ isOpen_setOf_nodup (hnT x hxT) (hnT y hyT)
    fun t => hnT _ (by
      rw [hξ.2 _ (hstrip t ⟨le_rfl, zero_le_one⟩)]
      exact ((hT t).2.2 _ (hξ.mem_ball _)).2 (hT t).2.1)
  have hH {z : ℂ} (hz : z.re ∈ Ico 0 (min ℓ r)) : z.re ∈ Ico 0 ℓ ∧ z.re ∈ Icc 0 r :=
    ⟨⟨hz.1, hz.2.trans_le (min_le_left ℓ r)⟩, hz.1, hz.2.le.trans (min_le_right ℓ r)⟩
  refine ⟨min ℓ r, ⟨lt_min hℓ hr.1, min_le_left ℓ r⟩, fun z hz =>
    hstrip z.im ⟨(hH hz).2.1, (hH hz).2.2.trans hr.2⟩, ?_, fun z hz =>
      ⟨hO z.im z.re (hH hz).2, hfu z.im z.re (hH hz).1⟩⟩
  exact hf.contDiffOn.comp (t := univ ×ˢ Ioo (-ℓ) ℓ)
    (imCLM.contDiff.prodMk reCLM.contDiff).contDiffOn fun z hz =>
      ⟨mem_univ _, by linarith [hz.1], (hH hz).1.2⟩

/-- A smooth function near an edge that is zero far from the origin is bounded. -/
theorem exists_edge_bound {F : Type*} [Zero F] {η : ℝ × ℝ → F} (hη : HasCompactSupport η)
    {σ ℓ : ℝ} {m : ℂ → ℂ} (hℓ : 0 < ℓ) (hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ico 0 ℓ})
    (h0 : ∀ z, η (edgePoint σ z) = 0 → m z = 0) :
    ∃ K, ∀ z : ℂ, z.re ∈ Ioo 0 (ℓ / 2) →
      ‖m z‖ ≤ K ∧ ‖fderiv ℝ m z‖ ≤ K ∧ ‖m z - m (z.im * I)‖ ≤ K * z.re := by
  set H : Set ℂ := {z | z.re ∈ Ico 0 ℓ}
  have hHi (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : H ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_re).mem_nhds hz) fun z hz => ⟨hz.1.le, hz.2⟩
  have hH {z : ℂ} (hz : z.re ∈ Icc 0 (ℓ / 2)) : z ∈ H := ⟨hz.1, hz.2.trans_lt (half_lt_self hℓ)⟩
  have hHu : UniqueDiffOn ℝ H := uniqueDiffOn_convex ((convex_Ico 0 ℓ).linear_preimage reLm)
    ⟨(ℓ / 2 : ℝ), mem_interior_iff_mem_nhds.2 (hHi _ ⟨by simpa, by simpa using half_lt_self hℓ⟩)⟩
  obtain ⟨B, hB⟩ := hη.isCompact.isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 (ℓ / 2) ×ℂ Icc (-B) B) (f := fun z => (m z, fderivWithin ℝ m H z))
    ((hm.continuousOn.prodMk (hm.continuousOn_fderivWithin hHu (by simp))).mono
      fun z hz => hH hz.1)
  have hK' (z : ℂ) (hz : z.re ∈ Icc 0 (ℓ / 2)) :
      ‖m z‖ ≤ |K| ∧ ‖fderivWithin ℝ m H z‖ ≤ |K| := by
    by_cases hzη : edgePoint σ z ∈ tsupport η
    · have h1 : |z.im| ≤ B := (norm_snd_le (edgePoint σ z)).trans (mem_closedBall_zero_iff.1
        (hB hzη))
      have h2 := (hK z ⟨hz, abs_le.1 h1⟩).trans (le_abs_self K)
      exact ⟨(norm_fst_le _).trans h2, (norm_snd_le _).trans h2⟩
    · have h1 : m =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(contDiff_edgePoint σ).continuous.continuousAt.eventually
          ((isClosed_tsupport η).isOpen_compl.mem_nhds hzη)] with z' hz'
          using h0 z' (image_eq_zero_of_notMem_tsupport hz')
      rw [(h1.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h1.self_of_nhds, h1.self_of_nhds]
      simp
  refine ⟨|K|, fun z hz => ?_⟩
  have h1 := hK' z (Ioo_subset_Icc_self hz)
  rw [fderivWithin_of_mem_nhds (hHi z ⟨hz.1, hz.2.trans (half_lt_self hℓ)⟩)] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  have h2 : ‖m z - m (z.im * I)‖ ≤ |K| * ‖z - z.im * I‖ :=
    ((convex_Icc 0 (ℓ / 2)).linear_preimage reLm).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hm.differentiableOn (by simp) z (hH hz)).hasFDerivWithinAt).mono
        fun z hz => hH hz) (fun z hz => (hK' z hz).2)
        (show (z.im * I).re ∈ Icc 0 (ℓ / 2) by simpa using (half_pos hℓ).le) ⟨hz.1.le, hz.2.le⟩
  rwa [sub_eq_of_eq_add (re_add_im z).symm, norm_real, Real.norm_of_nonneg hz.1.le] at h2

/-- **At the edges** the fields along the disc move its points along the circles. -/
theorem exists_edgeVelocity {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {j : Fin g ⊕ Fin g} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hℓ : 0 < ℓ) (hP : IsCollar (range (Sum.elim a b j)) w δ P)
    (hf : IsEdge (zeroSign j) κ ℓ C ν f) (hfu : ∀ s, ∀ r ∈ Ico 0 ℓ, |(f (s, r)).im| < δ ∧
      P (f (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) :
    ∃ ℓ' ∈ Ioc 0 ℓ, ∀ {η : ℝ × ℝ → Fin g → ℂ}, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t : ℝ, η (0, t) ∈ realVectors g ∧ η (1, t) ∈ realVectors g) →
      ∃ (K : ℝ) (m : ℂ → ℂ), ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo 0 ℓ'} ∧
        (∀ z : ℂ, z.re ∈ Ioo 0 ℓ' → ‖m z‖ ≤ K ∧ ‖fderiv ℝ m z‖ ≤ K ∧ |(m z).im| ≤ K * z.re) ∧
        ∀ z : ℂ, z.re ∈ Ioo 0 ℓ' → let q : ℝ × ℝ := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
          (η q = 0 → m z = 0) ∧ (points (stripForm u q)).Nodup ∧
          ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target →
            stripForm u q ∈ onePoint φ c r g →
            P (f (z.im, z.re)) = φ.symm (c + coordinate φ c r (stripForm u q)) →
            pointVelocity Φ φ c r (q, CR.rep ξ q) (η q) =
              fderiv ℝ (φ ∘ P) (f (z.im, z.re)) (m z) := by
  obtain ⟨c, i, hc, hci, hT, ℓ₁, hℓ₁, hEs, hF, hFu⟩ := exists_edgeCurves ha hb hu h hξ hℓ hf hfu
  rw [hci] at hP
  have hE := contDiff_edgePoint (zeroSign j)
  obtain ⟨L, hL, hLφ⟩ := exists_contDiffOn_velocity hP h hsm hξ hE hEs hF hFu
  have hH {z : ℂ} (hz : z.re ∈ Ioo 0 (ℓ₁ / 2)) : z.re ∈ Ico 0 ℓ₁ :=
    ⟨hz.1.le, hz.2.trans (half_lt_self hℓ₁.1)⟩
  refine ⟨ℓ₁ / 2, ⟨half_pos hℓ₁.1, by linarith [hℓ₁.1, hℓ₁.2]⟩, fun {η} hη hηc hηr => ?_⟩
  set m : ℂ → ℂ := fun z => L z (η (edgePoint (zeroSign j) z))
  have hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ico 0 ℓ₁} := hL.clm_apply (hη.comp hE).contDiffOn
  have h0 (z : ℂ) (hz : η (edgePoint (zeroSign j) z) = 0) : m z = 0 := by
    simp only [m, hz, map_zero]
  obtain ⟨K, hK⟩ := exists_edge_bound hηc hℓ₁.1 hm h0
  refine ⟨K, m, hm.mono fun z hz => hH hz, fun z hz => ⟨(hK z hz).1, (hK z hz).2.1, ?_⟩,
    fun z hz => ⟨h0 z, (hFu z (hH hz)).1, fun φ hφ c r hc hq h1 => congrArg
      (fun l => l (η (edgePoint (zeroSign j) z))) (hLφ z (hH hz) φ hφ c r hc hq h1)⟩⟩
  set z₁ : ℂ := z.im * I
  have hz₁ : z₁.re = 0 := by simp [z₁]
  have h1 : (m z₁).im = 0 := by
    have h2 : z₁.re ∈ Ico 0 ℓ₁ := by
      rw [hz₁]
      exact ⟨le_rfl, hℓ₁.1⟩
    obtain ⟨h3, h4, h5⟩ := hT z₁ hz₁
    obtain ⟨h6, h7, h8⟩ := hFu z₁ h2
    have h9 := hLφ z₁ h2
    rw [hξ.2 _ (hEs h2)] at h6 h8 h9
    have h10 : η (edgePoint (zeroSign j) z₁) ∈ realVectors g := by
      rcases h3 with h3 | h3 <;> rw [h3]
      exacts [(hηr _).1, (hηr _).2]
    exact im_velocity_eq_zero hc hP h (hEs h2) (fun v hv hr => (h5 v hv).2 hr) (hξ.mem_ball _) h4
      h10 h7 (by rw [hz₁]; exact hf.im_eq_zero _) h6 h8 h9
  calc |(m z).im| = |(m z - m z₁).im| := by rw [sub_im, h1, sub_zero]
    _ ≤ _ := (abs_im_le_norm _).trans (hK z hz).2.2

end SeibergWitten.HeegaardPlug
