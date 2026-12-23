/-
The pushed circle crosses the verticals of a finger transversally.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.Sutured.NotTaut.FingerProfile

/-!
# Transversality in a finger

The graph of the profile meets the verticals at levels between zero and the height of the tip
where its slope is not zero, so in a disc a circle along the graph crosses a circle along such
verticals transversally.

## Main results

* `Sutured.deriv_fingerProfile_ne_zero`: the slope.
* `Sutured.signedArea_ne_zero_of_graph_of_verticals`: transversality.
-/

open Set Filter Topology Function
open FloerAnalysis (signedArea curveVelocity)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

/-- The slope of the profile where it is strictly between zero and the height of the tip. -/
theorem deriv_fingerProfile_ne_zero {y : ℝ} (h : fingerProfile y ∈ Ioo (0 : ℝ) (3 / 2)) :
    deriv fingerProfile y ≠ 0 := by
  have hy : |y| < 1 / 2 := abs_lt_of_fingerProfile_pos h.1
  have hy0 : y ≠ 0 := fun h0 => by
    rw [h0, fingerProfile_zero] at h
    exact lt_irrefl _ h.2
  have hsq : y ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs y]; gcongr
  have hne : 1 - 4 * y ^ 2 ≠ 0 := by linarith
  have h0 : HasDerivAt (fun u : ℝ => 1 - 4 * u ^ 2) (-(8 * y)) y := by
    simpa using (((hasDerivAt_pow 2 y).const_mul (4 : ℝ)).const_sub 1).congr_deriv
      (show -(4 * ((2 : ℕ) * y ^ (2 - 1))) = -(8 * y) by norm_num; ring)
  have hd : HasDerivAt (fun u : ℝ => 3 / 2 * Real.exp (1 - (1 - 4 * u ^ 2)⁻¹))
      (3 / 2 * (Real.exp (1 - (1 - 4 * y ^ 2)⁻¹) *
        -(-(-(8 * y)) / (1 - 4 * y ^ 2) ^ 2))) y :=
    ((((h0.inv hne).const_sub 1)).exp).const_mul (3 / 2)
  have hev : fingerProfile =ᶠ[𝓝 y] fun u => 3 / 2 * Real.exp (1 - (1 - 4 * u ^ 2)⁻¹) := by
    filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds hy)] with u hu
    exact fingerProfile_of_lt hu
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  simp only [neg_neg, ne_eq, mul_eq_zero, div_eq_zero_iff, neg_eq_zero, hy0,
    Real.exp_ne_zero, pow_eq_zero_iff two_ne_zero, hne, OfNat.ofNat_ne_zero, or_self,
    not_false_eq_true]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Transversality.**  In a disc a circle along verticals at finitely many levels strictly
between zero and the height of the tip crosses a circle along the graph of the profile
transversally. -/
theorem signedArea_ne_zero_of_graph_of_verticals {ψ : ℂ → S} {O : Set ℂ}
    (hψ : FloerAnalysis.BP.IsDisc ψ O) {c d : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ d)
    {s t : Circle} (hcv : HeegaardFloer.velocity c s ≠ 0)
    (hdv : HeegaardFloer.velocity d t ≠ 0) {L : Finset ℝ}
    (hL : (L : Set ℝ) ⊆ Ioo 0 (3 / 2)) (hcO : ∀ z ∈ O, ψ z ∈ range c → z.re ∈ L)
    (hdO : ∀ z ∈ O, ψ z ∈ range d → z.re = fingerProfile z.im) (hst : c s = d t)
    (hmem : c s ∈ ψ '' O) :
    signedArea (HeegaardFloer.velocity c s) (HeegaardFloer.velocity d t) ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨qc, hqc, hqce, hqcv⟩ := hψ.exists_lift hc
  obtain ⟨qd, hqd, hqde, -⟩ := hψ.exists_lift hd
  obtain ⟨w, hw, hwc⟩ := hmem
  have hθ : qc θ = w := hqce θ w hw hwc.symm
  have hφ : qd φ = w := hqde φ w hw (hst ▸ hwc.symm)
  -- what the lifts satisfy near the crossing
  have hnear : ∀ {e : Circle → S} {q : ℝ → ℂ} {u : ℝ}, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      (∀ v, ∀ z ∈ O, e (Circle.exp v) = ψ z → q v = z) → e (Circle.exp u) = ψ w →
      ∀ᶠ v in 𝓝 u, q v ∈ O ∧ ψ (q v) = e (Circle.exp v) := by
    intro e q u he hq hu
    filter_upwards [((hψ.isOpen_image hψ.isOpen subset_rfl).preimage
      (he.continuous.comp Circle.exp.continuous)).mem_nhds
      (show u ∈ _ from ⟨w, hw, hu.symm⟩)] with v hv
    obtain ⟨z, hz, hzv⟩ := hv
    obtain rfl := hq v z hz hzv.symm
    exact ⟨hz, hzv⟩
  have hcn := hnear hc hqce hwc.symm
  have hdn := hnear hd hqde (hst ▸ hwc.symm)
  have hcd : DifferentiableAt ℝ qc θ :=
    (hqc θ ⟨w, hw, hwc⟩).differentiableAt (by simp)
  have hdd : DifferentiableAt ℝ qd φ :=
    (hqd φ ⟨w, hw, hwc.trans hst⟩).differentiableAt (by simp)
  -- the lift of the vertical circle keeps its level
  have hre : (deriv qc θ).re = 0 := by
    have h1 : HasDerivAt (fun v => (qc v).re) (deriv qc θ).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hcd.hasDerivAt
    have hwL : w.re ∈ L := hcO w hw ⟨_, hwc.symm⟩
    have hev : (fun v => (qc v).re) =ᶠ[𝓝 θ] fun _ => w.re := by
      filter_upwards [hcn, h1.continuousAt.preimage_mem_nhds
        (((L.erase w.re).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp [hθ]))]
        with v hv hv'
      have hv1 : (qc v).re ∈ L := hcO _ hv.1 ⟨_, hv.2.symm⟩
      by_contra hne
      exact hv' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hv1⟩))
    exact h1.unique ((hasDerivAt_const θ w.re).congr_of_eventuallyEq hev)
  -- that of the pushed circle follows the graph
  have hgr : (deriv qd φ).re = deriv fingerProfile w.im * (deriv qd φ).im := by
    have h1 : HasDerivAt (fun v => (qd v).re) (deriv qd φ).re φ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ hdd.hasDerivAt
    have h2 : HasDerivAt (fun v => fingerProfile (qd v).im)
        (deriv fingerProfile w.im * (deriv qd φ).im) φ :=
      ((contDiff_fingerProfile.differentiable (by simp)) w.im).hasDerivAt.comp_of_eq φ
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ hdd.hasDerivAt) (by simp [hφ])
    exact h1.unique (h2.congr_of_eventuallyEq (hdn.mono fun v hv => hdO _ hv.1 ⟨_, hv.2.symm⟩))
  have hvel : ∀ {e : Circle → S} {q : ℝ → ℂ} {u : ℝ}, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      (∀ᶠ v in 𝓝 u, q v ∈ O ∧ ψ (q v) = e (Circle.exp v)) →
      curveVelocity (ψ ∘ q) u = HeegaardFloer.velocity e (Circle.exp u) := by
    intro e q u he hn
    rw [← FloerAnalysis.RegionIndex.curveVelocity_comp_exp ((he.comp contMDiff_circleExp).of_le (by simp))]
    exact FloerAnalysis.BP.curveVelocity_congr (hn.mono fun v hv => hv.2)
  have hnz : ∀ {e : Circle → S} {q : ℝ → ℂ} {u : ℝ}, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      (∀ᶠ v in 𝓝 u, q v ∈ O ∧ ψ (q v) = e (Circle.exp v)) → DifferentiableAt ℝ q u →
      HeegaardFloer.velocity e (Circle.exp u) ≠ 0 → deriv q u ≠ 0 := by
    intro e q u he hn hq hv h0
    rw [← hvel he hn] at hv
    rw [FloerAnalysis.BP.curveVelocity_comp (hψ.mdifferentiableAt hn.self_of_nhds.1) hq.hasDerivAt,
      h0] at hv
    exact hv (map_zero _)
  have hc0 : (deriv qc θ).im ≠ 0 := fun h =>
    hnz hc hcn hcd hcv (Complex.ext hre h)
  have hd0 : (deriv qd φ).im ≠ 0 := fun h => hnz hd hdn hdd hdv
    (Complex.ext (by rw [hgr, h, mul_zero]; rfl) h)
  have hg0 : deriv fingerProfile w.im ≠ 0 := by
    refine deriv_fingerProfile_ne_zero ?_
    rw [← hdO w hw ⟨_, (hst ▸ hwc.symm)⟩]
    exact hL (hcO w hw ⟨_, hwc.symm⟩)
  rw [← hvel hd hdn, hqcv θ ⟨w, hw, hwc⟩ hdd.hasDerivAt (hφ.trans hθ.symm)]
  simp only [FloerAnalysis.signedArea, hre, hgr, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero hc0 (mul_ne_zero hg0 hd0)

end Sutured

end
