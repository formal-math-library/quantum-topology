/-
The degree of a gauge transformation under homotopies, changes of frame and identifications.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RotationTerm
import Canon.Lemmas.InstantonFloer.Closed.DegreeAdditive
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.Manifold.FrameDerivLocal
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.InstantonFloer.UnitImaginary

/-!
# Invariance of the degree

The degree is the integral of a three-form of `g`, so it does not depend on the positive frame;
being an integer that varies continuously it is kept by homotopies; its integrand is local, so a
piece identified frame to frame outside of which both maps are `1` carries it from one manifold to
another.  The identity of the three-sphere has degree one.

## Main results

* `FarTopology.InstantonClosed.gaugeDegree_mul`: additivity.
* `FarTopology.InstantonClosed.gaugeDegree_eq_of_homotopy`: homotopy invariance.
* `FarTopology.InstantonClosed.gaugeDegree_frame_eq`: independence of the frame.
* `FarTopology.InstantonClosed.gaugeDegree_eq_of_piece`: the degree is local.
* `FarTopology.InstantonClosed.gaugeDegree_unitQuaternion`: the degree of the identity of `S³`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix.Norms.L2Operator Topology
open Set MeasureTheory Manifold InstantonFloer.Closed

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

/-- **The identity of the three-sphere has degree one.** -/
theorem gaugeDegree_unitQuaternion : gaugeDegree sphereModel unitQuaternion = 1 := by
  set q := unitQuaternion with hq
  have h : ∀ p, ⟪(q p)⁻¹ * sphereModel.deriv 0 q p,
      ((q p)⁻¹ * sphereModel.deriv 1 q p) * ((q p)⁻¹ * sphereModel.deriv 2 q p)⟫ =
      quatVolume p ![sphereModel.toFun 0 p, sphereModel.toFun 1 p, sphereModel.toFun 2 p] :=
    fun p => by
    have hne : q p ≠ 0 := fun h0 => by
      have h1 : ‖q p‖ = 1 := unitQuaternion_mem_gaugeGroup.2 p
      simp [h0] at h1
    rw [show (![sphereModel.toFun 0 p, sphereModel.toFun 1 p, sphereModel.toFun 2 p] :
      Fin 3 → TangentSpace (𝓡 3) p) = quatTriple p from rfl, quatVolume_quatTriple]
    simp only [OrientedFrame.deriv, hq, frameDeriv_unitQuaternion]
    rw [inv_mul_cancel_left₀ hne, inv_mul_cancel_left₀ hne, inv_mul_cancel_left₀ hne]
    simp [Quaternion.inner_def, imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  rw [gaugeDegree]
  simp only [h]
  rw [← integral_eq_integral_frameVolume_three (𝓡 3) (sphereOrientation 3) sphereModel.isFrame
    sphereModel.positive isSmoothForm_quatVolume.continuousInCharts, integral_quatVolume]
  field_simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- The degree is additive. -/
theorem gaugeDegree_mul {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M) :
    gaugeDegree e (g * h) = gaugeDegree e g + gaugeDegree e h := by
  show gaugeDegree e (fun x => g x * h x) = _
  simp only [gaugeDegree]
  rw [integral_tripleProduct_mul e hg hh, mul_add]

/-- **Homotopies keep the degree.** -/
theorem gaugeDegree_eq_of_homotopy {Gs : ℝ → M → ℍ[ℝ]}
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => Gs p.1 p.2)
    (hg : ∀ s, Gs s ∈ gaugeGroup M) (s t : ℝ) :
    gaugeDegree e (Gs s) = gaugeDegree e (Gs t) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have hc : Continuous fun s => gaugeDegree e (Gs s) := by
    have hd : ∀ a, Continuous fun p : ℝ × M => (Gs p.1 p.2)⁻¹ * e.deriv a (Gs p.1) p.2 := fun a => by
      simp only [fun p : ℝ × M => inv_eq_star_of_mem_gaugeGroup (hg p.1) p.2]
      exact (continuous_star.comp hs.continuous).mul
        (SeibergWitten.contMDiff_frameDeriv_family e.isFrame a hs).continuous
    refine Continuous.const_mul ?_ _
    have := continuousOn_integral_of_compact_support (μ := frameVolume e.toFun) (k := univ)
      (f := fun s x => ⟪(Gs s x)⁻¹ * e.deriv 0 (Gs s) x,
        ((Gs s x)⁻¹ * e.deriv 1 (Gs s) x) * ((Gs s x)⁻¹ * e.deriv 2 (Gs s) x)⟫) (s := univ)
      isCompact_univ ((hd 0).inner ((hd 1).mul (hd 2))).continuousOn
      (fun _ x _ hx => absurd (mem_univ x) hx)
    exact continuousOn_univ.1 this
  choose k hk using fun s => exists_int_gaugeDegree_eq e (hg s)
  have hk' : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    simpa [Function.comp_def, ← hk] using hc
  rw [hk, hk, PreconnectedSpace.constant (by infer_instance) hk' (x := s) (y := t)]

/-- **The degree does not depend on the frame.** -/
theorem gaugeDegree_frame_eq (e' : OrientedFrame o) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeDegree e g = gaugeDegree e' g := by
  let G : Gauge.GaugeTransformation (𝓡 3) M (Gauge.specialLinearMker 2) :=
    Gauge.GaugeTransformation.ofDet (fun x => Quaternion.toMatrixCLM (g x))
      (Quaternion.toMatrixCLM.contMDiff.comp hg.1) fun x => by
        show (Quaternion.toMatrix (g x)).det = 1
        rw [Quaternion.det_toMatrix, Quaternion.normSq_eq_norm_mul_self, hg.2 x]
        simp
  have key : ∀ e : OrientedFrame o,
      Manifold.integral (𝓡 3) o (G.maurerCartan.cubicFormOf (Gauge.traceCLM 2)) =
        ((-12 * (2 * Real.pi ^ 2) * gaugeDegree e g : ℝ) : ℂ) := by
    intro e
    have hθ : ∀ a x, G.maurerCartan x ![e.toFun a x] =
        Quaternion.toMatrix ((g x)⁻¹ * e.deriv a g x) := fun a x => by
      rw [G.maurerCartan_apply, G.differentialForm_apply, inv_eq_star_of_mem_gaugeGroup hg,
        map_mul, ← adjugate_toMatrix]
      congr 1
      exact frameDeriv_clm_apply e.toFun a Quaternion.toMatrixCLM
        (mdifferentiableAt_of_mem_gaugeGroup hg x)
    have hre : ∀ a x, ((g x)⁻¹ * e.deriv a g x).re = 0 := fun a x => by
      rw [inv_eq_star_of_mem_gaugeGroup hg]
      exact re_star_mul_deriv e hg a x
    rw [integral_eq_integral_frameVolume_three (𝓡 3) o e.isFrame e.positive
      (IsSmoothForm.continuousInCharts (𝓡 3) G.maurerCartan.isSmoothForm_cubicFormOf)]
    simp only [Gauge.Connection.cubicFormOf_apply Gauge.traceCLM_mul_comm, Gauge.traceCLM_apply,
      hθ, trace_mul_lie_toMatrix _ _ _ (hre 0 _) (hre 1 _) (hre 2 _)]
    rw [integral_complex_ofReal, integral_const_mul, gaugeDegree]
    congr 1
    field_simp
  have h := (key e).symm.trans (key e')
  exact mul_left_cancel₀ (by simp [Real.pi_ne_zero]) (Complex.ofReal_inj.1 h)

/-- **The degree is local.** -/
theorem gaugeDegree_eq_of_piece {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N]
    [BorelSpace N] [T2Space N] [CompactSpace N] {o' : Manifold.Orientation (𝓡 3) N}
    (f : OrientedFrame o') {τ : OpenPartialHomeomorph M N}
    (hτ : IsFrameIdentification e.toFun f.toFun τ) {G : M → ℍ[ℝ]} {h : N → ℍ[ℝ]}
    (hh : h ∈ gaugeGroup N) {K : Set M} (hK : IsCompact K)
    (hKτ : K ⊆ τ.source) (hGK : ∀ x ∉ K, G x = 1) (hhK : ∀ y ∉ τ '' K, h y = 1)
    (heq : ∀ x ∈ τ.source, h (τ x) = G x) :
    gaugeDegree e G = gaugeDegree f h := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  set F : N → ℝ := fun y => ⟪(h y)⁻¹ * f.deriv 0 h y,
    ((h y)⁻¹ * f.deriv 1 h y) * ((h y)⁻¹ * f.deriv 2 h y)⟫ with hF
  have hKc : IsCompact (τ '' K) := hK.image_of_continuousOn (τ.continuousOn.mono hKτ)
  have hint : Integrable F (frameVolume f.toFun) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
    simp only [hF, fun y => inv_eq_star_of_mem_gaugeGroup hh y]
    have hd : ∀ a, Continuous fun y => star (h y) * f.deriv a h y := fun a =>
      (continuous_star.comp hh.1.continuous).mul (f.contMDiff_deriv a hh.1).continuous
    exact (hd 0).inner ((hd 1).mul (hd 2))
  have hFout : ∀ y ∉ τ.target, F y = 0 := fun y hy => by
    have hy' : y ∈ (τ '' K)ᶜ := fun hy' => hy (image_subset_iff.2
      (fun x hx => τ.map_source (hKτ hx)) hy')
    simp only [hF, OrientedFrame.deriv,
      frameDeriv_eq_zero_of_eqOn hKc.isClosed.isOpen_compl hhK hy', mul_zero, inner_zero_left]
  have hFG : (fun x => ⟪(G x)⁻¹ * e.deriv 0 G x,
      ((G x)⁻¹ * e.deriv 1 G x) * ((G x)⁻¹ * e.deriv 2 G x)⟫) = τ.source.indicator (F ∘ τ) := by
    funext x
    by_cases hx : x ∈ τ.source
    · have hd : ∀ a, e.deriv a G x = f.deriv a h (τ x) := fun a => by
        have h1 : G =ᶠ[𝓝 x] h ∘ τ := Filter.mem_of_superset (τ.open_source.mem_nhds hx)
          fun z hz => (heq z hz).symm
        show frameDeriv e.toFun a G x = frameDeriv f.toFun a h (τ x)
        rw [← hτ.frameDeriv_comp hx a (mdifferentiableAt_of_mem_gaugeGroup hh _), frameDeriv,
          frameDeriv, h1.mfderiv_eq]
        rfl
      simp only [indicator_of_mem hx, Function.comp_apply, hF, hd, heq x hx]
    · have hx' : x ∈ Kᶜ := fun h => hx (hKτ h)
      simp only [indicator_of_notMem hx, OrientedFrame.deriv,
        frameDeriv_eq_zero_of_eqOn hK.isClosed.isOpen_compl hGK hx', mul_zero, inner_zero_left]
  simp only [gaugeDegree]
  rw [hFG, (hτ.integral_indicator_comp hint).2, setIntegral_eq_integral_of_forall_compl_eq_zero hFout]

end FarTopology.InstantonClosed
