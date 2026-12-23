/-
The linearised equation of a layer on infinitesimal gauge transformations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LineGauge
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# The linearised equation along the gauge orbit

An infinitesimal gauge transformation moves the holonomy based at a point by the bracket with
its value there, so the derivative of the gradient of a layer along it is the bracket with the
gradient, as the covariant curl of it is the bracket with the curvature.

## Main results

* `FarTopology.InstantonClosed.Casson.hasDerivAt_layerHolonomy_covDeriv`: the holonomy.
* `FarTopology.InstantonClosed.Casson.IsLayer.derivAlong_gradient_covDeriv`: the gradient.
* `FarTopology.InstantonClosed.Casson.starCovCurl_covDeriv_eq_lie`: the curvature.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M} {A : Form M} {γ : M → ℍ[ℝ]}
  (hA : IsConnection A) (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hre : ∀ x, (γ x).re = 0)
include hA hγ hre

/-- The covariant derivative of an imaginary function is a form of a connection. -/
theorem isConnection_covDeriv_of_smooth : IsConnection (covDeriv e A γ) := by
  obtain ⟨g, hgG, hgs, -, hv, -⟩ := exists_gauge_path (e := e) hA hγ hre
  exact hv ▸ isConnection_formVelocity hgs
    (fun s => isConnection_gaugeTransform e (hgG s) hA) 0

/-- **The covariant curl of an infinitesimal gauge transformation** is the bracket with the
curvature. -/
theorem starCovCurl_covDeriv_eq_lie (a : Fin 3) (x : M) :
    starCovCurl e A (covDeriv e A γ) a x = ⁅starCurvature e A a x, γ x⁆ := by
  obtain ⟨g, hgG, hgs, hgA, hv, hg0, hgd⟩ := exists_gauge_path (e := e) hA hγ hre
  have h1 := hasDerivAt_starCurvature (e := e) hgs 0 a x
  simp only [hgA, hv] at h1
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (g s x)) (star (γ x)) 0 := by
    simp only [← hL]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hgd x)
  have h2 := (hs.mul_const (starCurvature e A a x)).fun_mul (hgd x)
  refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))).trans ?_
  · exact starCurvature_gaugeTransform e (hgG s) hA a x
  · simp [congrFun hg0 x, Quaternion.star_eq_neg.2 (hre x), Ring.lie_def]
    abel

/-- **The holonomy based at a point along an infinitesimal gauge transformation.** -/
theorem hasDerivAt_layerHolonomy_covDeriv
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hper : ∀ y, Function.Periodic (fun τ => φ (τ, y)) (2 * Real.pi))
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun r : ℝ => layerHolonomy e φ (A + r • covDeriv e A γ) t)
      ⁅layerHolonomy e φ A t, γ (φ t)⁆ 0 := by
  have hb := isConnection_covDeriv_of_smooth (e := e) hA hγ hre
  set b := covDeriv e A γ with hbdef
  set q : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun p => φ (t.1 + p.1, p.2)
  have hsh : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (t.1 + p.1, p.2) := by fun_prop
  have hq : ∀ _ : Fin 1, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q :=
    fun _ => hs.comp hsh.contMDiff
  have hhol : ∀ {B : Form M}, IsConnection B →
      layerHolonomy e φ B t = loopHolonomy e 0 (fun _ : Fin 1 => q) B t.2 0 := fun {B} hB =>
    holonomy_eq_transport e (q := q) (hq 0) hB 0 t.2
  have hd := hasDerivAt_loopHolonomy e 0 hq hA hb 0 t.2
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun r => hhol (hA.add (hb.smul r)))
  rw [← hhol hA]
  set P := layerHolonomy e φ A t
  set a := loopPullback e q A
  set T : ℝ → ℍ[ℝ] := fun τ => LinearTransport.transport 0 a (τ, t.2)
  set c : ℝ → M := fun τ => q (τ, t.2)
  have ha : ContDiff ℝ ∞ a := contDiff_loopPullback e (hq 0) hA
  have hra := re_loopPullback e (q := q) hA
  have hc : ∀ τ, HasDerivAt (fun τ : ℝ => (τ, t.2)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) τ :=
    fun τ => (hasDerivAt_id τ).prodMk (hasDerivAt_const τ t.2)
  have hcm : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c :=
    (hq 0).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hval : ∀ (B : Form M) τ, loopPullback e q B (τ, t.2) = alongCurve e B c τ := fun B τ =>
    (alongCurve_comp (e := e) (A := B) (hq 0) (hc τ)).symm
  have hγc : ContDiff ℝ ∞ (γ ∘ c) := contMDiff_iff_contDiff.1 (hγ.comp hcm)
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hder : ∀ τ, HasDerivAt (fun τ => star (T τ) * γ (c τ) * T τ)
      (star (T τ) * loopPullback e q b (τ, t.2) * T τ) τ := fun τ => by
    have hT : HasDerivAt T (-a (τ, t.2) * T τ) τ :=
      LinearTransport.hasDerivAt_transport 0 ha τ t.2
    have hsT : HasDerivAt (fun r => star (T r)) (star (T τ) * a (τ, t.2)) τ := by
      simp only [← hL]
      refine (L.hasFDerivAt.comp_hasDerivAt τ hT).congr_deriv ?_
      rw [hL, hL, StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hra _), neg_neg]
    refine ((hsT.mul ((hγc.differentiable (by simp)) τ).hasDerivAt).mul hT).congr_deriv ?_
    rw [hval b τ, hbdef, alongCurve_covDeriv ((hcm τ).mdifferentiableAt (by simp))
      ((hγ _).mdifferentiableAt (by simp)), ← hval A τ]
    simp only [Pi.mul_apply, Function.comp_apply, Ring.lie_def, a]
    noncomm_ring
  have hcont : Continuous fun τ => star (T τ) * loopPullback e q b (τ, t.2) * T τ := by
    have h0 : Continuous T :=
      (LinearTransport.contDiff_transport 0 ha).continuous.comp (by fun_prop)
    exact ((LinearTransport.contDiff_quaternion_star.continuous.comp h0).mul
      ((contDiff_loopPullback e (hq 0) hb).continuous.comp (by fun_prop))).mul h0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ)
    (hcont.intervalIntegrable _ _)]
  have hP : T (2 * Real.pi) = P := (hhol hA).symm
  have hc0 : c 0 = φ t := by simp [c, q]
  have hc1 : c (2 * Real.pi) = φ t := hper t.2 t.1
  have hu := LinearTransport.star_mul_self_of_norm_eq_one
    (LinearTransport.norm_transport 0 ha hra (2 * Real.pi, t.2))
  rw [hP, hc0, hc1, show T 0 = 1 from LinearTransport.transport_zero 0 ha hra t.2, star_one,
    one_mul, mul_one, Ring.lie_def, mul_sub, ← mul_assoc, ← mul_assoc,
    show P * star P = 1 from hP ▸ hu.2, one_mul]
  abel

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {hφ : IsLayer e φ}
  {ν : Form M → Form M} (hν : ∀ B, IsConnection B → IsGradient e (hφ.datum.eval e) B (ν B))
include hν

/-- **The gradient along an infinitesimal gauge transformation.** -/
theorem IsLayer.derivAlong_gradient_covDeriv (a : Fin 3) (x : M) :
    derivAlong ν 1 A (covDeriv e A γ) a x = ⁅ν A a x, γ x⁆ := by
  have hb := isConnection_covDeriv_of_smooth (e := e) hA hγ hre
  by_cases hx : x ∈ φ '' (univ ×ˢ closedBall 0 (1 / 2))
  · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hx
    have ht' : ‖t.2‖ < 1 := (mem_closedBall_zero_iff.1 ht).trans_lt (by norm_num)
    obtain ⟨S, hS⟩ := exists_clm_eq_star
    let Q : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - S)
    have hQ : ∀ q, imPart q = Q q := fun q => by simp [imPart, Q, hS]
    have hH : HasDerivAt (fun r : ℝ => imPart (layerHolonomy e φ (A + r • covDeriv e A γ) t))
        ⁅imPart (layerHolonomy e φ A t), γ (φ t)⁆ 0 := by
      simp only [hQ]
      refine (Q.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_layerHolonomy_covDeriv hA hγ hre
        hφ.contMDiff hφ.periodic t)).congr_deriv ?_
      simp only [← hQ, imPart, Ring.lie_def, star_sub, StarMul.star_mul,
        Quaternion.star_eq_neg.2 (hre _), smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
        neg_mul, mul_neg]
      module
    rw [derivAlong, iteratedDeriv_one, (hφ.hasDerivAt_gradient hν hA hb ht' a hH).deriv,
      hφ.gradient_apply hA (hν A hA) ht' a, Ring.lie_def, Ring.lie_def, smul_mul_assoc,
      mul_smul_comm, ← smul_sub]
  · rw [IsLayer.derivAlong_gradient_eq_zero hν hA hb hx a,
      hφ.gradient_eq_zero hA (hν A hA) hx a, Ring.lie_def, zero_mul, mul_zero, sub_zero]

end FarTopology.InstantonClosed.Casson

end
