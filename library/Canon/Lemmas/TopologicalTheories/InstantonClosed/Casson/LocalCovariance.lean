/-
Gauge covariance of pull-backs, curvatures and loop holonomies for gauges defined on an open set.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerLinear

/-!
# Covariance for gauges on open sets

A gauge transformation defined on an open set conjugates the pulled back curvature there and the
holonomies of the loops in it.  Two connections whose pull-backs agree on a direction and at the
start of a line in it agree along the line as long as their curvatures do.

## Main results

* `FarTopology.InstantonClosed.Casson.layerCurvature_gaugeTransform`: the curvature.
* `FarTopology.InstantonClosed.Casson.layerHolonomy_eq_conj`: the holonomy.
* `FarTopology.InstantonClosed.Casson.layerPullback_eq_along_line`: propagation along a line.
-/

noncomputable section

open InstantonFloer.Closed Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M} {Ω : Set M} {g : M → ℍ[ℝ]}
  {A B : Form M}

omit [T2Space M] in
/-- The pull-back of a gauge transform. -/
theorem layerPullback_gaugeTransform {t : P} (hφ : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) φ t)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (φ t)) (hn : ‖g (φ t)‖ = 1) (v : P) :
    layerPullback e φ (gaugeTransform e g A) t v =
      star (g (φ t)) * layerPullback e φ A t v * g (φ t) +
        star (g (φ t)) * fderiv ℝ (g ∘ φ) t v := by
  have hi : (g (φ t))⁻¹ = star (g (φ t)) := inv_eq_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn]
    simp)
  rw [Manifold.fderiv_comp_eq_sum_coeff e.isFrame hφ hg v]
  simp only [layerPullback, layerCoeff, gaugeTransform, hi, Finset.mul_sum, Finset.sum_mul,
    smul_add, Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc, OrientedFrame.deriv]

/-- Near a point of its domain a gauge transform is that of a gauge transformation. -/
theorem exists_eventually_layerPullback_eq (hΩ : IsOpen Ω)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g Ω) (hn : ∀ y ∈ Ω, ‖g y‖ = 1) {t : P}
    (hφ : ContinuousAt φ t) (ht : φ t ∈ Ω) :
    ∃ k ∈ gaugeGroup M, k =ᶠ[𝓝 (φ t)] g ∧ ∀ᶠ t' in 𝓝 t, ∀ v,
      layerPullback e φ (gaugeTransform e g A) t' v =
        layerPullback e φ (gaugeTransform e k A) t' v := by
  obtain ⟨k, hk, hkg⟩ := exists_gaugeGroup_eventuallyEq hΩ hg hn ht
  refine ⟨k, hk, hkg, ?_⟩
  filter_upwards [hφ.eventually hkg.eventuallyEq_nhds] with t' ht' v
  simp only [layerPullback]
  exact Finset.sum_congr rfl fun a _ => congrArg _
    (gaugeTransform_congr_germ e ht'.symm (rfl : A a (φ t') = A a (φ t')))

/-- **The curvature is covariant.** -/
theorem layerCurvature_gaugeTransform [FiniteDimensional ℝ P]
    (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) (hA : IsConnection A) (hΩ : IsOpen Ω)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g Ω) (hn : ∀ y ∈ Ω, ‖g y‖ = 1) {t : P} (ht : φ t ∈ Ω)
    (v w : P) :
    layerCurvature e φ (gaugeTransform e g A) t v w =
      star (g (φ t)) * layerCurvature e φ A t v w * g (φ t) := by
  obtain ⟨k, hk, hkg, hev⟩ :=
    exists_eventually_layerPullback_eq (e := e) (A := A) hΩ hg hn hφ.continuous.continuousAt ht
  have hloc : layerCurvature e φ (gaugeTransform e g A) t v w =
      layerCurvature e φ (gaugeTransform e k A) t v w := by
    have hu : ∀ u, (fun t' => layerPullback e φ (gaugeTransform e g A) t' u) =ᶠ[𝓝 t]
        fun t' => layerPullback e φ (gaugeTransform e k A) t' u := fun u => hev.mono fun t' h => h u
    simp only [layerCurvature]
    rw [(hu w).fderiv_eq, (hu v).fderiv_eq, hev.self_of_nhds v, hev.self_of_nhds w]
  rw [hloc, layerCurvature_eq hφ (isConnection_gaugeTransform e hk hA),
    layerCurvature_eq hφ hA]
  simp only [starCurvature_gaugeTransform e hk hA, hkg.eq_of_nhds, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

/-- The pull-back of a gauge transform is smooth on the preimage of the domain. -/
theorem differentiableAt_layerPullback_gaugeTransform [FiniteDimensional ℝ P]
    (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) (hA : IsConnection A) (hΩ : IsOpen Ω)
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g Ω) (hn : ∀ y ∈ Ω, ‖g y‖ = 1) {t : P} (ht : φ t ∈ Ω)
    (v : P) : DifferentiableAt ℝ (fun t' => layerPullback e φ (gaugeTransform e g A) t' v) t := by
  obtain ⟨k, hk, -, hev⟩ :=
    exists_eventually_layerPullback_eq (e := e) (A := A) hΩ hg hn hφ.continuous.continuousAt ht
  exact (((contDiff_layerPullback hφ (isConnection_gaugeTransform e hk hA) v).differentiable
    (by simp)) t).congr_of_eventuallyEq (hev.mono fun t' h => h v)

omit [T2Space M] in
/-- **The holonomy is covariant**: a connection which is the gauge transform along a loop has
the conjugate holonomy. -/
theorem layerHolonomy_eq_conj {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hper : ∀ y, Function.Periodic (fun τ => φ (τ, y)) (2 * Real.pi))
    (hA : IsConnection A) (hB : IsConnection B) {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ r : ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (φ (t.1 + r, t.2)))
    (hn : ∀ r : ℝ, ‖g (φ (t.1 + r, t.2))‖ = 1)
    (heq : ∀ r : ℝ, layerPullback e φ B (t.1 + r, t.2) (layerVec 0) =
      layerPullback e φ (gaugeTransform e g A) (t.1 + r, t.2) (layerVec 0)) :
    layerHolonomy e φ B t = star (g (φ t)) * layerHolonomy e φ A t * g (φ t) := by
  set c : ℝ → M := fun r => φ (t.1 + r, t.2) with hcdef
  have hl : ∀ r, HasDerivAt (fun r' : ℝ => ((t.1 + r', t.2) : ℝ × EuclideanSpace ℝ (Fin 2)))
      (layerVec 0) r := fun r =>
    HasDerivAt.prodMk ((hasDerivAt_id r).const_add t.1) (hasDerivAt_const r t.2)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c :=
    (hs.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff).of_le (by simp)
  obtain ⟨_, u, hu, -⟩ := (existsUnique_holonomy e (fun a => (hA a).1.continuous) hc).exists
  have hac : ∀ (C : Form M) r, alongCurve e C c r =
      layerPullback e φ C (t.1 + r, t.2) (layerVec 0) := fun C r => alongCurve_comp hs (hl r)
  have hgc : ∀ r, HasDerivAt (g ∘ c) (fderiv ℝ (g ∘ φ) (t.1 + r, t.2) (layerVec 0)) r := fun r => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℍ[ℝ]) (g ∘ φ)
        (t.1 + r, t.2) := (hg r).comp _ ((hs _).mdifferentiableAt (by simp))
    exact hd.differentiableAt.hasFDerivAt.comp_hasDerivAt r (hl r)
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  have hone : ∀ r, g (c r) * star (g (c r)) = 1 ∧ star (g (c r)) * g (c r) = 1 := fun r => by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      show ‖g (c r)‖ = 1 from hn r]
    simp
  have hv : IsTransport e B c fun r => star (g (c r)) * u r * g (c 0) := by
    refine ⟨by simp [hu.1, (hone 0).2], fun r hr => ?_⟩
    have hsd : HasDerivWithinAt (fun r => star (g (c r)))
        (star (fderiv ℝ (g ∘ φ) (t.1 + r, t.2) (layerVec 0))) (Icc 0 (2 * Real.pi)) r := by
      simp only [← hS]
      exact (S.hasFDerivAt.comp_hasDerivAt r (hgc r)).hasDerivWithinAt
    refine ((hsd.mul (hu.2 r hr)).mul_const (g (c 0))).congr_deriv ?_
    rw [hac B, heq, layerPullback_gaugeTransform ((hs _).mdifferentiableAt (by simp)) (hg r) (hn r),
      hac A]
    set G := g (c r) with hG
    set D := fderiv ℝ (g ∘ φ) (t.1 + r, t.2) (layerVec 0)
    have hD : star D * G + star G * D = 0 := by
      have h1 : HasDerivAt (fun r => star (g (c r)) * g (c r)) (star D * G + star G * D) r := by
        have hsd' : HasDerivAt (fun r => star (g (c r))) (star D) r := by
          simp only [← hS]
          exact (S.hasFDerivAt.comp_hasDerivAt r (hgc r) :)
        exact hsd'.mul (hgc r)
      exact h1.unique ((hasDerivAt_const r (1 : ℍ[ℝ])).congr_of_eventuallyEq
        (Eventually.of_forall fun r' => (hone r').2))
    have hG' : φ (t.1 + r, t.2) = c r := rfl
    simp only [← hG]
    have hD' : star D = -(star G * D) * star G := by
      have : star D * G * star G = -(star G * D) * star G := by
        rw [eq_neg_of_add_eq_zero_left hD]
      rwa [mul_assoc, (hone r).1, mul_one] at this
    rw [hD']
    have h1 := (hone r).1
    calc _ = -(star G * D * star G * u r +
          star G * (layerPullback e φ A (t.1 + r, t.2) (layerVec 0) * u r)) * g (c 0) := by
            noncomm_ring
      _ = -(star G * D * star G * u r + star G * layerPullback e φ A (t.1 + r, t.2) (layerVec 0) *
          (G * star G) * u r) * g (c 0) := by rw [h1]; noncomm_ring
      _ = _ := by noncomm_ring
  rw [layerHolonomy, layerHolonomy,
    holonomy_eq_of_isTransport e (fun a => (hB a).1.continuous) hc hv,
    holonomy_eq_of_isTransport e (fun a => (hA a).1.continuous) hc hu]
  have h0 : c 0 = φ t := by simp [c]
  have h2 : c (2 * Real.pi) = φ t := hper t.2 t.1
  simp only [h0, h2]

variable [FiniteDimensional ℝ P]

/-- **Propagation along a line**: where a connection agrees with a gauge transform on the
direction of a line and their curvatures agree, they agree along the line once they do at its
start. -/
theorem layerPullback_eq_along_line (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) (hA : IsConnection A)
    (hB : IsConnection B) (hΩ : IsOpen Ω) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g Ω)
    (hn : ∀ y ∈ Ω, ‖g y‖ = 1) {t v w : P} {l h : ℝ}
    (hmem : ∀ σ ∈ Icc l h, φ (t + σ • v) ∈ Ω)
    (hv : ∀ t', φ t' ∈ Ω → layerPullback e φ (gaugeTransform e g A) t' v = layerPullback e φ B t' v)
    (hcurv : ∀ σ ∈ Icc l h, layerCurvature e φ B (t + σ • v) v w =
      star (g (φ (t + σ • v))) * layerCurvature e φ A (t + σ • v) v w * g (φ (t + σ • v)))
    (hl : layerPullback e φ (gaugeTransform e g A) (t + l • v) w =
      layerPullback e φ B (t + l • v) w) {σ : ℝ} (hσ : σ ∈ Icc l h) :
    layerPullback e φ (gaugeTransform e g A) (t + σ • v) w =
      layerPullback e φ B (t + σ • v) w := by
  refine (sub_eq_zero.1 (eq_zero_of_parallel
    (α := fun r => layerPullback e φ B (t + r • v) v)
    (β := fun r => layerPullback e φ B (t + r • v) w -
      layerPullback e φ (gaugeTransform e g A) (t + r • v) w)
    (fun r => re_layerPullback hB _ _) (fun r hr => ?_) (left_mem_Icc.2 (hσ.1.trans hσ.2))
    (by simp [hl]) hσ)).symm
  have hline : HasDerivAt (fun r : ℝ => t + r • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add t
  have hdB := ((contDiff_layerPullback (e := e) hφ hB w).differentiable (by simp)) (t + r • v)
  have hdA := differentiableAt_layerPullback_gaugeTransform (e := e) hφ hA hΩ hg hn (hmem r hr) w
  refine ((hdB.hasFDerivAt.comp_hasDerivAt r hline).sub
    (hdA.hasFDerivAt.comp_hasDerivAt r hline)).hasDerivWithinAt.congr_deriv ?_
  have hmem' : ∀ᶠ t' in 𝓝 (t + r • v), φ t' ∈ Ω :=
    hφ.continuous.continuousAt.eventually (hΩ.mem_nhds (hmem r hr))
  have hev : (fun t' => layerPullback e φ (gaugeTransform e g A) t' v) =ᶠ[𝓝 (t + r • v)]
      fun t' => layerPullback e φ B t' v := hmem'.mono fun t' => hv t'
  have hc := (hcurv r hr).trans
    (layerCurvature_gaugeTransform (e := e) hφ hA hΩ hg hn (hmem r hr) v w).symm
  simp only [layerCurvature, hev.fderiv_eq, hev.eq_of_nhds] at hc
  simp only [Ring.lie_def] at hc ⊢
  linear_combination (norm := noncomm_ring) hc

end FarTopology.InstantonClosed.Casson

end
