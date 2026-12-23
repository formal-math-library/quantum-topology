/-
Isometric charts of flat metrics.
-/
import Canon.Lemmas.Analysis.AffineIsometryRigidity
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeChart
import Canon.Riemannian.ConstantCurvature
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Isometric charts of flat metrics

A parallel frame of a flat metric is a closed one-form, so it is the differential of a local
isometry to Euclidean space.

* `Riemannian.Flat.exists_local_isometry`: the local isometry, in coordinates.
* `Riemannian.Flat.IsIsometricChart g Φ`: the chart `Φ` carries `g` to the inner product.
* `Riemannian.Flat.exists_isIsometricChart`: every point of a flat manifold has such a chart.
-/

open Set Metric Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Flat

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Coordinate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- **A flat metric in coordinates is locally Euclidean.** -/
theorem exists_local_isometry (h : IsMetricOn g U)
    (hR : ∀ y ∈ U, ∀ u v w, curvature g y u v w = 0) {c : E} (hc : c ∈ U) :
    ∃ r > 0, ball c r ⊆ U ∧ ∃ F : E → E, ContDiffOn ℝ ∞ F (ball c r) ∧
      ∀ y ∈ ball c r, ∀ u v, ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫ = g y u v := by
  obtain ⟨R, hR0, hRU⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  have hr : R / 2 < R := by linarith
  have hballU : closedBall c (R / 2) ⊆ U := (closedBall_subset_ball hr).trans hRU
  obtain ⟨A, hA, hAc, hAd⟩ := FlatPrimitive.exists_primitive (a := christoffelCLM g) hr
    (h.contDiffOn_christoffelCLM.mono hRU)
    fun x hx u v => FlatCone.christoffelCLM_flat h hR (hRU hx) u v
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_inner_eq (P := E) (W := E) rfl (g c)
    (fun p q => h.symm c p q) (fun p hp => h.pos c hc p hp)
  set T : E → E →L[ℝ] E := fun y => (Φ : E →L[ℝ] E).comp (A y) with hT
  have hTd : ∀ y ∈ ball c (R / 2), ∀ p,
      HasFDerivAt (fun z => T z p) ((T y).comp ((christoffelCLM g y).flip p)) y := by
    intro y hy p
    have := (Φ : E →L[ℝ] E).hasFDerivAt.comp y ((hAd y hy).clm_apply (hasFDerivAt_const p y))
    refine HasFDerivAt.congr_fderiv this ?_
    ext u
    simp [hT, ContinuousLinearMap.mul_def]
  have hTs : ContDiff ℝ ∞ T := contDiff_const.clm_comp hA
  have hTi := FlatCone.inner_eq_of_hasFDerivAt h (by linarith) hballU hTs.contDiffOn hTd
    (fun p q => by simp [hT, hAc, hΦ])
  -- the frame is a closed one-form, as the connection has no torsion
  have hclosed : ∀ y ∈ ball c (R / 2), ∀ u v, fderiv ℝ T y u v = fderiv ℝ T y v u := by
    intro y hy u v
    have key : ∀ a b, fderiv ℝ T y a b = T y (christoffel g y a b) := fun a b => by
      have e := congrArg (fun L : E →L[ℝ] E => L a)
        (((hTs.differentiable (by simp) y).hasFDerivAt.clm_apply
          (hasFDerivAt_const b y)).unique (hTd y hy b))
      simpa using e
    rw [key, key, christoffel_comm h.symm y u v]
  obtain ⟨F, hF⟩ := (convex_ball c (R / 2)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (hTs.differentiable (by simp)).differentiableOn hclosed
  have hFd : ∀ y ∈ ball c (R / 2), fderiv ℝ F y = T y := fun y hy => (hF y hy).fderiv
  refine ⟨R / 2, by linarith, ball_subset_closedBall.trans hballU, F, ?_, fun y hy u v => ?_⟩
  · refine (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).2
      ⟨fun y hy => (hF y hy).differentiableAt.differentiableWithinAt, ?_⟩
    exact hTs.contDiffOn.congr hFd
  · rw [hFd y hy, hTi y hy]

end Coordinate

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The partial homeomorphism `Φ` is smooth with a smooth inverse and carries the metric `g` to
the inner product of Euclidean space. -/
structure IsIsometricChart
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target
  metric_eq : ∀ p ∈ Φ.source, ∀ v w : EuclideanSpace ℝ (Fin n),
    innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) Φ p v)
      (mfderiv (𝓡 n) (𝓡 n) Φ p w) = g.inner p v w

namespace IsIsometricChart

variable {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The inverse of an isometric chart carries the inner product to the metric. -/
theorem metric_symm_eq (hΦ : IsIsometricChart g Φ) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Φ.target) (v w : EuclideanSpace ℝ (Fin n)) :
    g.inner (Φ.symm a) (mfderiv (𝓡 n) (𝓡 n) Φ.symm a v) (mfderiv (𝓡 n) (𝓡 n) Φ.symm a w) =
      inner ℝ v w := by
  have hm : Φ.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hΦ.contMDiffOn.mdifferentiableOn (by simp), hΦ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have key : ∀ u : EuclideanSpace ℝ (Fin n),
      (mfderiv (𝓡 n) (𝓡 n) Φ (Φ.symm a)) (mfderiv (𝓡 n) (𝓡 n) Φ.symm a u) = u := fun u =>
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
      (hm.comp_symm_deriv ha)
  refine (hΦ.metric_eq _ (Φ.map_target ha) _ _).symm.trans ?_
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) => inner ℝ a b) (key v) (key w)

/-- A restriction of an isometric chart is an isometric chart. -/
theorem restrOpen (hΦ : IsIsometricChart g Φ) {s : Set M} (hs : IsOpen s) :
    IsIsometricChart g (Φ.restrOpen s hs) :=
  ⟨hΦ.contMDiffOn.mono inter_subset_left, hΦ.contMDiffOn_symm.mono inter_subset_left,
    fun p hp => hΦ.metric_eq p hp.1⟩

end IsIsometricChart

/-- The curvature tensor of a flat metric vanishes in the charts of the atlas. -/
theorem curvature_chartMetric_eq_zero (hg : HasConstantCurvature g 0)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (u v w : EuclideanSpace ℝ (Fin n)) :
    curvature (chartMetric g.inner e) y u v w = 0 := by
  rw [(isMetricOn_chartMetric g he).curvature_eq_of_sectionalCurvature_eq hy (hg e he y hy),
    zero_smul]

/-- **Every point of a flat manifold has an isometric chart.** -/
theorem exists_isIsometricChart (hg : HasConstantCurvature g 0) (x : M) :
    ∃ Φ, IsIsometricChart g Φ ∧ x ∈ Φ.source := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hea : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hG := isMetricOn_chartMetric g hea
  have hxe : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr, hrt, F, hF, hFg⟩ := exists_local_isometry hG
    (fun y hy => curvature_chartMetric_eq_zero hg hea hy) (e.map_source hxe)
  have hball : ∀ y ∈ ball (e x) r, ContDiffAt ℝ ∞ F y := fun y hy =>
    hF.contDiffAt (isOpen_ball.mem_nhds hy)
  have hequiv : ∀ y ∈ ball (e x) r,
      ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt F (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y := by
    intro y hy
    have hinj : Function.Injective (fderiv ℝ F y).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hu0 => ?_
      have h := hG.pos y (hrt hy) u hu0
      rw [← hFg y hy, show fderiv ℝ F y u = 0 from hu, inner_zero_left] at h
      exact lt_irrefl _ h
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
      ((hball y hy).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨L, hL⟩ := hequiv _ (mem_ball_self hr)
  set P := ((hball _ (mem_ball_self hr)).toOpenPartialHomeomorph F hL (by simp)).restrOpen
    (ball (e x) r) isOpen_ball
  have hPf : ⇑P = F := rfl
  have hPV : P.source ⊆ ball (e x) r := fun y hy => hy.2
  have hPsymm : ContDiffOn ℝ ∞ P.symm P.target := fun z hz => by
    obtain ⟨L', hL'⟩ := hequiv _ (hPV (P.map_target hz))
    exact (P.contDiffAt_symm hz (by rw [hPf]; exact hL')
      (by rw [hPf]; exact hball _ (hPV (P.map_target hz)))).contDiffWithinAt
  have hmem : x ∈ (e.trans P).source :=
    ⟨hxe, (hball _ (mem_ball_self hr)).mem_toOpenPartialHomeomorph_source hL (by simp),
      mem_ball_self hr⟩
  refine ⟨e.trans P, ⟨?_, ?_, ?_⟩, hmem⟩
  · exact hF.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hea)).mono
        fun p hp => hp.1) fun p hp => hPV hp.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hea)).comp
      (hPsymm.contMDiffOn.mono fun z hz => hz.1) fun z hz => hz.2
  · intro p hp v w
    have hdm : MDifferentiableAt (𝓡 n) (𝓡 n) e p :=
      (mdifferentiable_of_mem_atlas (I := 𝓡 n) hea).mdifferentiableAt hp.1
    have hd : mfderiv (𝓡 n) (𝓡 n) (F ∘ e) p =
        (fderiv ℝ F (e p)).comp (mfderiv (𝓡 n) (𝓡 n) e p) := by
      exact (mfderiv_comp p ((hball _ (hPV hp.2)).contMDiffAt.mdifferentiableAt (by simp))
        hdm).trans (by rw [mfderiv_eq_fderiv]; rfl)
    show innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) (F ∘ e) p v)
      (mfderiv (𝓡 n) (𝓡 n) (F ∘ e) p w) = g.inner p v w
    rw [hd]
    exact (hFg (e p) (hPV hp.2) _ _).trans (chartMetric_apply_mfderiv g hea hp.1 v w)

end Riemannian.Flat
