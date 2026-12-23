/-
The round metric of the unit sphere.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.LocalImmersion
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Riemannian.ConstantCurvature
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The round sphere

* `Riemannian.IsUnitImmersionOn.curvature_eq`: the Gauss equation for a hypersurface of the unit
  sphere of dimension one less than the ambient space, `R(u, v) w = g(v, w) u - g(u, w) v`.
* `Riemannian.IsUnitImmersionOn.sectionalCurvature_eq`: its sectional curvatures are one.
* `Riemannian.sphereRoundMetric n`: the metric induced on `Sⁿ` by the inner product of `ℝⁿ⁺¹`.
* `Riemannian.hasConstantCurvature_sphereRoundMetric`: it has constant curvature one.
-/

open Set Filter Function Bundle
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {F : E → W}

/-- **Gauss equation.** A metric pulled back from the unit sphere of a space of one dimension
more has the curvature tensor of curvature one. -/
theorem IsUnitImmersionOn.curvature_eq (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1)
    (h : IsMetricOn g U) (hF : IsUnitImmersionOn g F U) {y : E} (hy : y ∈ U) (u v w : E) :
    curvature g y u v w = g y v w • u - g y u w • v := by
  have hT : ∀ z ∈ U, HasFDerivAt (immersionFrame F)
      ((ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) W (immersionFrame F z)).comp (frameForm g z))
      z := fun z hz => hF.hasFDerivAt_immersionFrame hdim h hz
  have hω : HasFDerivAt (frameForm g) (fderiv ℝ (frameForm g) y) y :=
    (((contDiffOn_frameForm h).contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  set T := immersionFrame F with hTdef
  set T' := fun z => (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) W (T z)).comp (frameForm g z)
    with hT'
  have hd : HasFDerivAt T' (fderiv ℝ T' y) y := by
    refine DifferentiableAt.hasFDerivAt ?_
    exact (((ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) W).differentiableAt).comp y
      (hT y hy).differentiableAt).clm_comp hω.differentiableAt
  have hsym := second_derivative_symmetric_of_eventually (f := T) (f' := T')
    (Filter.eventually_of_mem (h.isOpen.mem_nhds hy) hT) hd
  have key : ∀ a b : E, ∀ p : E × ℝ, fderiv ℝ T' y a b p =
      T y (frameForm g y a (frameForm g y b p)) +
        T y (fderiv ℝ (frameForm g) y a b p) := fun a b p => by
    have e1 := (hd.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const p y)
    have e2 := (hT y hy).clm_apply
      ((hω.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const p y))
    have := congrArg (fun L : E →L[ℝ] W => L a) (e1.unique e2)
    simpa [add_comm] using this
  have hz : ∀ p, frameForm g y u (frameForm g y v p) + fderiv ℝ (frameForm g) y u v p =
      frameForm g y v (frameForm g y u p) + fderiv ℝ (frameForm g) y v u p := fun p => by
    refine (hF.bijective_immersionFrame hdim h hy).1 ?_
    rw [map_add, map_add, ← key, ← key, hsym u v]
  have h1 := congrArg Prod.fst (hz (w, 0))
  simp only [Prod.fst_add, frameForm_apply, fderiv_frameForm_apply h hy, zero_smul, add_zero,
    neg_smul] at h1
  rw [h.curvature_eq hy]
  linear_combination (norm := module) h1

/-- A metric pulled back from the unit sphere of a space of one dimension more has all sectional
curvatures one. -/
theorem IsUnitImmersionOn.sectionalCurvature_eq (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1)
    (h : IsMetricOn g U) (hF : IsUnitImmersionOn g F U) {y : E} (hy : y ∈ U) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) : sectionalCurvature g y u v = 1 := by
  have hG : g y u u * g y v v - g y u v ^ 2 ≠ 0 := by
    have hu : u ≠ 0 := by simpa using huv.ne_zero 0
    have hx : g y u u • v - g y u v • u ≠ 0 := fun h0 => by
      have := LinearIndependent.pair_iff.1 huv (-g y u v) (g y u u)
        (by linear_combination (norm := module) h0)
      exact (h.pos y hy u hu).ne' this.2
    have hp := h.pos y hy _ hx
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h.symm y v u] at hp
    intro h0
    nlinarith [h.pos y hy u hu]
  unfold sectionalCurvature
  rw [hF.curvature_eq hdim h hy]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  rw [div_eq_one_iff_eq hG, h.symm y v u]
  ring

end Gauss

section Sphere

variable (n : ℕ)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The round metric in a chart: the inner product of `ℝⁿ⁺¹` pulled back by the inverse of the
chart. -/
def sphereRoundMetricIn (e : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (EuclideanSpace ℝ (Fin n))) (y : (EuclideanSpace ℝ (Fin n))) : (EuclideanSpace ℝ (Fin n)) →L[ℝ]
    (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  ((innerSL ℝ (E := (EuclideanSpace ℝ (Fin (n + 1)))) : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ)).bilinearComp
    (fderiv ℝ (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) y)
        (fderiv ℝ (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) y)

/-- The value of the round metric in a chart. -/
theorem sphereRoundMetricIn_apply (e : OpenPartialHomeomorph
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (EuclideanSpace ℝ (Fin n)))
    (y u v : (EuclideanSpace ℝ (Fin n))) :
    sphereRoundMetricIn n e y u v = ⟪fderiv ℝ (((↑) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin (n + 1))))
        ∘ e.symm) y u,
      fderiv ℝ (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) y v⟫ :=
  rfl

/-- The inclusion of the sphere, read in a chart, is smooth. -/
theorem contDiffAt_coe_comp_symm {e : OpenPartialHomeomorph
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    {y : (EuclideanSpace ℝ (Fin n))} (hy : y ∈ e.target) : ContDiffAt ℝ ∞
        (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) y :=
  contMDiffAt_iff_contDiffAt.1 <| (contMDiff_coe_sphere (n := n) (m := ∞) _).comp y <|
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hy)

/-- The inclusion of the sphere, read in a chart, is an immersion. -/
theorem injective_fderiv_coe_comp_symm {e : OpenPartialHomeomorph
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    {y : (EuclideanSpace ℝ (Fin n))} (hy : y ∈ e.target) :
    Injective (fderiv ℝ (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) y) := by
  have hs : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt (n := ∞) (by simp)
  have h := mfderiv_comp y ((contMDiff_coe_sphere (n := n) (m := ∞) _).mdifferentiableAt (by simp))
    hs
  rw [mfderiv_eq_fderiv] at h
  rw [h]
  let A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) e.symm
      y
  let B : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) e
      (e.symm y)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 n) he).comp_symm_deriv hy
  exact (injective_mvfderiv_subtypeVal_sphere (e.symm y)).comp
    (Function.LeftInverse.injective (g := B) fun u => congrArg
        (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L u) hBA :
      Injective A)

/-- The round metrics in the charts of the atlas form a metric of the sphere. -/
theorem isLocalMetric_sphereRoundMetricIn :
    LocalModels.IsLocalMetric (X := (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
        (sphereRoundMetricIn n) where
  contDiffOn e he := contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => by
    simp only [sphereRoundMetricIn_apply]
    intro y hy
    have hd := ((contDiffAt_coe_comp_symm n he hy).fderiv_right (m := ∞) (by simp))
    exact ((hd.clm_apply contDiffAt_const).inner ℝ (hd.clm_apply contDiffAt_const)).contDiffWithinAt
  symm e _ y _ u v := by
    simp only [sphereRoundMetricIn_apply]
    exact real_inner_comm _ _
  pos e he y hy u hu := by
    simp only [sphereRoundMetricIn_apply]
    rw [real_inner_self_eq_norm_sq]
    have : fderiv ℝ (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) y u ≠ 0 := fun h0 =>
      hu (injective_fderiv_coe_comp_symm n he hy (h0.trans (map_zero _).symm))
    positivity
  compat e he e' he' x hx hx' u v := by
    simp only [sphereRoundMetricIn_apply]
    have hev : (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)]
        ((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
            (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm := by
      filter_upwards [(e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds
        (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))] with z hz
      exact congrArg Subtype.val (e'.left_inv hz)
    have ht : DifferentiableAt ℝ (e' ∘ e.symm) (e x) :=
      (contMDiffAt_iff_contDiffAt.1 <|
        (contMDiffAt_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞) (IsManifold.subset_maximalAtlas he')
          (by rwa [e.left_inv hx])).comp (e x)
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hx)))).differentiableAt (by simp)
    have hc : (e' ∘ e.symm) (e x) = e' x := congrArg e' (e.left_inv hx)
    have h2 := fderiv_comp (e x)
      (g := ((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e'.symm) (f := e' ∘ e.symm)
      (hc ▸ (contDiffAt_coe_comp_symm n he' (e'.map_source hx')).differentiableAt (by simp)) ht
    rw [hev.fderiv_eq, hc] at h2
    rw [h2]
    rfl

/-- The round metric of the unit sphere `Sⁿ`: on each tangent space the inner product of
`ℝⁿ⁺¹`, carried by the derivative of the inclusion. -/
def sphereRoundMetric : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) => TangentSpace (𝓡 n) x) :=
  LocalModels.metric (isLocalMetric_sphereRoundMetricIn n)

/-- The round metric is the inner product of the images of tangent vectors in `ℝⁿ⁺¹`. -/
theorem sphereRoundMetric_inner (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (u v : TangentSpace (𝓡 n) x) :
    (sphereRoundMetric n).inner x u v =
      ⟪(mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1))))
          ((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          (EuclideanSpace ℝ (Fin (n + 1)))) x : (EuclideanSpace ℝ (Fin n)) →L[ℝ]
          (EuclideanSpace ℝ (Fin (n + 1)))) u,
        (mfderiv (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1))))
            ((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
            (EuclideanSpace ℝ (Fin (n + 1)))) x : (EuclideanSpace ℝ (Fin n)) →L[ℝ]
            (EuclideanSpace ℝ (Fin (n + 1)))) v⟫ := by
  rw [LocalModels.mfderiv_eq_fderiv_comp_symm
    ((contMDiff_coe_sphere (n := n) (m := ∞) x).mdifferentiableAt (by simp))]
  rfl

/-- The round metric has all sectional curvatures one. -/
theorem hasConstantCurvature_sphereRoundMetric : HasConstantCurvature (sphereRoundMetric n) 1 := by
  intro e he y hy u v huv
  refine ((isLocalMetric_sphereRoundMetricIn n).sectionalCurvature_chartMetric he hy u v).trans ?_
  have hm : IsMetricOn (sphereRoundMetricIn n e) e.target :=
    ⟨e.open_target, (isLocalMetric_sphereRoundMetricIn n).contDiffOn e he,
      fun z a b => (sphereRoundMetricIn_apply n e z a b).trans ((real_inner_comm _ _).trans
        (sphereRoundMetricIn_apply n e z b a).symm), (isLocalMetric_sphereRoundMetricIn n).pos e he⟩
  have hF : IsUnitImmersionOn (sphereRoundMetricIn n e)
      (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      (EuclideanSpace ℝ (Fin (n + 1)))) ∘ e.symm) e.target :=
    ⟨fun z hz => (contDiffAt_coe_comp_symm n he hz).contDiffWithinAt,
      fun z _ => ⟨mem_sphere_zero_iff_norm.1 (e.symm z).2, fun a b => rfl⟩⟩
  exact hF.sectionalCurvature_eq (by simp) hm hy huv

end Sphere

end Riemannian
