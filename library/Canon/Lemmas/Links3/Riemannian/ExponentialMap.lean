/-
The exponential map of a Riemannian manifold follows the geodesics.
-/
import Canon.Lemmas.Links3.Riemannian.GeodesicUnique
import Canon.Published3.Riemannian.ExponentialMap
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The exponential map follows the geodesics

* `Published3.Riemannian.exponentialMap_eq`: the exponential map at `v` is the point at time `1` of
  every geodesic with initial velocity `v`.
* `Published3.Riemannian.exponentialMap_smul`: the values at the multiples of `v`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
  {γ : ℝ → M} {p : M} {v : TangentSpace 𝓘(ℝ, E) p}

/-- **The exponential map follows the geodesics.** -/
theorem exponentialMap_eq [T2Space M] (h : IsGeodesicFrom g p v γ) : exponentialMap g p v = γ 1 := by
  have hv : v ∈ exponentialDomain g p := ⟨γ, h⟩
  rw [exponentialMap, dif_pos hv]
  have h' := hv.choose_spec
  exact IsGeodesicAt.eqOn isPreconnected_Icc h'.2.2 h.2.2 (left_mem_Icc.2 zero_le_one)
    (h'.1.trans h.1.symm) (h'.2.1.trans h.2.1.symm) (right_mem_Icc.2 zero_le_one)

/-- The geodesics for the multiples of a vector by numbers between zero and one. -/
theorem IsGeodesicFrom.smul (h : IsGeodesicFrom g p v γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsGeodesicFrom g p (s • v) fun t => γ (s * t) := by
  have h0 : ∀ r : ℝ, r = 0 → (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ r (1 : ℝ) : E) = v := by
    rintro _ rfl
    exact h.2.1
  refine ⟨(congrArg γ (mul_zero s)).trans h.1, (mfderiv_comp_mul (t := 0) ?_).trans
    (congrArg (s • ·) (h0 _ (mul_zero s))), fun t ht => (h.2.2 _ ?_).comp_mul⟩
  · exact (h.2.2 _ (by simp)).mdifferentiableAt
  · exact ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩

/-- The exponential map at the multiples of `v` runs through the geodesic with initial velocity
`v`. -/
theorem exponentialMap_smul [T2Space M] (h : IsGeodesicFrom g p v γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : exponentialMap g p (s • v) = γ s := by
  rw [exponentialMap_eq (h.smul hs), mul_one]

/-- **The exponential map near the zero vector.** It is defined on a ball about zero, and there it
is smooth; its derivative at zero is the identity. -/
theorem exists_contMDiffOn_exponentialMap [T2Space M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) (p : M) :
    ∃ r > 0, (∀ v : E, ‖v‖ < r → v ∈ exponentialDomain g p) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E => exponentialMap g p v) (Metric.ball 0 r) ∧
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => exponentialMap g p v) 0
        (ContinuousLinearMap.id ℝ E) := by
  have he := chart_mem_atlas E p
  have hp := mem_chart_source E p
  obtain ⟨r, Ex, Lg, h⟩ := _root_.Riemannian.exists_isExpNear
    (_root_.Riemannian.isMetricOn_chartMetric g he) ((chartAt E p).map_source hp)
  have h0 := Metric.mem_ball_self (x := chartAt E p p) h.pos
  let γ : E → ℝ → M := fun v t => (chartAt E p).symm (Ex (chartAt E p p, t • v))
  have hgeo : ∀ (v : E) (t : ℝ), t • v ∈ Metric.ball (0 : E) r → IsGeodesicAt g (γ v) t :=
    fun v t ht => by
    refine ⟨chartAt E p, he, _, ht, fun s hs => (chartAt E p).map_target (h.mem h0 hs), ?_⟩
    exact (isGeodesicOn_iff.1 ((h.geodesic _ h0 v).congr fun s hs =>
      (chartAt E p).right_inv (h.mem h0 hs))).2
  have hzero : ∀ v, γ v 0 = p := fun v => by
    simp only [γ, zero_smul, h.map_zero _ h0]
    exact (chartAt E p).left_inv hp
  have hchart : ∀ x : M, x = p → ∀ w : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) x w : E) = w := by
    intro x hx w
    subst hx
    exact (congrArg (fun L : E →L[ℝ] E => L w)
      (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) hp)).trans
      (tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source x))
  have hvel : ∀ v, (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (γ v) 0 (1 : ℝ) : E) = v := fun v => by
    have h1 := deriv_chart_comp (hgeo v 0 (by simpa using h.pos)).mdifferentiableAt he
      (by rwa [hzero v])
    have h2 : deriv (chartAt E p ∘ γ v) 0 = v := by
      refine (Filter.EventuallyEq.deriv_eq ?_).trans (h.deriv_zero _ h0 v)
      filter_upwards [(h.geodesic _ h0 v).isOpen.mem_nhds
        (show (0 : ℝ) • v ∈ Metric.ball (0 : E) r by simpa using h.pos)] with t ht
      exact (chartAt E p).right_inv (h.mem h0 ht)
    exact (hchart _ (hzero v) _).symm.trans (h1.symm.trans h2)
  have hγ : ∀ v : E, v ∈ Metric.ball (0 : E) r → IsGeodesicFrom g p v (γ v) := fun v hv =>
    ⟨hzero v, hvel v, fun t ht => hgeo v t (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1] at *
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv)⟩
  have hexp : EqOn (fun v : E => exponentialMap g p v)
      (fun v => (chartAt E p).symm (Ex (chartAt E p p, v))) (Metric.ball 0 r) := fun v hv =>
    (exponentialMap_eq (hγ v hv)).trans (by simp only [γ, one_smul])
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun v => (chartAt E p).symm (Ex (chartAt E p p, v))) (Metric.ball 0 r) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
      (contMDiffOn_iff_contDiffOn.2 (h.contDiffOn_right h0)) fun v hv => h.mem h0 hv
  refine ⟨r, h.pos, fun v hv => ⟨_, hγ v (mem_ball_zero_iff.2 hv)⟩, hs.congr hexp, ?_⟩
  let F : E → M := fun v => exponentialMap g p v
  have hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) F 0 :=
    ((hs.congr hexp).contMDiffAt (Metric.ball_mem_nhds 0 h.pos)).mdifferentiableAt (by simp)
  have hL : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F 0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    refine ContinuousLinearMap.ext fun v => ?_
    change E at v
    have h1 : HasFDerivAt (fun t : ℝ => t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) F ((0 : ℝ) • v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F 0 : E →L[ℝ] E) := by
      rw [zero_smul]
      exact hF.hasMFDerivAt
    have h3 := (h2.comp (0 : ℝ) h1.hasMFDerivAt).mfderiv
    have h4 : F ∘ (fun t : ℝ => t • v) =ᶠ[𝓝 0] γ v := by
      filter_upwards [(h.geodesic _ h0 v).isOpen.mem_nhds
        (show (0 : ℝ) • v ∈ Metric.ball (0 : E) r by simpa using h.pos)] with t ht using hexp ht
    have h5 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (h3.symm.trans h4.mfderiv_eq)
    have h6 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F 0 : E →L[ℝ] E) ((1 : ℝ) • v) = v := h5.trans (hvel v)
    rwa [one_smul] at h6
  exact hL ▸ hF.hasMFDerivAt

end Published3.Riemannian
