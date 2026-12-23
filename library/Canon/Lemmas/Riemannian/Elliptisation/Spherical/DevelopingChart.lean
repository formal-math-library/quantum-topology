/-
Isometric charts into the unit sphere of a metric of constant positive curvature.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.Sphere
import Canon.Riemannian.ConstantCurvature

/-!
# Charts into the sphere for metrics of constant positive curvature

Let `g` have constant curvature `κ > 0`.  For the metric `κ g`, whose curvature is one, each
point has a chart into the unit sphere that is a local isometry.

## Main results

* `Riemannian.SphereGeometry.exists_devChart`: the chart at a point.
* `Riemannian.SphereGeometry.exists_uniform_devChart`: on a compact manifold the charts may be
  taken to contain balls of one radius about their values.
-/

open Set Metric Filter Function Bundle TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

omit [FiniteDimensional ℝ E] in
/-- A positive multiple of a metric is a metric. -/
theorem IsMetricOn.smul (h : IsMetricOn g U) {k : ℝ} (hk : 0 < k) :
    IsMetricOn (fun z => k • g z) U where
  isOpen := h.isOpen
  contDiffOn := fun y hy => (contDiffAt_smul_aux (G := E →L[ℝ] E →L[ℝ] ℝ) contDiffAt_const
    (h.contDiffAt hy)).contDiffWithinAt
  symm z u v := by
    show k * g z u v = k * g z v u
    rw [h.symm z u v]
  pos z hz u hu := mul_pos hk (h.pos z hz u hu)

/-- A constant multiple of a metric has the same Christoffel symbols. -/
theorem IsMetricOn.christoffel_smul (h : IsMetricOn g U) {k : ℝ} (hk : 0 < k) {y : E}
    (hy : y ∈ U) (u v : E) :
    christoffel (fun z => k • g z) y u v = christoffel g y u v := by
  have hf : fderiv ℝ (fun z => k • g z) y = k • fderiv ℝ g y :=
    fderiv_const_smul ((h.contDiffAt hy).differentiableAt (by simp)) k
  rw [christoffel, ((h.smul hk).isInvertible hy).inverse_apply_eq]
  refine ContinuousLinearMap.ext fun w => ?_
  show christoffelLower (fun z => k • g z) y u v w = k * g y (christoffel g y u v) w
  rw [christoffel, (h.isInvertible hy).self_apply_inverse, christoffelLower_eq,
    christoffelLower_eq, hf]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The curvature tensor of the metric multiplied by its constant curvature `k > 0` is that of a
metric of curvature one. -/
theorem IsMetricOn.curvature_smul (h : IsMetricOn g U) {k : ℝ} (hk : 0 < k)
    (hK : ∀ y ∈ U, ∀ u v : E, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = k)
    {y : E} (hy : y ∈ U) (u v w : E) :
    curvature (fun z => k • g z) y u v w = (k • g y) v w • u - (k • g y) u w • v := by
  have hev : ∀ a b : E, (fun z => christoffel (fun z => k • g z) z a b) =ᶠ[𝓝 y]
      fun z => christoffel g z a b := fun a b => by
    filter_upwards [h.isOpen.mem_nhds hy] with z hz
    exact h.christoffel_smul hk hz a b
  have hc : curvature (fun z => k • g z) y u v w = curvature g y u v w := by
    simp only [curvature, (hev v w).fderiv_eq, (hev u w).fderiv_eq, h.christoffel_smul hk hy]
  rw [hc, h.curvature_eq_of_sectionalCurvature_eq hy (hK y hy)]
  simp [smul_sub, mul_smul]

end Scaling

namespace SphereGeometry

variable {n : ℕ}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}

/-- The partial diffeomorphism `Φ` of `M` into the unit sphere is an isometry for `κ g`. -/
def IsDevChart (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (κ : ℝ)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞) : Prop :=
  ∀ p ∈ Φ.source, ∀ v w : (EuclideanSpace ℝ (Fin n)),
    ⟪inclusionDeriv (Φ p) (mfderiv (𝓡 n) (𝓡 n) Φ p v),
      inclusionDeriv (Φ p) (mfderiv (𝓡 n) (𝓡 n) Φ p w)⟫ = κ * g.inner p v w

/-- An isometric chart is inverted by an isometry. -/
theorem IsDevChart.inner_mfderiv_symm {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞}
    (hΦ : IsDevChart g κ Φ) {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (ha : a ∈ Φ.target) (v w : EuclideanSpace ℝ (Fin n)) :
    κ * g.inner (Φ.symm a) (mfderiv (𝓡 n) (𝓡 n) Φ.symm a v)
        (mfderiv (𝓡 n) (𝓡 n) Φ.symm a w) =
      ⟪inclusionDeriv a v, inclusionDeriv a w⟫ := by
  have hp : Φ.symm a ∈ Φ.source := Φ.map_target ha
  have hid : (Φ ∘ Φ.symm) =ᶠ[𝓝 a] id :=
    Filter.eventually_of_mem (Φ.open_target.mem_nhds ha) fun b hb => Φ.right_inv hb
  have key : ∀ u : (EuclideanSpace ℝ (Fin n)), (mfderiv (𝓡 n) (𝓡 n) Φ (Φ.symm a))
      (mfderiv (𝓡 n) (𝓡 n) Φ.symm a u) = u := fun u => by
    have h1 := mfderiv_comp a (Φ.mdifferentiableAt (by simp) hp)
      (Φ.symm.mdifferentiableAt (by simp) ha)
    rw [hid.mfderiv_eq, mfderiv_id] at h1
    exact (congrArg (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => L u) h1).symm
  have h := hΦ _ hp (mfderiv (𝓡 n) (𝓡 n) Φ.symm a v) (mfderiv (𝓡 n) (𝓡 n) Φ.symm a w)
  rw [key v, key w] at h
  have hr : Φ (Φ.symm a) = a := Φ.right_inv ha
  rw [hr] at h
  exact h.symm

/-- **Isometric charts.** About each point of a manifold of constant curvature `κ > 0` there is a
chart into the unit sphere that is an isometry for `κ g`. -/
theorem exists_devChart (hg : HasConstantCurvature g κ) (hκ : 0 < κ) (q : M) :
    ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞, q ∈ Φ.source ∧ IsDevChart g κ Φ := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) q with he_def
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) q
  have hm := isMetricOn_chartMetric g he
  obtain ⟨r, hr, hrU, F, hF⟩ := exists_isUnitImmersionOn (W := (EuclideanSpace ℝ (Fin (n + 1)))) (by simp) (hm.smul hκ)
    (fun y hy => hm.curvature_smul hκ (hg e he) hy) (e.map_source (mem_chart_source (EuclideanSpace ℝ (Fin n)) q))
  let V : Opens M := ⟨e.source ∩ e ⁻¹' ball (e q) r, e.isOpen_inter_preimage isOpen_ball⟩
  have hV : ∀ p ∈ V, p ∈ e.source ∧ e p ∈ ball (e q) r := fun p hp => hp
  have hqV : q ∈ V := ⟨mem_chart_source (EuclideanSpace ℝ (Fin n)) q, mem_ball_self hr⟩
  have hdefault : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by simp
  let Fs : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := fun p =>
    if h : ‖F (e p)‖ = 1 then ⟨F (e p), mem_sphere_zero_iff_norm.2 h⟩ else ⟨_, hdefault⟩
  have hval : ∀ p ∈ V, (Fs p : EuclideanSpace ℝ (Fin (n + 1))) = F (e p) := fun p hp => by
    simp only [Fs, dif_pos (hF.2 _ (hV p hp).2).1]
  have hFe : ∀ p ∈ V, ContMDiffAt (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) ∞ (F ∘ e) p := fun p hp =>
    (hF.1.contDiffAt (isOpen_ball.mem_nhds (hV p hp).2)).contMDiffAt.comp p
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) (hV p hp).1)
  have hG : ContMDiff (𝓡 n) 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)))) ∞ fun z : V => F (e z) := fun z =>
    contMDiffAt_subtype_iff.2 (hFe z z.2)
  have hGs := hG.codRestrict_sphere (n := n) fun z : V =>
    mem_sphere_zero_iff_norm.2 (hF.2 _ (hV z z.2).2).1
  have hFs : ∀ p ∈ V, ContMDiffAt (𝓡 n) (𝓡 n) ∞ Fs p := fun p hp => by
    refine (contMDiffAt_subtype_iff (U := V) (x := ⟨p, hp⟩)).1 ?_
    refine (hGs ⟨p, hp⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    exact Subtype.ext (hval z z.2)
  have hinner : ∀ p ∈ V, ∀ v w : (EuclideanSpace ℝ (Fin n)),
      ⟪inclusionDeriv (Fs p) (mfderiv (𝓡 n) (𝓡 n) Fs p v),
        inclusionDeriv (Fs p) (mfderiv (𝓡 n) (𝓡 n) Fs p w)⟫ = κ * g.inner p v w := by
    intro p hp v w
    obtain ⟨hps, hpb⟩ := hV p hp
    have key : ∀ u : (EuclideanSpace ℝ (Fin n)), inclusionDeriv (Fs p) (mfderiv (𝓡 n) (𝓡 n) Fs p u) =
        fderiv ℝ F (e p) (mfderiv (𝓡 n) (𝓡 n) e p u) := fun u => by
      have hev : (((↑) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → (EuclideanSpace ℝ (Fin (n + 1)))) ∘ Fs) =ᶠ[𝓝 p] F ∘ e :=
        Filter.eventually_of_mem (V.2.mem_nhds hp) hval
      have h1 := mfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp)
        (x := Fs p)) ((hFs p hp).mdifferentiableAt (by simp)) u
      have h2 := mfderiv_comp_apply p
        ((hF.1.contDiffAt (isOpen_ball.mem_nhds hpb)).differentiableAt
          (by simp)).mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
          hps).mdifferentiableAt (n := ∞) (by simp)) u
      rw [hev.mfderiv_eq] at h1
      exact h1.symm.trans (h2.trans (by rw [mfderiv_eq_fderiv]; rfl))
    rw [key, key]
    refine ((hF.2 _ hpb).2 _ _).trans ?_
    exact congrArg (κ * ·) (chartMetric_apply_mfderiv g he hps v w)
  have hbij : Bijective (mfderiv (𝓡 n) (𝓡 n) Fs q) := by
    let A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) := mfderiv (𝓡 n) (𝓡 n) Fs q
    have hinj : Injective (A : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      by_contra h0
      have h1 := hinner q hqV v v
      have h2 : 0 < κ * g.inner q v v := mul_pos hκ (g.pos q v h0)
      rw [← h1] at h2
      have hv' : mfderiv (𝓡 n) (𝓡 n) Fs q v = (0 : EuclideanSpace ℝ (Fin n)) := hv
      rw [hv'] at h2
      rw [map_zero, inner_zero_left] at h2
      exact lt_irrefl _ h2
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (A : (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))) hinj⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (V.2.mem_nhds hqV) fun p hp => hFs p hp) hbij
  let e' := Φ.toOpenPartialHomeomorph.restrOpen V V.2
  let Φ' : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨Φ', ⟨hqΦ, hqV⟩, fun p hp v w => ?_⟩
  have hev : Fs =ᶠ[𝓝 p] Φ := Filter.eventually_of_mem (Φ.open_source.mem_nhds hp.1) hΦ
  have := hinner p hp.2 v w
  rw [hev.mfderiv_eq, hev.self_of_nhds] at this
  exact this

/-- **Charts of a uniform size.** On a compact manifold of constant curvature `κ > 0` there is
`r > 0` such that each point lies in an isometric chart into the sphere whose image contains the
ball of radius `r` about the image of the point. -/
theorem exists_uniform_devChart [CompactSpace M] (hg : HasConstantCurvature g κ) (hκ : 0 < κ) :
    ∃ r > 0, ∀ p : M, ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞,
      p ∈ Φ.source ∧ IsDevChart g κ Φ ∧ ball (Φ p) r ⊆ Φ.target := by
  choose Φ hq hΦ using exists_devChart hg hκ
  have hR : ∀ q, ∃ ρ > 0, ball (Φ q q) ρ ⊆ (Φ q).target := fun q =>
    Metric.isOpen_iff.1 (Φ q).open_target _ ((Φ q).map_source (hq q))
  choose ρ hρ hball using hR
  let O : M → Set M := fun q => (Φ q).source ∩ Φ q ⁻¹' ball (Φ q q) (ρ q / 2)
  have hO : ∀ q, O q ∈ 𝓝 q := fun q =>
    ((Φ q).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hq q, mem_ball_self (half_pos (hρ q))⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover O hO
  obtain ⟨r, hr, hrle⟩ : ∃ r > 0, ∀ q ∈ t, r ≤ ρ q / 2 := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by simp [h] at hq⟩
    · exact ⟨t.inf' h fun q => ρ q / 2, (Finset.lt_inf'_iff h).2 fun q _ => half_pos (hρ q),
        fun q hq => Finset.inf'_le _ hq⟩
  refine ⟨r, hr, fun p => ?_⟩
  have hp : p ∈ ⋃ q ∈ t, O q := by
    rw [ht]
    trivial
  simp only [mem_iUnion] at hp
  obtain ⟨q, hqt, hp1, hp2⟩ := hp
  refine ⟨Φ q, hp1, hΦ q, fun b hb => hball q ?_⟩
  have h1 := dist_triangle b (Φ q p) (Φ q q)
  have h2 := hrle q hqt
  rw [mem_ball] at hb ⊢
  have h3 : dist (Φ q p) (Φ q q) < ρ q / 2 := hp2
  linarith

end SphereGeometry

end Riemannian
