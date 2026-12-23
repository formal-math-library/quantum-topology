/-
Metrics that are limits of rescaled metrics, and metrics with the curvature tensor of constant
curvature.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Riemannian.ConstantCurvature

/-!
# The limit of rescaled metrics

* `Riemannian.exists_metric_of_chartMetric`: positive definite forms on the tangent spaces that
  are smooth in the charts are the inner products of a metric.
* `Riemannian.hasConstantCurvature_of_curvature_eq`: a metric whose curvature tensor in every
  chart is `κ (g(v, w) u - g(u, w) v)` has constant sectional curvature `κ`.
* `Riemannian.pos_of_tendsto_chartMetric`: a limit of rescaled metrics that stay above a multiple
  of a fixed one is positive definite.
* `Riemannian.exists_metric_of_tendsto`: rescaled metrics whose chart expressions converge to
  smooth positive definite limits converge to a metric.
* `Riemannian.exists_hasConstantCurvature_of_tendsto`: it has constant curvature `κ` if the
  limits in the charts have the curvature tensor of curvature `κ`.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The coordinate expressions of one field of forms in two charts of the atlas correspond under
the derivative of the transition map. -/
theorem chartMetric_transition
    (B : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
    {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u v : EuclideanSpace ℝ (Fin n)) :
    chartMetric B e (e x) u v = chartMetric B e' (e' x) (fderiv ℝ (e' ∘ e.symm) (e x) u)
      (fderiv ℝ (e' ∘ e.symm) (e x) v) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x :=
    ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [e.right_inv hy, fderiv_transition he he' hy hx', fderiv_transition he he' hy hx']
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e'.symm (e' (e.symm y))
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e' (e.symm y)
  have hAD : ∀ a, A (D a) = a := fun a =>
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a)
      ((mdifferentiable_of_mem_atlas (I := 𝓡 n) he').symm_comp_deriv hx')
  have hB : ∀ x' : M, x' = e.symm y → ∀ a b : EuclideanSpace ℝ (Fin n),
      B x' a b = B (e.symm y) a b := by
    rintro _ rfl a b
    rfl
  let a : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) e.symm y u
  let b : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) e.symm y v
  show B (e.symm y) a b = B (e'.symm (e' (e.symm y))) (A (D a)) (A (D b))
  rw [hAD, hAD]
  exact (hB _ (e'.left_inv hx') _ _).symm

/-- **Forms that are smooth in the charts make a metric.** A field of symmetric positive definite
forms on the tangent spaces whose expression in every chart of the atlas is smooth is the inner
product of a Riemannian metric. -/
theorem exists_metric_of_chartMetric
    (B : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
    (hsymm : ∀ x u v, B x u v = B x v u) (hpos : ∀ x v, v ≠ 0 → 0 < B x v v)
    (hB : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞ (chartMetric B e) e.target) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x), g.inner = B := by
  have hg : LocalModels.IsLocalMetric (X := M) (fun e => chartMetric B e) :=
    { contDiffOn := hB
      symm := fun e _ y _ u v => hsymm _ _ _
      pos := fun e he y hy u hu => by
        let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          mfderiv (𝓡 n) (𝓡 n) e.symm y
        let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          mfderiv (𝓡 n) (𝓡 n) e (e.symm y)
        have h1 : D (A u) = u :=
          congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
            ((mdifferentiable_of_mem_atlas (I := 𝓡 n) he).comp_symm_deriv hy)
        exact hpos (e.symm y) (A u) fun h0 => hu (h1.symm.trans ((congrArg D h0).trans (map_zero D)))
      compat := fun e he e' he' x hx hx' u v => chartMetric_transition B he he' hx hx' u v }
  exact ⟨LocalModels.metric hg, funext fun x => LocalModels.chartMetric_chartAt B x⟩

/-- A metric whose curvature tensor in every chart of the atlas is that of constant curvature `κ`
has constant sectional curvature `κ`. -/
theorem hasConstantCurvature_of_curvature_eq
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {κ : ℝ}
    (h : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      ∀ u v w : EuclideanSpace ℝ (Fin n), curvature (chartMetric g.inner e) y u v w =
        κ • (chartMetric g.inner e y v w • u - chartMetric g.inner e y u w • v)) :
    HasConstantCurvature g κ := by
  intro e he y hy u v huv
  have hm := isMetricOn_chartMetric g he
  have hgram := gram_pos (chartMetric g.inner e y) (hm.symm y) (hm.pos y hy) huv
  rw [sectionalCurvature, div_eq_iff hgram.ne', h e he y hy u v u, map_smul, map_sub, map_smul,
    map_smul]
  simp only [smul_apply, sub_apply, smul_eq_mul]
  rw [hm.symm y v u]
  ring

variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- A limit of rescaled metrics which stay above a positive multiple of a fixed metric is
positive definite. -/
theorem pos_of_tendsto_chartMetric
    {g : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {r : ι → M → ℝ}
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ i in l, ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      c * g₀.inner x v v ≤ r i x * (g i).inner x v v)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target)
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hH : Tendsto (fun i => r i (e.symm y) • chartMetric (g i).inner e y) l (𝓝 H))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : 0 < H v v := by
  refine (mul_pos hc ((isMetricOn_chartMetric g₀ he).pos y hy v hv)).trans_le (ge_of_tendsto
    ((((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ _ v).continuous.tendsto H).comp hH))) ?_)
  filter_upwards [hle] with i hi
  exact hi (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v)

/-- **The limit of rescaled metrics is a metric.** If in every chart of the atlas the rescaled
metrics `r i • g i` converge pointwise to a smooth positive definite `H e`, then the `H e` are
the coordinate expressions of one Riemannian metric. -/
theorem exists_metric_of_tendsto
    {g : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {r : ι → M → ℝ}
    {H : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hH : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      Tendsto (fun i => r i (e.symm y) • chartMetric (g i).inner e y) l (𝓝 (H e y)))
    (hsmooth : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞ (H e) e.target)
    (hpos : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target, ∀ v, v ≠ 0 →
      0 < H e y v v) :
    ∃ h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x),
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
        chartMetric h.inner e y = H e y := by
  have hap : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target, ∀ u v,
      Tendsto (fun i => r i (e.symm y) * chartMetric (g i).inner e y u v) l
        (𝓝 (H e y u v)) := fun e he y hy u v =>
    ((((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ _ u).continuous.tendsto (H e y)).comp (hH e he y hy))))
  have hloc : LocalModels.IsLocalMetric (X := M) H :=
    { contDiffOn := hsmooth
      pos := hpos
      symm := fun e he y hy u v => tendsto_nhds_unique (hap e he y hy u v)
        ((hap e he y hy v u).congr fun i => by
          rw [(isMetricOn_chartMetric (g i) he).symm y v u])
      compat := fun e he e' he' x hx hx' u v => by
        have h1 := hap e he _ (e.map_source hx) u v
        have h2 := hap e' he' _ (e'.map_source hx') (fderiv ℝ (e' ∘ e.symm) (e x) u)
          (fderiv ℝ (e' ∘ e.symm) (e x) v)
        rw [e.left_inv hx] at h1
        rw [e'.left_inv hx'] at h2
        exact tendsto_nhds_unique h1 (h2.congr fun i => by
          rw [chartMetric_transition (g i).inner he he' hx hx' u v]) }
  exact ⟨LocalModels.metric hloc, fun e he y hy => hloc.chartMetric_metric he hy⟩

/-- **A limit of rescaled metrics with the curvature tensor of constant curvature.** If the
rescaled metrics converge in every chart to smooth positive definite limits whose curvature
tensors are `κ (g(v, w) u - g(u, w) v)`, then there is a metric of constant curvature `κ`. -/
theorem exists_hasConstantCurvature_of_tendsto
    {g : ι → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {r : ι → M → ℝ} {κ : ℝ}
    (h : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∃ H,
      (∀ y ∈ e.target,
        Tendsto (fun i => r i (e.symm y) • chartMetric (g i).inner e y) l (𝓝 (H y))) ∧
      (∀ y ∈ e.target, ∀ v, v ≠ 0 → 0 < H y v v) ∧ ContDiffOn ℝ ∞ H e.target ∧
      ∀ y ∈ e.target, ∀ u v w, curvature H y u v w = κ • (H y v w • u - H y u w • v)) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x), HasConstantCurvature g' κ := by
  classical
  choose! H hH hpos hsmooth hcurv using h
  obtain ⟨g', hg'⟩ := exists_metric_of_tendsto hH hsmooth hpos
  refine ⟨g', hasConstantCurvature_of_curvature_eq g' fun e he y hy u v w => ?_⟩
  rw [LocalModels.curvature_congr
    (Filter.eventually_of_mem (e.open_target.mem_nhds hy) (hg' e he)), hg' e he y hy]
  exact hcurv e he y hy u v w

end Riemannian
