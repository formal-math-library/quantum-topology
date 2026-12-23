/-
Local isometric immersions of metrics of curvature one into the unit sphere.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.Frame

/-!
# Metrics of curvature one are locally those of the unit sphere

Let `g` be a metric in coordinates with `R(u, v) w = g(v, w) u - g(u, w) v`.  On `E × ℝ`, the
tangent space with one normal direction added, the form `frameForm g` is then a flat connection
form and keeps `frameMetric g`.  A parallel frame gives the immersion into the unit sphere as the
image of the normal direction.  Two immersions differ by an orthogonal map, as their frames solve
the same linear equation.

## Main results

* `Riemannian.exists_isUnitImmersionOn`: existence of isometric immersions into the unit sphere.
* `Riemannian.IsUnitImmersionOn.exists_linearIsometryEquiv`: their rigidity.
-/

open Set Metric
open scoped ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open ContinuousLinearMap (fst snd)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {F G : E → W}

/-- The connection form on `E × ℝ`: the vector `(v, s)` moved along `u` changes by
`(Γ(u, v) + s u, -g(u, v))`. -/
def frameForm (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] (E × ℝ) →L[ℝ] E × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ((christoffelCLM g y u).comp (fst ℝ E ℝ) +
        (snd ℝ E ℝ).smulRight u).prod (-(g y u).comp (fst ℝ E ℝ))
      map_add' := fun a b => by
        refine ContinuousLinearMap.ext fun p => ?_
        refine Prod.ext ?_ ?_
        · simp [smul_add, -christoffelCLM_apply]
          abel
        · simp
          abel
      map_smul' := fun t a => by
        refine ContinuousLinearMap.ext fun p => ?_
        refine Prod.ext ?_ ?_
        · simp [smul_smul, mul_comm, -christoffelCLM_apply]
        · simp }

/-- The value of the connection form. -/
theorem frameForm_apply (y u : E) (p : E × ℝ) :
    frameForm g y u p = (christoffelCLM g y u p.1 + p.2 • u, -g y u p.1) :=
  rfl

/-- The metric on `E × ℝ`: `g` on `E` and the product on `ℝ`, orthogonal to each other. -/
def frameMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  (g y).bilinearComp (fst ℝ E ℝ) (fst ℝ E ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ E ℝ) (snd ℝ E ℝ)

omit [FiniteDimensional ℝ E] in
/-- The value of the metric on `E × ℝ`. -/
theorem frameMetric_apply (y : E) (p q : E × ℝ) :
    frameMetric g y p q = g y p.1 q.1 + p.2 * q.2 :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The metric on `E × ℝ` is positive definite where `g` is. -/
theorem frameMetric_pos (h : IsMetricOn g U) {y : E} (hy : y ∈ U) {p : E × ℝ} (hp : p ≠ 0) :
    0 < frameMetric g y p p := by
  rw [frameMetric_apply]
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    simpa [h1] using mul_self_pos.2 h2
  · nlinarith [h.pos y hy p.1 h1, mul_self_nonneg p.2]

/-- The connection form is smooth. -/
theorem contDiffOn_frameForm (h : IsMetricOn g U) : ContDiffOn ℝ ∞ (frameForm g) U := by
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun p => ?_
  simp only [frameForm_apply]
  exact (((h.contDiffOn_christoffelCLM.clm_apply contDiffOn_const).clm_apply
    contDiffOn_const).add contDiffOn_const).prodMk
      ((h.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const).neg

/-- The derivative of the connection form. -/
theorem fderiv_frameForm_apply (h : IsMetricOn g U) {y : E} (hy : y ∈ U) (u v : E) (p : E × ℝ) :
    fderiv ℝ (frameForm g) y u v p =
      (fderiv ℝ (christoffelCLM g) y u v p.1, -fderiv ℝ g y u v p.1) := by
  have hω : HasFDerivAt (frameForm g) (fderiv ℝ (frameForm g) y) y :=
    (((contDiffOn_frameForm h).contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 := (hω.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const p y)
  have hΓ := (((h.differentiableAt_christoffelCLM hy).hasFDerivAt.clm_apply
    (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const p.1 y)).add_const (p.2 • v)
  have hg := ((((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const p.1 y)).neg
  have := congrArg (fun L : E →L[ℝ] E × ℝ => L u) (h1.unique (hΓ.prodMk hg))
  simpa [-christoffelCLM_apply] using this

/-- For a metric of curvature one the connection form is flat. -/
theorem frameForm_flat (h : IsMetricOn g U)
    (hR : ∀ y ∈ U, ∀ u v w, curvature g y u v w = g y v w • u - g y u w • v) {y : E} (hy : y ∈ U)
    (u v : E) :
    fderiv ℝ (frameForm g) y u v - fderiv ℝ (frameForm g) y v u +
      (frameForm g y u * frameForm g y v - frameForm g y v * frameForm g y u) = 0 := by
  refine ContinuousLinearMap.ext fun p => ?_
  have hΓs : ∀ a b, christoffelCLM g y a b = christoffelCLM g y b a := fun a b => by
    simpa using christoffel_comm h.symm y a b
  have hc : ∀ w a b, fderiv ℝ g y w a b =
      g y (christoffelCLM g y w a) b + g y a (christoffelCLM g y w b) := fun w a b => by
    simpa using fderiv_eq_christoffel h.symm (h.isInvertible hy) w a b
  have hcurv := hR y hy u v p.1
  rw [h.curvature_eq hy] at hcurv
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, zero_apply,
    fderiv_frameForm_apply h hy, frameForm_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_zero, map_add, map_smul]
    rw [hΓs v u]
    linear_combination (norm := module) hcurv
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_zero, map_add, map_smul, smul_eq_mul, hc]
    rw [hΓs v u, h.symm y v u, h.symm y (christoffelCLM g y u v) p.1]
    ring

/-- `F` maps `U` isometrically into the unit sphere: it is smooth with values of norm one and
pulls the inner product back to `g`. -/
def IsUnitImmersionOn (g : E → E →L[ℝ] E →L[ℝ] ℝ) (F : E → W) (U : Set E) : Prop :=
  ContDiffOn ℝ ∞ F U ∧ ∀ y ∈ U, ‖F y‖ = 1 ∧ ∀ u v, ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫ = g y u v

/-- The frame of a map `F` at `y`: `(v, s) ↦ dF v + s F`. -/
def immersionFrame (F : E → W) (y : E) : (E × ℝ) →L[ℝ] W :=
  (fderiv ℝ F y).comp (fst ℝ E ℝ) + (snd ℝ E ℝ).smulRight (F y)

omit [FiniteDimensional ℝ E] in
/-- The value of the frame of a map. -/
theorem immersionFrame_apply (y : E) (p : E × ℝ) :
    immersionFrame F y p = fderiv ℝ F y p.1 + p.2 • F y :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Where the image lies in the unit sphere, it is orthogonal to the derivative. -/
theorem IsUnitImmersionOn.inner_fderiv (hF : IsUnitImmersionOn g F U) (hU : IsOpen U) {y : E}
    (hy : y ∈ U) (u : E) : ⟪fderiv ℝ F y u, F y⟫ = 0 := by
  have hd := ((hF.1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun z => ⟪F z, F z⟫) (0 : E →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [real_inner_self_eq_norm_sq, (hF.2 z hz).1, one_pow]
  have := congrArg (fun L : E →L[ℝ] ℝ => L u) ((hd.inner ℝ hd).unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at this
  linarith [real_inner_comm (F y) (fderiv ℝ F y u)]

omit [FiniteDimensional ℝ E] in
/-- The frame of an immersion carries the metric on `E × ℝ` to the inner product. -/
theorem IsUnitImmersionOn.inner_immersionFrame (hF : IsUnitImmersionOn g F U) (hU : IsOpen U)
    {y : E} (hy : y ∈ U) (p q : E × ℝ) :
    ⟪immersionFrame F y p, immersionFrame F y q⟫ = frameMetric g y p q := by
  simp only [immersionFrame_apply, frameMetric_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, (hF.2 y hy).2, hF.inner_fderiv hU hy,
    real_inner_comm (fderiv ℝ F y _) (F y), real_inner_self_eq_norm_sq, (hF.2 y hy).1]
  ring

/-- The frame of an immersion at a point is bijective when the target has one dimension more. -/
theorem IsUnitImmersionOn.bijective_immersionFrame [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1) (h : IsMetricOn g U)
    (hF : IsUnitImmersionOn g F U) {y : E} (hy : y ∈ U) :
    Function.Bijective (immersionFrame F y) := by
  have hinj : Function.Injective (immersionFrame F y : E × ℝ →ₗ[ℝ] W) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    by_contra h0
    have := frameMetric_pos h hy h0
    rw [← hF.inner_immersionFrame h.isOpen hy] at this
    rw [ContinuousLinearMap.coe_coe] at hp
    rw [hp, inner_zero_left] at this
    exact lt_irrefl _ this
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, Module.finrank_self, hdim])).1 hinj⟩

/-- The frame of an immersion solves the linear equation of the connection form. -/
theorem IsUnitImmersionOn.hasFDerivAt_immersionFrame [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1) (h : IsMetricOn g U)
    (hF : IsUnitImmersionOn g F U) {y : E} (hy : y ∈ U) :
    HasFDerivAt (immersionFrame F)
      ((ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) W (immersionFrame F y)).comp (frameForm g y))
      y := by
  have hFy := hF.1.contDiffAt (h.isOpen.mem_nhds hy)
  have hd := (hFy.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y :=
    ((hFy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  set S := fderiv ℝ (fderiv ℝ F) y with hS
  have hsym : ∀ u v, S u v = S v u :=
    fun u v => ((hFy.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
      (by simp)).eq u v
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hg' : ∀ w a b, fderiv ℝ g y w a b =
      ⟪fderiv ℝ F y a, S w b⟫ + ⟪S w a, fderiv ℝ F y b⟫ := fun w a b => by
    have e1 := (h2.clm_apply (hasFDerivAt_const a y)).inner ℝ
      (h2.clm_apply (hasFDerivAt_const b y))
    have e2 := ((hgd.clm_apply (hasFDerivAt_const a y)).clm_apply
      (hasFDerivAt_const b y)).congr_of_eventuallyEq
        (f₁ := fun z => ⟪fderiv ℝ F z a, fderiv ℝ F z b⟫)
        (Filter.eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => (hF.2 z hz).2 a b)
    simpa using congrArg (fun L : E →L[ℝ] ℝ => L w) (e2.unique e1)
  have hF0 : ∀ w a, ⟪S w a, F y⟫ + ⟪fderiv ℝ F y a, fderiv ℝ F y w⟫ = 0 := fun w a => by
    have e1 := (h2.clm_apply (hasFDerivAt_const a y)).inner ℝ hd
    have e2 : HasFDerivAt (fun z => ⟪fderiv ℝ F z a, F z⟫) (0 : E →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz =>
          hF.inner_fderiv h.isOpen hz a)
    have := congrArg (fun L : E →L[ℝ] ℝ => L w) (e1.unique e2)
    simp at this
    linarith
  have hhess : ∀ u v, S u v = fderiv ℝ F y (christoffelCLM g y u v) - g y u v • F y := by
    intro u v
    refine ext_inner_right ℝ fun x => ?_
    obtain ⟨p, rfl⟩ := (hF.bijective_immersionFrame hdim h hy).2 x
    have hFF : ⟪F y, F y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, (hF.2 y hy).1, one_pow]
    have hK : ⟪S u v, fderiv ℝ F y p.1⟫ = g y (christoffelCLM g y u v) p.1 := by
      rw [christoffelCLM_apply, christoffel, (h.isInvertible hy).self_apply_inverse,
        christoffelLower_eq, hg', hg', hg', hsym v u, hsym p.1 u, hsym p.1 v]
      linarith [real_inner_comm (S u v) (fderiv ℝ F y p.1),
        real_inner_comm (S u p.1) (fderiv ℝ F y v), real_inner_comm (S v p.1) (fderiv ℝ F y u)]
    simp only [immersionFrame_apply, inner_add_right, real_inner_smul_right, inner_sub_left,
      real_inner_smul_left, (hF.2 y hy).2, hF.inner_fderiv h.isOpen hy, hK, hFF,
      real_inner_comm (fderiv ℝ F y p.1) (F y)]
    have := hF0 u v
    rw [(hF.2 y hy).2, h.symm y v u] at this
    have h3 : ⟪S u v, F y⟫ = -g y u v := by linarith
    rw [h3]
    ring
  have e : HasFDerivAt (immersionFrame F) _ y :=
    (h2.clm_comp (hasFDerivAt_const (fst ℝ E ℝ) y)).add
      (((ContinuousLinearMap.smulRightL ℝ (E × ℝ) W (snd ℝ E ℝ)).hasFDerivAt).comp y hd)
  refine e.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun p => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    frameForm_apply, immersionFrame_apply, map_add, map_smul, ContinuousLinearMap.comp_zero,
    zero_add, hhess, neg_smul]
  abel

/-- **Existence.** A metric of curvature one admits, on a ball about each point, an isometric
immersion into the unit sphere of a Euclidean space of one dimension more. -/
theorem exists_isUnitImmersionOn [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1) (h : IsMetricOn g U)
    (hR : ∀ y ∈ U, ∀ u v w, curvature g y u v w = g y v w • u - g y u w • v) {c : E} (hc : c ∈ U) :
    ∃ r > 0, ball c r ⊆ U ∧ ∃ F : E → W, IsUnitImmersionOn g F (ball c r) := by
  obtain ⟨R, hR0, hRU⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  have hr : R / 2 < R := by linarith
  obtain ⟨A, hA, hAc, hAd⟩ := FlatPrimitive.exists_primitive (a := frameForm g) hr
    ((contDiffOn_frameForm h).mono hRU) fun x hx u v => frameForm_flat h hR (hRU hx) u v
  refine ⟨R / 2, by linarith, (ball_subset_ball hr.le).trans hRU, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_inner_eq (P := E × ℝ) (W := W)
    (by rw [Module.finrank_prod, Module.finrank_self, hdim]) (frameMetric g c)
    (fun p q => by rw [frameMetric_apply, frameMetric_apply, h.symm c p.1, mul_comm])
    (fun p hp => frameMetric_pos h hc hp)
  set T : E → (E × ℝ) →L[ℝ] W := fun y => (Φ : (E × ℝ) →L[ℝ] W).comp (A y) with hT
  have hTd : ∀ y ∈ ball c (R / 2), ∀ p,
      HasFDerivAt (fun z => T z p) ((T y).comp ((frameForm g y).flip p)) y := by
    intro y hy p
    have := (Φ : (E × ℝ) →L[ℝ] W).hasFDerivAt.comp y
      ((hAd y hy).clm_apply (hasFDerivAt_const p y))
    refine HasFDerivAt.congr_fderiv this ?_
    ext u
    simp [hT, ContinuousLinearMap.mul_def]
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (R / 2)).exists_bound_of_continuousOn
    ((contDiffOn_frameForm h).continuousOn.mono ((closedBall_subset_ball hr).trans hRU))
  let IP : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  set D : E → (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
    fun y => frameMetric g y - IP.bilinearComp (T y) (T y) with hD
  have hDval : ∀ z p q, D z p q = g z p.1 q.1 + p.2 * q.2 - ⟪T z p, T z q⟫ := fun _ _ _ => rfl
  have hDd : ∀ y ∈ ball c (R / 2), ∀ p q, HasFDerivAt (fun z => D z p q)
      ((D y).flip q ∘L (frameForm g y).flip p + D y p ∘L (frameForm g y).flip q) y := by
    intro y hy p q
    have hyU : y ∈ U := hRU (ball_subset_ball hr.le hy)
    have e1 := (((h.contDiffAt hyU).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const p.1 y)).clm_apply (hasFDerivAt_const q.1 y)
    have e := (e1.add_const (p.2 * q.2)).sub ((hTd y hy p).inner ℝ (hTd y hy q))
    refine HasFDerivAt.congr_fderiv
      (e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => hDval z p q)) ?_
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.comp_zero, zero_add, hDval,
      frameForm_apply, map_add, map_smul, smul_apply, smul_eq_mul, christoffelCLM_apply]
    rw [fderiv_eq_christoffel h.symm (h.isInvertible hyU), h.symm y p.1 u]
    ring
  have hDdiff : ∀ y ∈ ball c (R / 2), DifferentiableAt ℝ D y := fun y hy => by
    have hs : ContDiffOn ℝ ∞ D (ball c (R / 2)) :=
      contDiffOn_clm_apply.2 fun p => contDiffOn_clm_apply.2 fun q => by
        simp only [hDval]
        have hA' : ∀ p, ContDiff ℝ ∞ fun z => T z p := fun p =>
          (Φ : (E × ℝ) →L[ℝ] W).contDiff.comp (hA.clm_apply contDiff_const)
        exact ((((h.contDiffOn.mono ((ball_subset_ball hr.le).trans hRU)).clm_apply
          contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const).sub
            ((hA' p).inner ℝ (hA' q)).contDiffOn
    exact (hs.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hDz : ∀ y ∈ ball c (R / 2), D y = 0 := by
    refine eqOn_zero_of_norm_fderiv_le (convex_ball c _) (mem_ball_self (by linarith))
      (C := C + C) (f' := fun y => fderiv ℝ D y) (fun y hy => (hDdiff y hy).hasFDerivAt)
      (fun y hy u => ?_) ?_
    · have hval : ∀ p q, fderiv ℝ D y u p q =
          D y (frameForm g y u p) q + D y p (frameForm g y u q) := fun p q => by
        have hdiff : DifferentiableAt ℝ D y := hDdiff y hy
        have := congrArg (fun L : E →L[ℝ] ℝ => L u) (((hdiff.hasFDerivAt.clm_apply
          (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)).unique (hDd y hy p q))
        simpa using this
      have hω : ‖frameForm g y u‖ ≤ C * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC y (ball_subset_closedBall hy)) (norm_nonneg u))
      have h0 : 0 ≤ C * ‖u‖ := (norm_nonneg _).trans hω
      refine ContinuousLinearMap.opNorm_le_bound₂ _
        (mul_nonneg (by linarith) (norm_nonneg _)) fun p q => ?_
      rw [hval]
      refine (norm_add_le _ _).trans ?_
      have b1 : ‖D y (frameForm g y u p) q‖ ≤ C * ‖u‖ * ‖D y‖ * ‖p‖ * ‖q‖ :=
        calc ‖D y (frameForm g y u p) q‖ ≤ ‖D y‖ * ‖frameForm g y u p‖ * ‖q‖ :=
              (D y).le_opNorm₂ _ _
          _ ≤ ‖D y‖ * (C * ‖u‖ * ‖p‖) * ‖q‖ := by
              gcongr
              exact ((frameForm g y u).le_opNorm p).trans
                (mul_le_mul_of_nonneg_right hω (norm_nonneg p))
          _ = _ := by ring
      have b2 : ‖D y p (frameForm g y u q)‖ ≤ C * ‖u‖ * ‖D y‖ * ‖p‖ * ‖q‖ :=
        calc ‖D y p (frameForm g y u q)‖ ≤ ‖D y‖ * ‖p‖ * ‖frameForm g y u q‖ :=
              (D y).le_opNorm₂ _ _
          _ ≤ ‖D y‖ * ‖p‖ * (C * ‖u‖ * ‖q‖) := by
              gcongr
              exact ((frameForm g y u).le_opNorm q).trans
                (mul_le_mul_of_nonneg_right hω (norm_nonneg q))
          _ = _ := by ring
      calc _ ≤ C * ‖u‖ * ‖D y‖ * ‖p‖ * ‖q‖ + C * ‖u‖ * ‖D y‖ * ‖p‖ * ‖q‖ := add_le_add b1 b2
        _ = _ := by ring
    · refine ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => ?_
      simp [hDval, hT, hAc, hΦ, frameMetric_apply]
  have hTi : ∀ y ∈ ball c (R / 2), ∀ p q, ⟪T y p, T y q⟫ = frameMetric g y p q := by
    intro y hy p q
    have := congrArg (fun L : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ => L p q) (hDz y hy)
    simp [hDval, sub_eq_zero] at this
    exact this.symm
  refine ⟨fun y => T y (0, 1), ?_, fun y hy => ⟨?_, fun u v => ?_⟩⟩
  · exact ((Φ : (E × ℝ) →L[ℝ] W).contDiff.comp (hA.clm_apply contDiff_const)).contDiffOn
  · have := hTi y hy (0, 1) (0, 1)
    rw [frameMetric_apply, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_one_iff.1 (by simpa using this)).resolve_right
      fun h0 => by linarith [norm_nonneg (T y (0, 1))]
  · have hd : ∀ w, fderiv ℝ (fun z => T z (0, 1)) y w = T y (w, 0) := fun w => by
      rw [(hTd y hy (0, 1)).fderiv]
      simp [frameForm_apply, -christoffelCLM_apply]
    rw [hd u, hd v, hTi y hy, frameMetric_apply]
    simp

/-- **Rigidity.** Two isometric immersions of a ball into the unit sphere, in one dimension
more, differ by an orthogonal map. -/
theorem IsUnitImmersionOn.exists_linearIsometryEquiv [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = Module.finrank ℝ E + 1) {c : E} {r : ℝ} (hr : 0 < r)
    (h : IsMetricOn g U) (hsub : closedBall c r ⊆ U) (hF : IsUnitImmersionOn g F (ball c r))
    (hG : IsUnitImmersionOn g G (ball c r)) :
    ∃ O : W ≃ₗᵢ[ℝ] W, ∀ y ∈ ball c r, G y = O (F y) := by
  have hb : IsMetricOn g (ball c r) :=
    ⟨isOpen_ball, h.contDiffOn.mono (ball_subset_closedBall.trans hsub), h.symm,
      fun z hz => h.pos z (hsub (ball_subset_closedBall hz))⟩
  have hc := mem_ball_self (x := c) hr
  let eF := LinearEquiv.ofBijective (immersionFrame F c : E × ℝ →ₗ[ℝ] W)
    (hF.bijective_immersionFrame hdim hb hc)
  let eG := LinearEquiv.ofBijective (immersionFrame G c : E × ℝ →ₗ[ℝ] W)
    (hG.bijective_immersionFrame hdim hb hc)
  let O : W ≃ₗᵢ[ℝ] W := (eF.symm.trans eG).isometryOfInner fun a b => by
    obtain ⟨p, rfl⟩ := eF.surjective a
    obtain ⟨q, rfl⟩ := eF.surjective b
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact (hG.inner_immersionFrame hb.isOpen hc p q).trans
      (hF.inner_immersionFrame hb.isOpen hc p q).symm
  refine ⟨O, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    ((contDiffOn_frameForm h).continuousOn.mono hsub)
  let L : W →L[ℝ] W := O.toContinuousLinearEquiv
  have hz := eqOn_zero_of_norm_fderiv_le (Z := (E × ℝ) →L[ℝ] W) (convex_ball c r) hc (C := C)
    (f := fun y => immersionFrame G y - L.comp (immersionFrame F y))
    (f' := fun y => (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) W
      (immersionFrame G y - L.comp (immersionFrame F y))).comp (frameForm g y))
    (fun y hy => by
      have e := (hG.hasFDerivAt_immersionFrame hdim hb hy).sub
        ((ContinuousLinearMap.compL ℝ (E × ℝ) W W L).hasFDerivAt.comp y
          (hF.hasFDerivAt_immersionFrame hdim hb hy))
      refine HasFDerivAt.congr_fderiv e ?_
      ext u p <;> simp)
    (fun y hy u => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC y (ball_subset_closedBall hy)) (norm_nonneg u)))
    (by
      refine ContinuousLinearMap.ext fun p => ?_
      change eG p - eG (eF.symm (eF p)) = 0
      simp)
  intro y hy
  have := congrArg (fun K : (E × ℝ) →L[ℝ] W => K (0, 1)) (hz y hy)
  simpa [immersionFrame_apply, sub_eq_zero, L] using this

end Riemannian
