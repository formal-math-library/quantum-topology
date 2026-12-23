/-
The Pontryagin forms of a connection and of the changed connection along the collar.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan

/-!
# The Pontryagin forms along the collar

Where the frame is parallel the Pontryagin form vanishes; for the changed connection it is
`-(k² - k) dk ∧ tr (a ∧ a ∧ a) / 4π²`, for the step `k` and `a = g⁻¹ dg`.  Off the collar the two
forms agree.

* `Manifold3.KKT.pontryaginForm_eq_zero_of_parallel`
* `Manifold3.KKT.pontryaginForm_changedConnection_collar`
* `Manifold3.KKT.pontryaginForm_changedConnection_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- A function times a differentiable one-form is differentiable. -/
theorem differentiableWithinAt_smul_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {U : Set E} {z : E} {k : E → ℝ}
    {a : E → E →L[ℝ] R} (hk : DifferentiableWithinAt ℝ k U z)
    (ha : DifferentiableWithinAt ℝ a U z) : DifferentiableWithinAt ℝ (fun y => k y • a y) U z :=
  hk.smul ha

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {g : M → EndThree}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

/-- A function on the bounding manifold which is smooth at a point is smooth in coordinates. -/
theorem contDiffWithinAt_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c q : W.carrier} (hc : q ∈ (extChartAt boundingCorners c).source) {f : W.carrier → F}
    (hf : ContMDiffAt boundingCorners 𝓘(ℝ, F) ∞ f q) :
    ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt boundingCorners c).symm) (range boundingCorners)
      (extChartAt boundingCorners c q) := by
  refine (ContMDiffAt.comp_contMDiffWithinAt (extChartAt boundingCorners c q) ?_
    (contMDiffWithinAt_extChartAt_symm_range c
      ((extChartAt boundingCorners c).map_source hc))).contDiffWithinAt
  rwa [(extChartAt boundingCorners c).left_inv hc]

/-- Near a point of the collar of small coordinate the coordinates stay on such points. -/
theorem eventually_collar_symm {δ : ℝ} {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ) :
    ∀ᶠ y in 𝓝[range boundingCorners] (extChartAt boundingCorners (W.collar p) (W.collar p)),
      ∃ a : EuclideanHalfSpace 1 × M, a.1.1 0 < δ ∧
        W.collar a = (extChartAt boundingCorners (W.collar p)).symm y ∧
        W.collar a ∈ (extChartAt boundingCorners (W.collar p)).source ∧
        extChartAt boundingCorners (W.collar p) (W.collar a) = y := by
  set e := extChartAt boundingCorners (W.collar p)
  have hsrc := mem_extChartAt_source (I := boundingCorners) (W.collar p)
  have ht : Tendsto e.symm (𝓝[range boundingCorners] (e (W.collar p))) (𝓝 (W.collar p)) := by
    have h := continuousAt_extChartAt_symm' (I := boundingCorners) hsrc
    rw [ContinuousAt, e.left_inv hsrc] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (collar_lt_mem_nhds W hp),
    eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin' hsrc)] with y ⟨a, ha, hay⟩ hy
  exact ⟨a, ha, hay, hay ▸ e.map_target hy, by rw [hay, e.right_inv hy]⟩

/-- The Pontryagin density is unchanged by a gauge transformation. -/
theorem pontryaginDensity_gauge {z : BoundingModel} (hz : z ∈ range boundingCorners)
    {S : BoundingModel → BoundingModel →L[ℝ] BoundingModel}
    {A C : BoundingModel → BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel}
    (hS : ContDiffWithinAt ℝ 2 S (range boundingCorners) z) (hSb : Function.Bijective (S z))
    (hA : DifferentiableWithinAt ℝ A (range boundingCorners) z)
    (hC : DifferentiableWithinAt ℝ C (range boundingCorners) z)
    (heq : ∀ᶠ y in 𝓝[range boundingCorners] z, ∀ w,
      fderivWithin ℝ S (range boundingCorners) y w + A y w * S y = S y * C y w)
    (b : Fin 4 → BoundingModel) :
    pontryaginDensity (clmTrace BoundingModel) A (range boundingCorners) b z =
      pontryaginDensity (clmTrace BoundingModel) C (range boundingCorners) b z := by
  refine congrArg altSum (funext fun σ => (clmTrace_of_intertwined
    (LinearEquiv.ofBijective (S z : BoundingModel →ₗ[ℝ] BoundingModel) hSb).toContinuousLinearEquiv
    fun v => ?_).symm)
  have h : ∀ u w x, localCurvature A (range boundingCorners) z u w (S z x) =
      S z (localCurvature C (range boundingCorners) z u w x) := fun u w x =>
    (congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L x) (localCurvature_gauge
      boundingCorners.uniqueDiffOn hz (boundingCorners.range_subset_closure_interior hz) hS hA hC
      heq u w) :)
  simp only [mul_apply_eq_comp]
  show S z (localCurvature C (range boundingCorners) z (b (σ 0)) (b (σ 1))
      (localCurvature C (range boundingCorners) z (b (σ 2)) (b (σ 3)) v)) =
    localCurvature A (range boundingCorners) z (b (σ 0)) (b (σ 1))
      (localCurvature A (range boundingCorners) z (b (σ 2)) (b (σ 3)) (S z v))
  rw [h, h]

variable {W}

/-- Where the frame is parallel the Pontryagin form vanishes. -/
theorem pontryaginForm_eq_zero_of_parallel
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {δ : ℝ} (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ) :
    pontryaginForm cov (W.collar p) = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show pontryaginForm cov (W.collar p) v = (0 : ℝ)
  set e := extChartAt boundingCorners (W.collar p)
  have hq : W.collar p ∈ e.source := mem_extChartAt_source (W.collar p)
  have hzero : ∀ b : Fin 4 → BoundingModel, pontryaginDensity (clmTrace BoundingModel)
      (fun _ => (0 : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel))
      (range boundingCorners) b (e (W.collar p)) = 0 := fun b => by
    simp [pontryaginDensity, localCurvature, altSum, fderivWithin_fun_const]
  refine (pontryaginForm_apply hcov (W.collar p) v).trans ?_
  rw [pontryaginDensity_gauge (extChartAt_target_subset_range _ (e.map_source hq))
    ((contDiffWithinAt_comp_symm W hq (contMDiffAt_frameCoord W hτ hq)).of_le
      (WithTop.coe_le_coe.2 le_top))
    (by
      show Function.Bijective (frameCoord W τ (W.collar p) (e.symm (e (W.collar p))))
      rw [e.left_inv hq]
      exact bijective_frameCoord W τ hq (mem_range_self p))
    (differentiableWithinAt_connectionForm hcov hq) (differentiableWithinAt_const _) ?_ v, hzero v,
    mul_zero]
  · filter_upwards [eventually_collar_symm W hp] with y ⟨a, ha, hay, has, hey⟩ w
    have h := frameCoord_parallel W hτ hpar ha has w
    rw [hey] at h
    rw [Function.comp_apply, ← hay]
    simpa using h

variable [CompactSpace M]

/-- The step read in coordinates. -/
theorem fderivWithin_stepCoord {δ : ℝ} (hδ : 0 < δ) (p : EuclideanHalfSpace 1 × M)
    (u : TangentSpace boundingCorners p) :
    fderivWithin ℝ (fun y => 1 - collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm y))
        (range boundingCorners) (extChartAt boundingCorners (W.collar p) (W.collar p))
        (mfderiv boundingCorners boundingCorners W.collar p u) =
      deriv (collarStep δ) (p.1.1 0) * (show BoundingModel from u).1 0 := by
  set q := W.collar p
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ) (fun y => 1 - collarCut W δ y) q :=
    ((contMDiffAt_const.sub ((contMDiff_collarCut hδ) q))).mdifferentiableAt (by simp)
  refine ((mvfderiv_tangentCoordChange (mem_extChartAt_source q) hf _).symm.trans ?_)
  erw [tangentCoordChange_self (mem_extChartAt_source q)]
  have hT : HasMFDerivAt boundingCorners 𝓘(ℝ) (fun a : EuclideanHalfSpace 1 × M => a.1.1 0) p
      ((EuclideanSpace.proj (0 : Fin 1)).comp ((ContinuousLinearMap.id ℝ _).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))))) :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt).comp p
      (((𝓡∂ 1).hasMFDerivAt).comp p (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 3) p))
  have hk := (((contDiff_collarStep δ).differentiable (by simp)) (p.1.1 0)).hasFDerivAt.hasMFDerivAt
  have hkT := hk.comp p hT
  have hfun : (fun y => 1 - collarCut W δ y) ∘ W.collar =
      collarStep δ ∘ fun a : EuclideanHalfSpace 1 × M => a.1.1 0 := by
    funext a
    simp [collarCut]
  have hc := mfderiv_comp p hf (W.isLocalDiffeomorph_collar.mdifferentiable (by simp) p)
  rw [hfun, hkT.mfderiv] at hc
  refine (DFunLike.congr_fun hc u).symm.trans ?_
  show fderiv ℝ (collarStep δ) (p.1.1 0) ((show BoundingModel from u).1 0) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The step is differentiable in coordinates. -/
theorem differentiableWithinAt_stepCoord {δ : ℝ} (hδ : 0 < δ) (q : W.carrier) :
    DifferentiableWithinAt ℝ
      (fun y => 1 - collarCut W δ ((extChartAt boundingCorners q).symm y))
      (range boundingCorners) (extChartAt boundingCorners q q) :=
  (contDiffWithinAt_comp_symm W (mem_extChartAt_source q)
    ((contMDiffAt_const (c := (1 : ℝ))).sub ((contMDiff_collarCut hδ) q))).differentiableWithinAt
    (by simp)

variable (W) in
omit [CompactSpace M] in
/-- The Maurer–Cartan form in coordinates is differentiable. -/
theorem differentiableWithinAt_chartMaurerCartan (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hgb : ∀ x, Function.Bijective (g x)) (p : EuclideanHalfSpace 1 × M) :
    DifferentiableWithinAt ℝ (chartMaurerCartan W g (W.collar p)) (range boundingCorners)
      (extChartAt boundingCorners (W.collar p) (W.collar p)) := by
  set q := W.collar p
  have hq : q ∈ (extChartAt boundingCorners q).source := mem_extChartAt_source q
  have hG := contDiffWithinAt_comp_symm W hq (contMDiffAt_collarChange W hg p)
  have hGu : IsUnit ((collarChange W g ∘ (extChartAt boundingCorners q).symm)
      (extChartAt boundingCorners q q)) := by
    rw [Function.comp_apply, (extChartAt boundingCorners q).left_inv hq, collarChange,
      collarLift_collar]
    exact isUnit_of_bijective (bijective_blockExtend (hgb p.2))
  obtain ⟨w, hw⟩ := hGu
  have h1 : DifferentiableWithinAt ℝ
      (fun y => Ring.inverse ((collarChange W g ∘ (extChartAt boundingCorners q).symm) y))
      (range boundingCorners) (extChartAt boundingCorners q q) :=
    (hw ▸ differentiableAt_inverse w.isUnit :
      DifferentiableAt ℝ Ring.inverse ((collarChange W g ∘ (extChartAt boundingCorners q).symm)
        (extChartAt boundingCorners q q))).comp_differentiableWithinAt
      _ (hG.differentiableWithinAt (by simp))
  exact ((ContinuousLinearMap.compL ℝ BoundingModel BoundingModel
    BoundingModel).differentiableAt.comp_differentiableWithinAt _ h1).clm_comp
    ((hG.fderivWithin_right boundingCorners.uniqueDiffOn (m := 1) (WithTop.coe_le_coe.2 le_top)
      (extChartAt_target_subset_range q ((extChartAt boundingCorners q).map_source
        hq))).differentiableWithinAt one_ne_zero)

variable (W) in
omit [CompactSpace M] in
/-- The Maurer–Cartan form in coordinates is flat. -/
theorem localCurvature_chartMaurerCartan (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hgb : ∀ x, Function.Bijective (g x)) {δ : ℝ} {p : EuclideanHalfSpace 1 × M}
    (hp : p.1.1 0 < δ) (x y : BoundingModel) :
    localCurvature (chartMaurerCartan W g (W.collar p)) (range boundingCorners)
      (extChartAt boundingCorners (W.collar p) (W.collar p)) x y = 0 := by
  have hq : W.collar p ∈ (extChartAt boundingCorners (W.collar p)).source :=
    mem_extChartAt_source (W.collar p)
  have hz := extChartAt_target_subset_range (W.collar p)
    ((extChartAt boundingCorners (W.collar p)).map_source hq)
  refine localCurvature_maurerCartan boundingCorners.uniqueDiffOn hz
    (boundingCorners.range_subset_closure_interior hz)
    ((contDiffWithinAt_comp_symm W hq (contMDiffAt_collarChange W hg p)).of_le
      (WithTop.coe_le_coe.2 le_top)) ?_ (differentiableWithinAt_chartMaurerCartan W hg hgb p) ?_ x y
  · rw [Function.comp_apply, (extChartAt boundingCorners (W.collar p)).left_inv hq, collarChange,
      collarLift_collar]
    exact isUnit_of_bijective (bijective_blockExtend (hgb p.2))
  filter_upwards [eventually_collar_symm W hp] with z ⟨b, _, hbz, _, _⟩ w
  have hu : IsUnit (collarChange W g ((extChartAt boundingCorners (W.collar p)).symm z)) := by
    rw [← hbz, collarChange, collarLift_collar]
    exact isUnit_of_bijective (bijective_blockExtend (hgb b.2))
  exact Ring.mul_inverse_cancel_left _ _ hu

/-- In the frame `τ g` the Pontryagin integrand is that of the step times the flat form. -/
theorem pontryaginDensity_changedConnection
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (hgb : ∀ x, Function.Bijective (g x))
    {δ : ℝ} (hδ : 0 < δ)
    (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ) (v : Fin 4 → BoundingModel) :
    pontryaginDensity (clmTrace BoundingModel)
        (connectionForm (changedConnection W (frameMul τ g) cov δ) (W.collar p))
        (range boundingCorners) v (extChartAt boundingCorners (W.collar p) (W.collar p)) =
      pontryaginDensity (clmTrace BoundingModel)
        (fun y => (1 - collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm y)) •
          chartMaurerCartan W g (W.collar p) y)
        (range boundingCorners) v (extChartAt boundingCorners (W.collar p) (W.collar p)) := by
  have hτ' := isLocalFrameOn_frameMul τ hτ hg hgb
  have hq : W.collar p ∈ (extChartAt boundingCorners (W.collar p)).source :=
    mem_extChartAt_source (W.collar p)
  have hprod : DifferentiableWithinAt ℝ
      (fun y => (1 - collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm y)) •
        chartMaurerCartan W g (W.collar p) y)
      (range boundingCorners) (extChartAt boundingCorners (W.collar p) (W.collar p)) :=
    differentiableWithinAt_smul_form (differentiableWithinAt_stepCoord (W := W) hδ (W.collar p))
      (differentiableWithinAt_chartMaurerCartan W hg hgb p)
  refine pontryaginDensity_gauge (extChartAt_target_subset_range (W.collar p)
      ((extChartAt boundingCorners (W.collar p)).map_source hq))
    ((contDiffWithinAt_comp_symm W hq (contMDiffAt_frameCoord W hτ' hq)).of_le
      (WithTop.coe_le_coe.2 le_top)) ?_
    (differentiableWithinAt_connectionForm (contMDiff_changedConnection W hτ' hδ hcov) hq)
    hprod ?_ v
  · rw [Function.comp_apply, (extChartAt boundingCorners (W.collar p)).left_inv hq]
    exact bijective_frameCoord W (frameMul τ g) hq (mem_range_self p)
  filter_upwards [eventually_collar_symm W hp] with y ⟨b, hb, hby, hbs, hey⟩ w
  have h := changedConnection_gauge W hτ hg hgb hδ hpar hb hbs w
  rw [hey, hby] at h
  exact h

/-- **The Pontryagin form of the changed connection along the collar.** -/
theorem pontryaginForm_changedConnection_collar
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (hgb : ∀ x, Function.Bijective (g x))
    {δ : ℝ} (hδ : 0 < δ)
    (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ) (u : Fin 4 → BoundingModel) :
    pontryaginForm (changedConnection W (frameMul τ g) cov δ) (W.collar p)
        (fun i => mfderiv boundingCorners boundingCorners W.collar p (u i)) =
      -(1 / (4 * Real.pi ^ 2)) * (collarStep δ (p.1.1 0) ^ 2 - collarStep δ (p.1.1 0)) *
        altSum fun σ => deriv (collarStep δ) (p.1.1 0) * (u (σ 0)).1 0 *
          traceThree (maurerCartan g p.2 (u (σ 1)).2 * maurerCartan g p.2 (u (σ 2)).2 *
            maurerCartan g p.2 (u (σ 3)).2) := by
  have hq : W.collar p ∈ (extChartAt boundingCorners (W.collar p)).source :=
    mem_extChartAt_source (W.collar p)
  refine (pontryaginForm_apply (contMDiff_changedConnection W
    (isLocalFrameOn_frameMul τ hτ hg hgb) hδ hcov) (W.collar p) _).trans ?_
  refine (congrArg _ ((pontryaginDensity_changedConnection hcov hτ hg hgb hδ hpar hp _).trans
    (pontryaginDensity_smul_flat (boundingCorners.uniqueDiffOn _
      (extChartAt_target_subset_range (W.collar p)
        ((extChartAt boundingCorners (W.collar p)).map_source hq)))
      (differentiableWithinAt_stepCoord hδ (W.collar p))
      (differentiableWithinAt_chartMaurerCartan W hg hgb p)
      (localCurvature_chartMaurerCartan W hg hgb hp) (clmTrace BoundingModel) clmTrace_mul_comm
      _))).trans ?_
  have hstep : 1 - collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm
      (extChartAt boundingCorners (W.collar p) (W.collar p))) = collarStep δ (p.1.1 0) := by
    rw [(extChartAt boundingCorners (W.collar p)).left_inv hq, collarCut, collarLift_collar,
      sub_sub_cancel]
  have hterm := fun i => fderivWithin_stepCoord (W := W) hδ p (u i)
  have hai := fun i => chartMaurerCartan_collar W hg hgb p (u i)
  simp only [hstep, hterm, hai, blockMap_mul, clmTrace_blockMap]
  ring

/-- Off the part of the collar below the width the two Pontryagin forms agree. -/
theorem pontryaginForm_changedConnection_eq
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    {δ : ℝ} (hδ : 0 < δ) {q : W.carrier}
    (hq : ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → W.collar p ≠ q) :
    pontryaginForm (changedConnection W τ cov δ) q = pontryaginForm cov q := by
  have hcut : ∀ᶠ y in 𝓝 q, collarCut W δ y = 0 := by
    filter_upwards [(isCompact_collar_le W (2 * δ / 3)).isClosed.isOpen_compl.mem_nhds
      (fun ⟨p, hp, he⟩ => hq p (by
        have : p.1.1 0 ≤ 2 * δ / 3 := hp
        linarith) he)] with y hy
    by_cases hy' : y ∈ range W.collar
    · obtain ⟨p, rfl⟩ := hy'
      rw [collarCut, collarLift_collar, collarStep_eq_one hδ, sub_self]
      exact le_of_not_ge fun h => hy ⟨p, h, rfl⟩
    · exact collarLift_of_notMem W _ hy'
  set e := extChartAt boundingCorners q
  have hqs : q ∈ e.source := mem_extChartAt_source q
  have hev : ∀ᶠ y in 𝓝[range boundingCorners] (e q),
      connectionForm (changedConnection W τ cov δ) q y = connectionForm cov q y := by
    have ht : Tendsto e.symm (𝓝[range boundingCorners] (e q)) (𝓝 q) := by
      have h := continuousAt_extChartAt_symm' (I := boundingCorners) hqs
      rw [ContinuousAt, e.left_inv hqs] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hcut,
      eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin' hqs)]
      with y hy hyt
    refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun x => ?_
    rw [← e.right_inv hyt, connectionForm_eq _ (e.map_target hyt),
      connectionForm_eq _ (e.map_target hyt), changedConnection_eq_of_cut W hy]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pontryaginForm_apply (contMDiff_changedConnection W hτ hδ hcov) q v,
    pontryaginForm_apply hcov q v]
  refine congrArg _ (congrArg altSum (funext fun σ => ?_))
  exact congrArg (clmTrace BoundingModel) (congrArg₂ (· * ·)
    (localCurvature_congr hev (extChartAt_target_subset_range q (e.map_source hqs)) _ _)
    (localCurvature_congr hev (extChartAt_target_subset_range q (e.map_source hqs)) _ _))

end Manifold3.KKT

end
