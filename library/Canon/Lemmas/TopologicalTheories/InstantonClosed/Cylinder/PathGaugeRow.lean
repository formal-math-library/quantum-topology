/-
The gauge fixing row of the linearised operator of a path of frames and gradients, by pure gauge
sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge

/-!
# Pure gauge along solutions of time dependent data

For a smooth path of frames and a path of covariant gradients with a chain rule the trace of the
velocity of the frame in the gauge condition is the logarithmic derivative of the density of the
moving volume.  So along a solution the pure gauge sections `(∂ξ/∂t, d_A ξ)` show that a decaying
section orthogonal to the range has no function part, if the frames are constant at the two ends.
Interpolating data and their contractions are instances.

* `FarTopology.InstantonClosed.Cylinder.HasChainRule`: the chain rule of a path of gradients.
* `FarTopology.InstantonClosed.Cylinder.hasChainRule_of_hasDerivAt`: its criterion.
* `FarTopology.InstantonClosed.Cylinder.pathLinearization_pureGauge`: the image of pure gauge.
* `FarTopology.InstantonClosed.Cylinder.path_fst_eq_zero_of_damped_orthogonal`: no function part
  is orthogonal to the range, also with a damping in the gauge row.
* `FarTopology.InstantonClosed.Cylinder.path_fst_eq_zero_of_orthogonal`: the undamped case.
* `FarTopology.InstantonClosed.Cylinder.path_eq_zero_of_orthogonal`: nothing is orthogonal to the
  range where the 1-form row is onto.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℝ → Form M} {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {α β : Form M}

variable (e) in
/-- The chain rule along smooth paths of connections for the gradient of each time in the moving
frame. -/
def HasChainRule (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) : Prop :=
  ∀ t (B : ℝ → Form M), IsSmoothPath B → (∀ s, IsConnection (B s)) → ∀ s₀ a x,
    HasDerivAt (fun s => pathGradient e F G t (B s) a x)
      (deriv (fun r : ℝ => pathGradient e F G t (B s₀ + r • formVelocity B s₀) a x) 0) s₀

/-- Gradients with a derivative along smooth paths of connections in the first frame have a
chain rule in every moving frame. -/
theorem hasChainRule_of_hasDerivAt (h : ∀ t, ∃ D : Form M → Form M → Form M, ∀ C : ℝ → Form M,
    IsSmoothPath C → (∀ s, IsConnection (C s)) → ∀ s a x,
      HasDerivAt (fun r => G t (C r) a x) (D (C s) (formVelocity C s) a x) s) :
    HasChainRule e F G := by
  intro t B hB hc s₀ a x
  obtain ⟨D, hD⟩ := h t
  set U := (F t).transition e
  set S := fun x => (e.transition (F t) x).det • (e.transition (F t) x).transpose⁻¹
  have key : ∀ C : ℝ → Form M, IsSmoothPath C → (∀ s, IsConnection (C s)) → ∀ s,
      HasDerivAt (fun r => pathGradient e F G t (C r) a x)
        (matForm S (D (matForm U (C s)) (matForm U (formVelocity C s))) a x) s :=
      fun C hC hCc s => by
    have hC₁ : IsSmoothPath fun r => matForm U (C r) := fun i =>
      contMDiff_finsetSum fun j _ =>
        ((contMDiff_transition (F t) e i j).comp contMDiff_snd).smul (hC j)
    have hv : formVelocity (fun r => matForm U (C r)) s = matForm U (formVelocity C s) := by
      funext i y
      exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        (hasDerivAt_formVelocity hC s j y).const_smul (U y i j)).deriv
    have hd := hD _ hC₁ (fun r => isConnection_matForm (F t) e (hCc r)) s
    rw [hv] at hd
    simp only [pathGradient, inv_transition e (F t)]
    exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
      (hd j x).const_smul (S x a j)
  have hw : IsConnection (formVelocity B s₀) := isConnection_formVelocity hB hc s₀
  have hline := key (fun r => B s₀ + r • formVelocity B s₀)
    (fun b => ((hc s₀ b).1.comp contMDiff_snd).add
      (contMDiff_fst.smul ((hw b).1.comp contMDiff_snd)))
    (fun r => (hc s₀).add (hw.smul r)) 0
  have hvel : formVelocity (fun r : ℝ => B s₀ + r • formVelocity B s₀) 0 = formVelocity B s₀ := by
    funext b y
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const (formVelocity B s₀ b y)).const_add
      (B s₀ b y)).congr_deriv (one_smul _ _)).deriv
  rw [hline.deriv, hvel, zero_smul, add_zero]
  exact key B hB hc s₀

/-- **The linearised field of time dependent data on an infinitesimal gauge transformation.** -/
theorem starCovCurl_add_deriv_pathGradient (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {t : ℝ} {B : Form M} (hB : IsConnection B)
    {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) (a : Fin 3)
    (x : M) :
    starCovCurl (F t) B (covDeriv (F t) B ξ) a x +
        deriv (fun r : ℝ => pathGradient e F G t (B + r • covDeriv (F t) B ξ) a x) 0 =
      ⁅starCurvature (F t) B a x + pathGradient e F G t B a x, ξ x⁆ := by
  obtain ⟨g, hgG, hgs, hgB, hv, hg0, hgd⟩ := exists_gauge_path (e := F t) hB hξ hre
  have h1 := (hasDerivAt_starCurvature (F t) hgs 0 a x).fun_add
    (hGd t _ hgs
      (fun s => isConnection_gaugeTransform (F t) (hgG s) hB) 0 a x)
  simp only [hgB, hv] at h1
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (g s x)) (star (ξ x)) 0 := by
    simp only [← hL]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hgd x)
  have h2 := (hs.mul_const (starCurvature (F t) B a x + pathGradient e F G t B a x)).fun_mul (hgd x)
  refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))).trans ?_
  · dsimp only
    rw [starCurvature_gaugeTransform (F t) (hgG s) hB,
      pathGradient_gaugeTransform (hGc _ (hgG s)) t hB, mul_add, add_mul]
  · have hst : star (ξ x) = -ξ x := by ext <;> simp [hre x]
    simp [congrFun hg0 x, hst, Ring.lie_def]
    abel

variable (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

section
include hF

/-- The matrix of the moving frame is smooth in time and point. -/
theorem contMDiff_det_transition : IsSmoothFamily fun t x => (e.transition (F t) x).det := by
  simp only [Matrix.det_fin_three]
  have h := hF
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
      (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))

/-- **The determinant of the moving frame** has the trace of the velocity as logarithmic
derivative. -/
theorem hasDerivAt_det_transition (t : ℝ) (x : M) :
    HasDerivAt (fun s => (e.transition (F s) x).det)
      ((pathVelocity e F t x).trace * (e.transition (F t) x).det) t := by
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b =>
    deriv (fun s => e.transition (F s) x a b) t
  have hd : ∀ a b, HasDerivAt (fun s => e.transition (F s) x a b) (D a b) t := fun a b =>
    ((mdifferentiable_iff_differentiable.1 (((hF a b).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt
  set V := pathVelocity e F t x
  have hV : D = V * e.transition (F t) x := by
    show D = D * (e.transition (F t) x)⁻¹ * e.transition (F t) x
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (e.transition (F t) x)
      (det_transition_pos e (F t) x).ne'.isUnit, Matrix.mul_one]
  rw [funext fun s => Matrix.det_fin_three (e.transition (F s) x)]
  refine (((((((hd 0 0).fun_mul (hd 1 1)).fun_mul (hd 2 2)).fun_sub
    (((hd 0 0).fun_mul (hd 1 2)).fun_mul (hd 2 1))).fun_sub
    (((hd 0 1).fun_mul (hd 1 0)).fun_mul (hd 2 2))).fun_add
    (((hd 0 1).fun_mul (hd 1 2)).fun_mul (hd 2 0))).fun_add
    (((hd 0 2).fun_mul (hd 1 0)).fun_mul (hd 2 1))).fun_sub
    (((hd 0 2).fun_mul (hd 1 1)).fun_mul (hd 2 0)) |>.congr_deriv ?_
  rw [hV, Matrix.det_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The pure gauge path in the moving frame is a smooth path of imaginary pairs. -/
theorem pathPureGauge_mem_smoothPaths (hA : IsSmoothPath A) (hc : ∀ t, IsConnection (A t))
    {ξ : ℝ → M → ℍ[ℝ]} (hξ : IsSmoothFamily ξ) (hre : ∀ t x, (ξ t x).re = 0) :
    (fun t => ((fun x => deriv (fun s => ξ s x) t), covDeriv (F t) (A t) (ξ t))) ∈
      smoothPaths M := by
  refine ⟨⟨contMDiff_timeDeriv hξ, fun a => ?_⟩, fun t x =>
    ⟨re_timeDeriv_eq_zero hξ hre t x, fun a => ?_⟩⟩
  · have h : IsSmoothFamily fun t x => (∑ b, e.transition (F t) x a b • e.deriv b (ξ t) x) +
        ⁅A t a x, ξ t x⁆ :=
      (contMDiff_finsetSum fun b _ => (hF a b).smul
        (contMDiff_deriv_family e hξ b)).add (isSmoothFamily_lie (hA a) hξ)
    refine Eq.mp (congrArg IsSmoothFamily (funext fun t => funext fun x => ?_)) h
    simp only [covDeriv, deriv_eq_sum_transition e (F t), ]
  · simp [covDeriv, Ring.lie_def,
      re_deriv_eq_zero (F t) (contMDiff_slice hξ t) (hre t) a x, (hc t a).2 x, hre t x]
    ring

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- **The linearised operator of a solution of time dependent data on pure gauge.** -/
theorem pathLinearization_pureGauge (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    (hA : IsPathSolution e F G α β A) {ξ : ℝ → M → ℍ[ℝ]}
    (hξ : IsSmoothFamily ξ) (hre : ∀ t x, (ξ t x).re = 0) (t : ℝ) :
    pathLinearization e F G A
        (fun t => ((fun x => deriv (fun s => ξ s x) t), covDeriv (F t) (A t) (ξ t))) t =
      (fun x => deriv (fun s => deriv (fun r => ξ r x) s) t -
          (covAdjoint (F t) (A t) (covDeriv (F t) (A t) (ξ t)) x +
            (pathVelocity e F t x).trace • deriv (fun s => ξ s x) t), 0) := by
  have hs : IsSmoothPath A := hA.2.1
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [pathLinearization, timeDeriv, pathOperatorAt, extendedHessian]
  · set f := F t
    have hAx := hasDerivAt_formVelocity hs t a x
    have hFx := ((contDiff_time hξ x).differentiable (by simp) t).hasDerivAt
    have hfd : HasDerivAt (fun s => (F s).deriv a (ξ s) x)
        (∑ b, pathVelocity e F t x a b • f.deriv b (ξ t) x +
          f.deriv a (fun y => deriv (fun s => ξ s y) t) x) t := by
      have hd : ∀ c, HasDerivAt (fun s => e.transition (F s) x a c)
          (deriv (fun s => e.transition (F s) x a c) t) t := fun c =>
        ((mdifferentiable_iff_differentiable.1 (((hF a c).comp
          (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt
      have hfix := hasDerivAt_deriv_pathFrame hF (ξ t) t a x
      have hfix' : HasDerivAt (fun s => ∑ c, e.transition (F s) x a c • e.deriv c (ξ t) x)
          (∑ c, deriv (fun s => e.transition (F s) x a c) t • e.deriv c (ξ t) x) t :=
        HasDerivAt.fun_sum fun c _ => (hd c).smul_const _
      have heq := (hfix.congr_of_eventuallyEq (.of_forall fun s =>
        (deriv_eq_sum_transition e (F s) a (ξ t) x).symm)).unique hfix'
      refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun c _ =>
        (hd c).fun_smul (hasDerivAt_deriv_family e hξ c t x)).congr_deriv ?_).congr_of_eventuallyEq
          (.of_forall fun s => deriv_eq_sum_transition e (F s) a (ξ s) x)
      rw [heq, deriv_eq_sum_transition e f a _ x, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => add_comm _ _
    have hd : HasDerivAt (fun s => covDeriv (F s) (A s) (ξ s) a x)
        (∑ b, pathVelocity e F t x a b • covDeriv f (A t) (ξ t) b x +
          covDeriv f (A t) (fun y => deriv (fun s => ξ s y) t) a x +
          ⁅starCurvature f (A t) a x + pathGradient e F G t (A t) a x, ξ t x⁆) t := by
      refine ((hfd.fun_add ((hAx.fun_mul hFx).fun_sub (hFx.fun_mul hAx))).congr_deriv ?_
        ).congr_of_eventuallyEq (.of_forall fun s => by simp [covDeriv, Ring.lie_def])
      rw [show formVelocity A t a x = _ from hA.2.2.1 t a x]
      simp only [pathField, covDeriv, Ring.lie_def, Pi.add_apply, matForm, Fin.sum_univ_three,
        add_mul, mul_add, sub_eq_add_neg, smul_add, smul_neg, smul_mul_assoc, mul_smul_comm,
        neg_add_rev]
      abel
    have h := starCovCurl_add_deriv_pathGradient hGd hGc (t := t) (hA.1 t) (contMDiff_slice hξ t)
      (hre t) a x
    show deriv (fun s => covDeriv (F s) (A s) (ξ s) a x) t -
      (covDeriv f (A t) (fun y => deriv (fun s => ξ s y) t) a x +
          starCovCurl f (A t) (covDeriv f (A t) (ξ t)) a x +
        (deriv (fun r : ℝ => pathGradient e F G t (A t + r • covDeriv f (A t) (ξ t)) a x) 0 +
          matForm (pathVelocity e F t) (covDeriv f (A t) (ξ t)) a x)) = 0
    rw [hd.deriv, ← h, matForm]
    abel

variable [T2Space M]

/-- **The function part of a decaying section orthogonal to the range of the damped operator
vanishes**, if the damping grows at most at the rate of the damping times the trace of the velocity
of the frames. -/
theorem path_fst_eq_zero_of_damped_orthogonal (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hleft : ∀ t ≤ -R₀, F t = F (-R₀)) (hright : ∀ t, R₀ ≤ t → F t = F R₀)
    (hA : IsPathSolution e F G α β A)
    {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t) (hd'c : Continuous d')
    (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace) (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e F G A u t - (d t • (u t).1, 0)) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : ∀ t x, (c t).1 x = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun with hμ
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpar : ∀ {f : ℝ → M → ℝ}, (Continuous fun p : ℝ × M => f p.1 p.2) →
      Continuous fun t => ∫ x, f t x ∂μ := fun {f} hf => by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := f) hf
      (isCompact_univ (X := M))
  have hzero : ∀ {f : M → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ = 0 → ∀ x, f x = 0 :=
    fun hf h0 h x => congrFun ((hf.ae_eq_iff_eq μ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg h0 (hint hf)).1 h)) x
  have hsl : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ → M → V},
      IsSmoothFamily F → ∀ t, Continuous (F t) := fun hF t => (contMDiff_slice hF t).continuous
  have hs : IsSmoothPath A := hA.2.1
  obtain ⟨hγ, hb, hcre, δ, hδ, hbd⟩ := hc
  set γ : ℝ → M → ℍ[ℝ] := fun t => (c t).1
  have hγs : IsSmoothFamily γ := hγ
  set J : ℝ → M → ℝ := fun t x => (e.transition (F t) x).det
  have hJs : IsSmoothFamily J := contMDiff_det_transition hF
  have hJp : ∀ t x, 0 < J t x := fun t x => det_transition_pos e (F t) x
  set V : ℝ → M → ℝ := fun t x => (pathVelocity e F t x).trace
  have hJd : ∀ t x, HasDerivAt (fun s => J s x) (V t x * J t x) t := fun t x =>
    hasDerivAt_det_transition hF t x
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hVc : Continuous fun p : ℝ × M => V p.1 p.2 := by
    refine ((contMDiff_timeDeriv hJs).continuous.div₀ hJs.continuous fun p =>
      (hJp p.1 p.2).ne').congr fun p => ?_
    simp only
    rw [(hJd p.1 p.2).deriv, mul_div_cancel_right₀ _ (hJp p.1 p.2).ne']
  set η : ℝ → M → ℍ[ℝ] := fun t x => J t x • γ t x
  have hηs : IsSmoothFamily η := hJs.smul hγs
  have hηre : ∀ t x, (η t x).re = 0 := fun t x => by simp [η, γ, (hcre t x).1]
  set η' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => η s x) t
  have hη's : IsSmoothFamily η' := contMDiff_timeDeriv hηs
  set dη : ℝ → Form M := fun t => covDeriv (F t) (A t) (η t)
  have hdη : IsSmoothPath dη :=
    (pathPureGauge_mem_smoothPaths hF hs hA.1 hηs hηre).1.2
  obtain ⟨C₀, hC₀⟩ := hbd 0 []
  obtain ⟨C₁, hC₁⟩ := hbd 1 []
  set g : ℝ → ℝ := fun t => ∫ x,
    (J t x)⁻¹ * (⟪η' t x, η' t x⟫ + ∑ a, ⟪dη t a x, dη t a x⟫) ∂μ
  set h : ℝ → ℝ := fun t => ∫ x, ⟪η' t x, γ t x⟫ ∂μ
  have hJi : Continuous fun p : ℝ × M => (J p.1 p.2)⁻¹ :=
    hJs.continuous.inv₀ fun p => (hJp p.1 p.2).ne'
  have hgc : Continuous g := hpar (hJi.mul ((hη's.continuous.inner hη's.continuous).add
    (continuous_finsetSum _ fun a _ => (hdη a).continuous.inner (hdη a).continuous)))
  have hhc : Continuous h := hpar (hη's.continuous.inner hγs.continuous)
  set h₀ : ℝ → ℝ := fun t => ∫ x, ⟪η t x, γ t x⟫ ∂μ
  set γ' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => γ s x) t
  have hγ's : IsSmoothFamily γ' := contMDiff_timeDeriv hγs
  have hh₀c : Continuous h₀ := hpar (hηs.continuous.inner hγs.continuous)
  have hη'e : ∀ t x, η' t x = J t x • γ' t x + (V t x * J t x) • γ t x := fun t x =>
    ((hJd t x).fun_smul ((contDiff_time hγs x).differentiable (by simp) t).hasDerivAt).deriv
  set v : ℝ → ℝ := fun t => ∫ x, V t x * ⟪η t x, γ t x⟫ ∂μ
  have hvc : Continuous v := hpar (hVc.mul (hηs.continuous.inner hγs.continuous))
  have hh₀ : ∀ t, HasDerivAt h₀ (2 * h t - v t) t := fun t => by
    refine (hasDerivAt_integral_family e
      (f' := fun t x => ⟪η t x, γ' t x⟫ + ⟪η' t x, γ t x⟫)
      (fun s => (hsl hηs s).inner (hsl hγs s))
      ((hηs.continuous.inner hγ's.continuous).add (hη's.continuous.inner hγs.continuous))
      (fun s x => (((contDiff_time hηs x).differentiable (by simp) s).hasDerivAt).inner ℝ
        (((contDiff_time hγs x).differentiable (by simp) s).hasDerivAt)) t).congr_deriv ?_
    simp only [h, v]
    rw [← integral_const_mul, ← integral_sub (g := fun x => V t x * ⟪η t x, γ t x⟫)
      ((hint ((hsl hη's t).inner (hsl hγs t))).const_mul 2)
      (hint ((hVc.comp (Continuous.prodMk_right t)).mul ((hsl hηs t).inner (hsl hγs t))))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [η, hη'e, inner_add_left, real_inner_smul_left, real_inner_comm (γ' t x) (γ t x)]
    ring
  have hgf0 : ∀ t x, 0 ≤ (J t x)⁻¹ * (⟪η' t x, η' t x⟫ + ∑ a, ⟪dη t a x, dη t a x⟫) :=
    fun t x => mul_nonneg (inv_nonneg.2 (hJp t x).le) (add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun a _ => real_inner_self_nonneg))
  have hg0 : ∀ t, 0 ≤ g t := fun t => integral_nonneg (hgf0 t)
  have hγ0 : ∀ t x, ‖γ t x‖ ≤ |C₀| * Real.exp (-δ * |t|) := fun t x => (hC₀ t trivial x).1.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hγ1 : ∀ t x, ‖deriv (fun s => γ s x) t‖ ≤ |C₁| * Real.exp (-δ * |t|) := fun t x =>
    (hC₁ t trivial x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := -R₀) (b := R₀)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hJs.continuous.continuousOn
  obtain ⟨D', hD'⟩ := ((isCompact_Icc (a := -R₀) (b := R₀)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (contMDiff_timeDeriv hJs).continuous.continuousOn
  have hJb : ∀ t x, |J t x| ≤ |D| ∧ |deriv (fun s => J s x) t| ≤ |D'| := fun t x => by
    by_cases ht : t ∈ Icc (-R₀) R₀
    · exact ⟨(hD (t, x) ⟨ht, trivial⟩).trans (le_abs_self _),
        (hD' (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)⟩
    obtain ⟨t₀, ht₀, hev⟩ : ∃ t₀ ∈ Icc (-R₀) R₀, ∀ᶠ s in 𝓝 t, J s x = J t₀ x := by
      rcases lt_or_ge t (-R₀) with h | h
      · exact ⟨-R₀, ⟨le_rfl, by linarith⟩, (eventually_lt_nhds h).mono fun s hs => by
          simp only [J, hleft s hs.le]⟩
      · exact ⟨R₀, ⟨by linarith, le_rfl⟩,
          (eventually_gt_nhds (lt_of_not_ge fun h' => ht ⟨h, h'⟩)).mono fun s hs => by
            simp only [J, hright s hs.le]⟩
    rw [hev.self_of_nhds, ((hasDerivAt_const t _).congr_of_eventuallyEq hev).deriv, abs_zero]
    exact ⟨(hD (t₀, x) ⟨ht₀, trivial⟩).trans (le_abs_self _), abs_nonneg _⟩
  set E := |D'| * |C₀| + |D| * |C₁|
  have hη'b : ∀ t x, ‖η' t x‖ ≤ E * Real.exp (-δ * |t|) := fun t x => by
    have hd : η' t x = J t x • deriv (fun s => γ s x) t + deriv (fun s => J s x) t • γ t x :=
      (((contDiff_time hJs x).differentiable (by simp) t).hasDerivAt.fun_smul
        ((contDiff_time hγs x).differentiable (by simp) t).hasDerivAt).deriv
    rw [hd, add_mul, add_comm (|D'| * _ * _), mul_assoc, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_mul (hJb t x).1 (hγ1 t x) (norm_nonneg _) (abs_nonneg _)
    · exact mul_le_mul (hJb t x).2 (hγ0 t x) (norm_nonneg _) (abs_nonneg _)
  have hhi : Integrable h := by
    refine ((integrable_exp_neg_abs_time (add_pos hδ hδ)).const_mul
      (E * |C₀| * μ.real univ)).mono' hhc.aestronglyMeasurable (.of_forall fun t => ?_)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint (continuous_norm.comp
      ((hsl hη's t).inner (hsl hγs t))))
      (integrable_const (E * |C₀| * Real.exp (-(δ + δ) * |t|))) fun x => ?_).trans_eq ?_)
    · rw [show -(δ + δ) * |t| = -δ * |t| + -δ * |t| by ring, Real.exp_add, mul_mul_mul_comm]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hη'b t x) (hγ0 t x) (norm_nonneg _) (by positivity))
    · rw [integral_const, smul_eq_mul]
      ring
  obtain ⟨Q, hQ⟩ := hdb
  have hh₀i : Integrable h₀ := by
    refine ((integrable_exp_neg_abs_time (add_pos hδ hδ)).const_mul
      (|D| * |C₀| * |C₀| * μ.real univ)).mono' hh₀c.aestronglyMeasurable (.of_forall fun t => ?_)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint (continuous_norm.comp
      ((hsl hηs t).inner (hsl hγs t))))
      (integrable_const (|D| * |C₀| * |C₀| * Real.exp (-(δ + δ) * |t|))) fun x => ?_).trans_eq ?_)
    · rw [show -(δ + δ) * |t| = -δ * |t| + -δ * |t| by ring, Real.exp_add,
        show |D| * |C₀| * |C₀| * (Real.exp (-δ * |t|) * Real.exp (-δ * |t|)) =
          |D| * (|C₀| * Real.exp (-δ * |t|)) * (|C₀| * Real.exp (-δ * |t|)) by ring]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hγ0 t x) (norm_nonneg _)
        (by positivity))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hJb t x).1 (hγ0 t x) (norm_nonneg _) (abs_nonneg _)
    · rw [integral_const, smul_eq_mul]
      ring
  have hhi' : Integrable fun t => h t + d t * h₀ t / 2 :=
    hhi.add ((hh₀i.bdd_mul hdc.aestronglyMeasurable
      (.of_forall fun t => (Real.norm_eq_abs _).trans_le (hQ t))).div_const 2)
  have key : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, χ t * (g t + (d t * v t - d' t * h₀ t) / 2) =
        -∫ t, deriv χ t * (h t + d t * h₀ t / 2) := by
    intro χ hχ hχc
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
    have hχ0 : ∀ t, R < |t| → χ t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun hmem => (hR t hmem).not_gt ht
    set ξ : ℝ → M → ℍ[ℝ] := fun t x => χ t • η t x
    have hξs : IsSmoothFamily ξ := (hχ.contMDiff.comp contMDiff_fst).smul hηs
    have hξre : ∀ t x, (ξ t x).re = 0 := fun t x => by simp [ξ, hηre t x]
    have hev : ∀ t, R < |t| → ∀ᶠ s in 𝓝 t, χ s = 0 := fun t ht =>
      ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono fun s hs => hχ0 s hs
    set u : PairPath M := fun t =>
      ((fun x => deriv (fun s => ξ s x) t), covDeriv (F t) (A t) (ξ t))
    have hpg : u ∈ sections e := by
      refine mem_sections_of_eq_zero (pathPureGauge_mem_smoothPaths hF hs hA.1 hξs hξre)
        (R := R) fun t ht => ?_
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
      · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
          ((hev t ht).mono fun s hs => by simp [ξ, hs])).deriv
      · have hz : ξ t = fun _ => 0 := funext fun y => by simp [ξ, hχ0 t ht]
        show covDeriv (F t) (A t) (ξ t) a x = 0
        rw [hz]
        simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const, Ring.lie_def]
        exact add_zero 0
    have hξ' : ∀ t x, deriv (fun s => ξ s x) t = deriv χ t • η t x + χ t • η' t x := fun t x => by
      simp only [ξ]
      rw [(((hχ.differentiable (by simp) t).hasDerivAt).fun_smul
        (((contDiff_time hηs x).differentiable (by simp) t).hasDerivAt)).deriv, add_comm]
    set ξ' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => ξ s x) t
    have hξ's : IsSmoothFamily ξ' := contMDiff_timeDeriv hξs
    set ξ'' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => ξ' s x) t
    have hξ''s : IsSmoothFamily ξ'' := contMDiff_timeDeriv hξ's
    set K : ℝ → ℝ := fun t => ∫ x, ⟪ξ' t x, γ t x⟫ ∂μ
    set K' : ℝ → ℝ := fun t => ∫ x, ⟪ξ' t x, γ' t x⟫ + ⟪ξ'' t x, γ t x⟫ ∂μ
    have hK' : Continuous K' := hpar ((hξ's.continuous.inner hγ's.continuous).add
      (hξ''s.continuous.inner hγs.continuous))
    have hK : ∀ t, HasDerivAt K (K' t) t := fun t => hasDerivAt_integral_family e
      (f' := fun t x => ⟪ξ' t x, γ' t x⟫ + ⟪ξ'' t x, γ t x⟫)
      (fun s => (hsl hξ's s).inner (hsl hγs s))
      ((hξ's.continuous.inner hγ's.continuous).add (hξ''s.continuous.inner hγs.continuous))
      (fun s x => (((contDiff_time hξ's x).differentiable (by simp) s).hasDerivAt).inner ℝ
        (((contDiff_time hγs x).differentiable (by simp) s).hasDerivAt)) t
    have hK0' : ∀ t, R < |t| → K t = 0 := fun t ht => by
      simp [K, ξ', hξ', hχ0 t ht,
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev t ht)).deriv]
    have hK'0 : ∀ t, R < |t| → K' t = 0 := fun t ht => (hK t).deriv.symm.trans
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (((continuous_abs.tendsto t).eventually
        (eventually_gt_nhds ht)).mono fun s hs => hK0' s hs)).deriv
    have hcpt : ∀ {f : ℝ → ℝ}, (∀ t, R < |t| → f t = 0) → HasCompactSupport f := fun h0 =>
      HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht =>
        h0 t (not_le.1 fun hle => ht (abs_le.1 hle))
    have hKi : Integrable K' := hK'.integrable_of_hasCompactSupport (hcpt hK'0)
    have hKc : Continuous K := continuous_iff_continuousAt.2 fun t => (hK t).continuousAt
    have hK0 : ∫ t, K' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hK hKi
      (hKc.integrable_of_hasCompactSupport (hcpt hK0'))
    have hχg : Integrable fun t => χ t * (g t + (d t * v t - d' t * h₀ t) / 2) :=
      (hχ.continuous.mul (hgc.add (((hdc.mul hvc).sub
        (hd'c.mul hh₀c)).div_const 2))).integrable_of_hasCompactSupport
        hχc.mul_right
    have hχh : Integrable fun t => deriv χ t * (h t + d t * h₀ t / 2) :=
      ((hχ.continuous_deriv (by simp)).mul
        (hhc.add ((hdc.mul hh₀c).div_const 2))).integrable_of_hasCompactSupport
          hχc.deriv.mul_right
    set L : ℝ → ℝ := fun t => χ t * d t * h₀ t
    set L' : ℝ → ℝ := fun t =>
      (deriv χ t * d t + χ t * d' t) * h₀ t + χ t * (d t * (2 * h t - v t))
    have hL : ∀ t, HasDerivAt L (L' t) t := fun t => by
      refine ((((hχ.differentiable (by simp) t).hasDerivAt).fun_mul (hd t)).fun_mul
        (hh₀ t)).congr_deriv ?_
      simp only [L']
      ring
    have hLi : Integrable L' :=
      ((((hχ.continuous_deriv (by simp)).mul hdc).add (hχ.continuous.mul hd'c)).mul hh₀c).add
        (hχ.continuous.mul (hdc.mul ((continuous_const.mul hhc).sub hvc)))
        |>.integrable_of_hasCompactSupport (hcpt fun t ht => by
          simp [hχ0 t ht,
            ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev t ht)).deriv])
    have hL0 : ∫ t, L' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hL hLi
      ((continuous_iff_continuousAt.2 fun t => (hL t).continuousAt).integrable_of_hasCompactSupport
        (hcpt fun t ht => by simp [L, hχ0 t ht]))
    have hpair : ∀ t,
        ∫ x, pairInner (pathLinearization e F G A u t - (d t • (u t).1, 0)) (c t) x ∂μ =
          K' t - L' t / 2 -
            (deriv χ t * (h t + d t * h₀ t / 2) +
              χ t * (g t + (d t * v t - d' t * h₀ t) / 2)) := fun t => by
      set f := F t
      have hρ : ∀ x, Manifold.frameRatio e.isFrame f.toFun x = (J t x)⁻¹ := fun x => by
        rw [Manifold.frameRatio, ← transition_eq_frameMatrix]
        exact congrArg (·⁻¹) (abs_of_pos (hJp t x))
      have hd : ∀ a x, covDeriv f (A t) (ξ t) a x = χ t • dη t a x := fun a x => by
        have hsm : f.deriv a (fun y => χ t • η t y) x = χ t • f.deriv a (η t) x :=
          f.deriv_const_smul a (χ t) ((contMDiff_slice hηs t x).mdifferentiableAt (by simp))
        simp [dη, f, covDeriv, ξ, hsm, Ring.lie_def, smul_sub]
      have hgreen : ∫ x, ⟪covAdjoint f (A t) (covDeriv f (A t) (ξ t)) x, γ t x⟫ ∂μ =
          χ t * ∫ x, (J t x)⁻¹ * ∑ a, ⟪dη t a x, dη t a x⟫ ∂μ := by
        have h1 := integral_inner_covAdjoint_covDeriv f (hA.1 t) (contMDiff_slice hξs t)
          (contMDiff_slice hηs t)
        rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame,
          Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame] at h1
        simp only [hρ, smul_eq_mul, hd, real_inner_smul_left, ← Finset.mul_sum] at h1
        rw [← integral_const_mul]
        refine (Eq.trans ?_ (h1.trans ?_))
        · refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [η, real_inner_smul_right]
          rw [← mul_assoc, inv_mul_cancel₀ (hJp t x).ne', one_mul]
        · exact integral_congr_ae (ae_of_all _ fun x => by simp only [dη, f]; ring)
      have hca : Continuous fun x => ⟪covAdjoint f (A t) (covDeriv f (A t) (ξ t)) x, γ t x⟫ :=
        ((isSmoothPair_extendedHessian f (hA.1 t) (u := ((0 : M → ℍ[ℝ]), covDeriv f (A t) (ξ t)))
          ⟨contMDiff_const, fun _ => by simp, fun a =>
            ((isSmoothPair_slice (pathPureGauge_mem_smoothPaths hF hs hA.1 hξs hξre) t).2.2
              a)⟩).1.continuous.inner (hsl hγs t))
      have hi₁ : Continuous fun x => ⟪ξ' t x, γ' t x⟫ := (hsl hξ's t).inner (hsl hγ's t)
      have hi₂ : Continuous fun x => ⟪ξ'' t x, γ t x⟫ := (hsl hξ''s t).inner (hsl hγs t)
      have hi₄ : Continuous fun x => (J t x)⁻¹ * ⟪η' t x, η' t x⟫ :=
        (hJi.comp (continuous_const.prodMk continuous_id)).mul ((hsl hη's t).inner (hsl hη's t))
      have hi₃ : Continuous fun x => (J t x)⁻¹ * ∑ a, ⟪dη t a x, dη t a x⟫ :=
        (hJi.comp (continuous_const.prodMk continuous_id)).mul (continuous_finsetSum _ fun a _ =>
          (hsl (hdη a) t).inner (hsl (hdη a) t))
      have hi₅ : Continuous fun x => ⟪η' t x, γ t x⟫ := (hsl hη's t).inner (hsl hγs t)
      have hi₇ : Continuous fun x => ⟪d t • ξ' t x, γ t x⟫ :=
        ((hsl hξ's t).const_smul (d t)).inner (hsl hγs t)
      have hdK : ∫ x, ⟪d t • ξ' t x, γ t x⟫ ∂μ = d t * (deriv χ t * h₀ t + χ t * h t) := by
        simp only [h₀, h, mul_add, ← integral_const_mul]
        rw [← integral_add ((hint ((hsl hηs t).inner (hsl hγs t))).const_mul _ |>.const_mul _)
          ((hint ((hsl hη's t).inner (hsl hγs t))).const_mul _ |>.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [ξ', hξ', inner_add_left, real_inner_smul_left]
        ring
      have hi₆ : Continuous fun x => ⟪V t x • ξ' t x, γ t x⟫ := by
        refine Continuous.inner ?_ (hsl hγs t)
        refine Continuous.smul (f := V t) ?_ (hsl hξ's t)
        have : V t = fun x => deriv (fun s => J s x) t / J t x := funext fun x => by
          rw [(hJd t x).deriv, mul_div_cancel_right₀ _ (hJp t x).ne']
        rw [this]
        exact (hsl (contMDiff_timeDeriv hJs) t).div₀ (hsl hJs t) fun x => (hJp t x).ne'
      have e1 : ∫ x, pairInner (pathLinearization e F G A u t - (d t • (u t).1, 0)) (c t) x ∂μ =
          ∫ x, ⟪ξ'' t x, γ t x⟫ ∂μ - ∫ x, ⟪V t x • ξ' t x, γ t x⟫ ∂μ -
            χ t * ∫ x, (J t x)⁻¹ * ∑ a, ⟪dη t a x, dη t a x⟫ ∂μ -
            ∫ x, ⟪d t • ξ' t x, γ t x⟫ ∂μ := by
        rw [← hgreen, ← integral_sub (hint hi₂) (hint hi₆), ← integral_sub (f := fun x =>
          ⟪ξ'' t x, γ t x⟫ - ⟪V t x • ξ' t x, γ t x⟫) ((hint hi₂).sub (hint hi₆)) (hint hca),
          ← integral_sub (f := fun x => ⟪ξ'' t x, γ t x⟫ - ⟪V t x • ξ' t x, γ t x⟫ -
            ⟪covAdjoint f (A t) (covDeriv f (A t) (ξ t)) x, γ t x⟫)
            (((hint hi₂).sub (hint hi₆)).sub (hint hca)) (hint hi₇)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [u, pathLinearization_pureGauge hF hGd hGc hA hξs hξre t, pairInner,
          Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_zero, Pi.smul_apply,
          Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero, inner_sub_left,
          inner_add_left]
        show ⟪ξ'' t x, γ t x⟫ - (⟪covAdjoint f (A t) (covDeriv f (A t) (ξ t)) x, γ t x⟫ +
          ⟪V t x • ξ' t x, γ t x⟫) - ⟪d t • ξ' t x, γ t x⟫ = _
        ring
      have e2 : ∫ x, ⟪ξ' t x, γ' t x⟫ ∂μ + ∫ x, ⟪V t x • ξ' t x, γ t x⟫ ∂μ =
          deriv χ t * h t + χ t * ∫ x, (J t x)⁻¹ * ⟪η' t x, η' t x⟫ ∂μ := by
        rw [← integral_add (hint hi₁) (hint hi₆), ← integral_const_mul (deriv χ t),
          ← integral_const_mul (χ t), ← integral_add ((hint hi₅).const_mul _)
          ((hint hi₄).const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hη'e : η' t x = J t x • γ' t x + (V t x * J t x) • γ t x :=
          ((hJd t x).fun_smul ((contDiff_time hγs x).differentiable (by simp) t).hasDerivAt).deriv
        have hJ := (hJp t x).ne'
        simp only [ξ', hξ', η, hη'e, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right]
        field_simp
        simp only [real_inner_comm (γ' t x) (γ t x)]
        ring
      rw [e1, hdK]
      simp only [K', L', g, mul_add]
      rw [integral_add (hint hi₁) (hint hi₂), integral_add (hint hi₄) (hint hi₃)]
      linear_combination -e2
    have := horth _ hpg
    simp only [hpair] at this
    rw [integral_sub (f := fun t => K' t - L' t / 2) (hKi.sub (hLi.div_const 2))
      (show Integrable fun t => deriv χ t * (h t + d t * h₀ t / 2) +
        χ t * (g t + (d t * v t - d' t * h₀ t) / 2) from hχh.add hχg),
      integral_sub hKi (hLi.div_const 2), integral_div, hK0, hL0, integral_add hχh hχg] at this
    linarith
  have hdv : ∀ t, d' t * h₀ t ≤ d t * v t := fun t => by
    have hi := (hsl hηs t).inner (𝕜 := ℝ) (hsl hγs t)
    simp only [h₀, v]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hint hi).const_mul _)
      ((hint ((hVc.comp (Continuous.prodMk_right t)).mul hi)).const_mul _) fun x => ?_
    simp only [η, real_inner_smul_left]
    nlinarith [hrate t x, mul_nonneg (hJp t x).le (real_inner_self_nonneg (x := γ t x))]
  have hgz : ∀ t, g t = 0 := fun t => by
    have hsum := eq_zero_of_cutoff (hgc.add (((hdc.mul hvc).sub (hd'c.mul hh₀c)).div_const 2))
      (fun s => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
        linarith [hg0 s, hdv s]) hhi' key t
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply] at hsum
    linarith [hg0 t, hdv t]
  have hη'0 : ∀ t x, η' t x = 0 := fun t x => by
    have h1 := hzero (f := fun x => (J t x)⁻¹ * (⟪η' t x, η' t x⟫ + ∑ a, ⟪dη t a x, dη t a x⟫))
      ((hJi.comp (continuous_const.prodMk continuous_id)).mul
        (((hsl hη's t).inner (hsl hη's t)).add (continuous_finsetSum _ fun a _ =>
          (hsl (hdη a) t).inner (hsl (hdη a) t))))
      (hgf0 t) (hgz t) x
    exact inner_self_eq_zero.1 ((add_eq_zero_iff_of_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun a _ => real_inner_self_nonneg)).1
        ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero (hJp t x).ne'))).1
  intro t x
  have hγz : γ t x = 0 := by
    have hconst : ∀ s, η s x = η t x := fun s => is_const_of_deriv_eq_zero
      ((contDiff_time hηs x).differentiable (by simp)) (fun r => hη'0 r x) s t
    have hlim : Tendsto (fun s => η s x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => |D| * (|C₀| * Real.exp (-δ * |s|)))
        (.of_forall fun s => (norm_smul_le _ _).trans
          (mul_le_mul (hJb s x).1 (hγ0 s x) (norm_nonneg _) (abs_nonneg _))) ?_
      simpa using (((Real.tendsto_exp_atBot.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul
          |C₀|).const_mul |D|)
    simp only [hconst] at hlim
    exact (smul_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hlim)).resolve_left (hJp t x).ne'
  exact hγz

/-- **The function part of a decaying section orthogonal to the range vanishes.** -/
theorem path_fst_eq_zero_of_orthogonal (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hleft : ∀ t ≤ -R₀, F t = F (-R₀)) (hright : ∀ t, R₀ ≤ t → F t = F R₀)
    (hA : IsPathSolution e F G α β A)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e F G A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : ∀ t x, (c t).1 x = 0 :=
  path_fst_eq_zero_of_damped_orthogonal hF hGd hGc hR₀ hleft hright hA (d := 0) (d' := 0)
    (fun t => hasDerivAt_const t 0) continuous_const (fun _ _ => by simp)
    ⟨0, fun _ => by simp⟩ hc fun u hu => by simpa [Prod.mk_zero_zero] using horth u hu

/-- **Nothing but zero is orthogonal to the range** of the linearised operator of a solution of
time dependent data with onto 1-form row, among the decaying sections, for the volume of the first
frame. -/
theorem path_eq_zero_of_orthogonal (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hleft : ∀ t ≤ -R₀, F t = F (-R₀)) (hright : ∀ t, R₀ ≤ t → F t = F R₀)
    (hA : IsPathSolution e F G α β A)
    (hrow : ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (pathLinearization e F G A u t).2 = (w t).2)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e F G A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : c = 0 := by
  obtain ⟨hγ, hb, hcre, hsmall⟩ := hc
  obtain ⟨u, hu, huw⟩ := hrow c ⟨hγ, hb, hcre, hsmall⟩
  exact eq_zero_of_row (path_fst_eq_zero_of_orthogonal hF hGd hGc hR₀ hleft hright hA
    ⟨hγ, hb, hcre, hsmall⟩ horth) hb
    hsmall huw (horth u hu)

end

end FarTopology.InstantonClosed.Cylinder

end
