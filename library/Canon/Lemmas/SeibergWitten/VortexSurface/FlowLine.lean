/-
Solutions on the product of the line with a three-manifold that converge are trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.SeibergWitten.VortexSurface.Equations
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates

/-!
# Solutions that converge

A solution of the Seiberg-Witten equations on the product of the line with a closed three-manifold
is a path of pairs together with the component of the connection along the line. If it converges
exponentially at both ends then this component has a primitive with limits, and the gauge
transformation with this phase carries the solution to a trajectory.

## Main results

* `SeibergWitten.VortexSurface.exists_tendsSmoothly`: paths whose velocity decays converge.
* `SeibergWitten.VortexSurface.tendsToField_gaugeField_exp`: gauge transformations that converge.
* `SeibergWitten.VortexSurface.exists_flow_of_pathError_eq_zero`,
  `SeibergWitten.VortexSurface.exists_isFlowLine_of_pathError_eq_zero`: the trajectory.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Smooth phases. -/
private theorem contMDiff_expI {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (f x * Complex.I) :=
  (show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hf

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Repeated derivatives of a path along the slices. -/
theorem pathDerivs_map_succ (f : ℝ → Y → V) (w : List (Fin 3)) (t : ℝ) :
    pathDerivs e f (w.map Fin.succ) t = iteratedFrameDeriv e w (f t) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext y
    have h (f : ℝ → Y → V) :
        VortexSurface.pathDeriv e f t y (unit i.succ) = frameDeriv e i (f t) y := by
      fin_cases i <;> simp [VortexSurface.pathDeriv, unit]
    exact (h _).trans (congrArg (frameDeriv e i · y) ih)

/-- The derivatives along the slices of a section with an end. -/
theorem HasEnd.exists_iteratedFrameDeriv_le {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]} (h : HasEnd e x σ) :
    ∃ δ > 0, ∀ w, ∃ C, ∀ t, 0 ≤ t → ∀ y,
      ‖iteratedFrameDeriv e w (fun z => σ t z - x z) y‖ ≤ C * Real.exp (-(δ * t)) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun w => ?_⟩
  simpa only [pathDerivs_map_succ] using h (w.map Fin.succ)

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
include he

/-- The derivative in the time of repeated derivatives along the frame. -/
theorem hasDerivAt_iteratedFrameDeriv {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    (w : List (Fin 3)) (t : ℝ) (y : Y) : HasDerivAt (fun s => iteratedFrameDeriv e w (f s) y)
      (iteratedFrameDeriv e w (fun y => deriv (fun s => f s y) t) y) t := by
  have h (w : List (Fin 3)) : IsSmoothFunctionFamily fun s => iteratedFrameDeriv e w (f s) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact ih.frameDeriv he i
  refine ((h w).differentiableAt y t).hasDerivAt.congr_deriv ?_
  induction w generalizing y with
  | nil => rfl
  | cons i w ih =>
    exact (deriv_frameDeriv (h w) i t y).trans (congrArg (frameDeriv e i · y) (funext ih))

/-- A section with an end tends to it smoothly. -/
theorem HasEnd.tendsSmoothly {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]} (h : HasEnd e x σ)
    (hσ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (σ t)) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) :
    TendsSmoothly e atTop σ x := by
  obtain ⟨δ, hδ, h⟩ := h.exists_iteratedFrameDeriv_le
  intro w ε hε
  obtain ⟨C, hC⟩ := h w
  have h2 : Tendsto (fun t => C * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
  filter_upwards [h2.eventually_lt_const hε, eventually_ge_atTop 0] with t ht ht' y
  have h3 := congrFun (foldr_frameDeriv_sub he (hσ t) hx w) y
  exact (le_of_eq_of_le (congrArg norm h3.symm) (hC t ht' y)).trans_lt ht

variable [CompactSpace Y]

/-- **Paths whose velocity decays converge**, with all derivatives. -/
theorem exists_tendsSmoothly [CompleteSpace V] {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ w, ∃ C, ∀ t, 0 ≤ t → ∀ y,
      ‖iteratedFrameDeriv e w (fun y => deriv (fun s => f s y) t) y‖ ≤ C * Real.exp (-(δ * t))) :
    ∃ g : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g ∧ TendsSmoothly e atTop f g := by
  have h1 (w : List (Fin 3)) (ε : ℝ) (hε : 0 < ε) : ∃ S, ∀ s t, S ≤ s → S ≤ t → ∀ y,
      ‖iteratedFrameDeriv e w (f t) y - iteratedFrameDeriv e w (f s) y‖ < ε := by
    obtain ⟨C, hC⟩ := h w
    have h2 : Tendsto (fun t => C / δ * Real.exp (-(δ * t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul (C / δ)
    obtain ⟨S, hS⟩ := eventually_atTop.1
      ((h2.eventually_lt_const hε).and (eventually_ge_atTop (0 : ℝ)))
    have h3 (s t : ℝ) (hs : S ≤ s) (hst : s ≤ t) (y : Y) :
        ‖iteratedFrameDeriv e w (f t) y - iteratedFrameDeriv e w (f s) y‖ < ε := by
      have hd (t : ℝ) := (hasDerivAt_iteratedFrameDeriv he hf w t y).sub_const
        (iteratedFrameDeriv e w (f s) y)
      have hB (t : ℝ) : HasDerivAt (fun t => C / δ * (Real.exp (-(δ * s)) - Real.exp (-(δ * t))))
          (C * Real.exp (-(δ * t))) t := by
        refine (((((hasDerivAt_id' t).const_mul δ).fun_neg.exp).const_sub _).const_mul
          (C / δ)).congr_deriv ?_
        field_simp
      refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
        (by simp) hB (fun t ht => hC t ((hS s hs).2.trans ht.1) y) ⟨hst, le_rfl⟩).trans_lt
          (lt_of_le_of_lt ?_ (hS s hs).1)
      have hC0 : 0 ≤ C / δ :=
        div_nonneg (by simpa using (norm_nonneg _).trans (hC 0 le_rfl y)) hδ.le
      gcongr
      exact sub_le_self _ (Real.exp_pos _).le
    refine ⟨S, fun s t hs ht y => ?_⟩
    rcases le_total s t with hst | hst
    · exact h3 s t hs hst y
    · rw [norm_sub_rev]
      exact h3 t s ht hst y
  obtain ⟨g, hg, hlim⟩ := exists_limit_of_uniformCauchySeqOn he (f := fun n : ℕ => f n)
    (fun n => hf.contMDiff _) fun K _ w => Metric.uniformCauchySeqOn_iff.2 fun ε hε => by
      obtain ⟨S, hS⟩ := h1 w ε hε
      refine ⟨⌈S⌉₊, fun m hm n hn y _ => ?_⟩
      rw [dist_eq_norm]
      exact hS n m (Nat.ceil_le.1 hn) (Nat.ceil_le.1 hm) y
  refine ⟨g, hg, fun w ε hε => ?_⟩
  obtain ⟨S, hS⟩ := h1 w (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hlim univ isCompact_univ w) (ε / 2)
    (half_pos hε)).and (eventually_ge_atTop ⌈S⌉₊)).exists
  filter_upwards [eventually_ge_atTop S] with t ht y
  have h2 := hS n t (Nat.ceil_le.1 hn') ht y
  have h3 : ‖iteratedFrameDeriv e w (f n) y - iteratedFrameDeriv e w g y‖ < ε / 2 := by
    rw [← dist_eq_norm, dist_comm]
    exact hn y (mem_univ y)
  linarith [norm_sub_le_norm_sub_add_norm_sub (iteratedFrameDeriv e w (f t) y)
    (iteratedFrameDeriv e w (f n) y) (iteratedFrameDeriv e w g y)]

/-- Phases that converge smoothly. -/
theorem tendsSmoothly_expI {l : Filter ℝ} {θ : ℝ → Y → ℝ} {θ' : Y → ℝ}
    (hθ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t)) (hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ')
    (h : TendsSmoothly e l θ θ') : TendsSmoothly e l
      (fun t y => Complex.exp (θ t y * Complex.I)) fun y => Complex.exp (θ' y * Complex.I) := by
  have hd {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (i : Fin 3) :
      frameDeriv e i (fun y => Complex.exp (f y * Complex.I)) = fun y =>
        linearPhase (frameDeriv e i f y) (Complex.exp (f y * Complex.I)) := funext fun y => by
    rw [frameDeriv_expI (hf.mdifferentiableAt (by simp)), linearPhase_apply, Complex.real_smul]
    ring
  refine (tendsSmoothly_iff_isSupClose he (fun t => contMDiff_expI (hθ t))
    (contMDiff_expI hθ')).2 fun k => ?_
  rw [tendsSmoothly_iff_isSupClose he hθ hθ'] at h
  induction k with
  | zero =>
    refine tendsto_zero_of_le_mul ENNReal.one_ne_top (h 0) (.of_forall fun t => ?_)
    rw [one_mul]
    exact iSup₂_mono fun y _ => enorm_le_iff_norm_le.2 (norm_expI_sub_le _ _)
  | succ k ih =>
    have hi (i : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he i
    have h1 (i : Fin 3) : IsSupClose e univ k l (fun t => frameDeriv e i fun y =>
        Complex.exp (θ t y * Complex.I)) fun _ => frameDeriv e i fun y =>
          Complex.exp (θ' y * Complex.I) := by
      simp only [hd (hθ _), hd hθ']
      obtain ⟨C, hC⟩ := ih.eventually_le_limit he (fun t => contMDiff_expI (hθ t))
        (contMDiff_expI hθ') isCompact_univ
      exact ((h (k + 1)).frameDeriv he hθ (fun _ => hθ') i).bilin he
        (fun t => contMDiff_frameDeriv (hi i) (hθ t)) (fun _ => contMDiff_frameDeriv (hi i) hθ')
        linearPhase (fun t => contMDiff_expI (hθ t)) (fun _ => contMDiff_expI hθ') ih
        (C := (supSize e univ k (frameDeriv e i θ')).toNNReal) (.of_forall fun _ =>
          (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ
            (contMDiff_frameDeriv (hi i) hθ')).ne).ge) hC
    have h2 := Tendsto.add ih (tendsto_finsetSum Finset.univ fun i _ => h1 i)
    simp only [Finset.sum_const_zero, add_zero] at h2
    refine h2.congr fun t => ?_
    rw [supSize_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    exact (foldr_frameDeriv_sub he (contMDiff_expI (hθ t)) (contMDiff_expI hθ') [i]).symm

set_option maxSynthPendingDepth 3 in
/-- **Gauge transformations that converge**, applied to pairs that converge. -/
theorem tendsToField_gaugeField_exp {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {l : Filter ℝ} {θ : ℝ → Y → ℝ}
    {θ' : Y → ℝ} (hθ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t)) (hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ')
    (h : TendsSmoothly e l θ θ') {z : ℝ → MonopoleFloer.Field Y} {x : MonopoleFloer.Field Y}
    (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x) (hzx : TendsToField e l z x) :
    TendsToField e l (fun t => gaugeField he u (fun y => Complex.exp (θ t y * Complex.I)) (z t))
      (gaugeField he u (fun y => Complex.exp (θ' y * Complex.I)) x) := by
  have hi (i : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he i
  constructor
  · have hc {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => -2 * frameDeriv e k f y :=
      contMDiff_pi_space.2 fun k => contMDiff_const.mul (contMDiff_frameDeriv (hi k) hf)
    have h1 (k : ℕ) (j : Fin 3) : IsSupClose e univ k l (fun t y => -2 * frameDeriv e j (θ t) y)
        fun _ y => -2 * frameDeriv e j θ' y := by
      have h2 := ((tendsSmoothly_iff_isSupClose he hθ hθ').1 h (k + 1)).frameDeriv he hθ
        (fun _ => hθ') j
      have h3 := h2.clm he (fun t => contMDiff_frameDeriv (hi j) (hθ t))
        (fun _ => contMDiff_frameDeriv (hi j) hθ') ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      simpa using h3
    have h2 := tendsSmoothly_add he (fun t => (hz t).1) (fun t => hc (hθ t)) hx.1 (hc hθ') hzx.1
      ((tendsSmoothly_iff_isSupClose he (fun t => hc (hθ t)) (hc hθ')).2 fun k =>
        isSupClose_pi he (fun t => hc (hθ t)) (fun _ => hc hθ') (h1 k))
    have h3 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : MonopoleFloer.Field Y) :
        (gaugeField he u (fun y => Complex.exp (f y * Complex.I)) x).1 =
          x.1 + fun y k => -2 * frameDeriv e k f y := by
      rw [gaugeField_exp_fst hf]
      funext y k
      simp [sub_eq_add_neg]
    simpa only [h3 (hθ _), h3 hθ'] using h2
  · obtain ⟨B, hB⟩ : ∃ B : ℂ →L[ℝ] ℍ[ℝ], ∀ c, B c = (c.re : ℍ[ℝ]) :=
      ⟨Complex.reCLM.smulRight 1, fun c => (Quaternion.coe_mul_eq_smul c.re 1).symm.trans
        (mul_one _)⟩
    obtain ⟨C, hC⟩ : ∃ C : ℍ[ℝ] →L[ℝ] ℂ →L[ℝ] ℍ[ℝ], ∀ q c, C q c = c.im • q :=
      ⟨ContinuousLinearMap.smulRightL ℝ ℂ ℍ[ℝ] Complex.imCLM, fun _ _ => rfl⟩
    have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ →L[ℝ] ℍ[ℝ]) ∞ fun y => B - C (imQ (direction he u y)) :=
      contMDiff_const.sub (C.contMDiff.comp (imQCLM.contMDiff.comp hn))
    have h1 := tendsSmoothly_clm_apply he (fun t => contMDiff_expI (hθ t)) (contMDiff_expI hθ') hA
      (tendsSmoothly_expI he hθ hθ' h)
    have hs {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun y => (B - C (imQ (direction he u y))) (Complex.exp (f y * Complex.I)) :=
      hA.clm_apply (contMDiff_expI hf)
    have h2 {f : Y → ℝ} (x : MonopoleFloer.Field Y) :
        (gaugeField he u (fun y => Complex.exp (f y * Complex.I)) x).2 =
          fun y => ContinuousLinearMap.mul ℝ ℍ[ℝ] (x.2 y)
            ((B - C (imQ (direction he u y))) (Complex.exp (f y * Complex.I))) := by
      funext y
      simp [gaugeField, spinorSMul, hB, hC]
    simp only [h2]
    refine (tendsSmoothly_iff_isSupClose he
      (fun t => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hz t).2 (hs (hθ t)))
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 (hs hθ'))).2 fun k => ?_
    have h3 := (tendsSmoothly_iff_isSupClose he (fun t => hs (hθ t)) (hs hθ')).1 h1 k
    obtain ⟨K, hK⟩ := h3.eventually_le_limit he (fun t => hs (hθ t)) (hs hθ') isCompact_univ
    exact ((tendsSmoothly_iff_isSupClose he (fun t => (hz t).2) hx.2).1 hzx.2 k).bilin he
      (fun t => (hz t).2) (fun _ => hx.2) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (fun t => hs (hθ t))
      (fun _ => hs hθ') h3 (C := (supSize e univ k x.2).toNNReal) (.of_forall fun _ =>
        (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ hx.2).ne).ge) hK

/-- The real part of a path of quaternions with imaginary limits has a primitive with limits. -/
theorem exists_phase {A : ℝ → Y → ℍ[ℝ]} {a b : Y → Fin 3 → ℝ}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hAa : HasEnd e (fun p => imQ (a p)) fun t => A (-t)) (hAb : HasEnd e (fun p => imQ (b p)) A) :
    ∃ (θ : ℝ → Y → ℝ) (θ' : Y → ℝ), IsSmoothFunctionFamily θ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' ∧
      (∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) ∧ TendsSmoothly e atBot θ 0 ∧
        TendsSmoothly e atTop θ θ' := by
  obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] →L[ℝ] ℝ, ∀ q, L q = q.re / 2 :=
    ⟨(1 / 2 : ℝ) • innerSL ℝ (1 : ℍ[ℝ]), fun q => by simp [Quaternion.inner_def, div_eq_inv_mul]⟩
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => L (A p.1 p.2) :=
    L.contMDiff.comp hA
  -- the primitive that vanishes at the time zero
  let θ (t : ℝ) (y : Y) : ℝ := t * ∫ s in (0 : ℝ)..1, L (A (t * s) y)
  have hθ : IsSmoothFunctionFamily θ := contMDiff_fst.mul (contMDiff_integral_scaled hc)
  have hθt (t : ℝ) (y : Y) : HasDerivAt (fun t => θ t y) (L (A t y)) t := by
    have h1 : Continuous fun s => L (A s y) :=
      hc.continuous.comp (continuous_id.prodMk continuous_const)
    refine (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
      (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
    simpa [θ] using intervalIntegral.smul_integral_comp_mul_left (f := fun s => L (A s y)) (a := 0)
      (b := 1) (c := t)
  -- its velocity decays
  have hbound (L : ℍ[ℝ] →L[ℝ] ℝ) (hL : ∀ b, L (imQ b) = 0) {B : ℝ → Y → ℍ[ℝ]}
      {b : Y → Fin 3 → ℝ} (hB : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B t))
      (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (h : HasEnd e (fun p => imQ (b p)) B) :
      ∃ δ > 0, ∀ w, ∃ C, ∀ t, 0 ≤ t → ∀ y,
        ‖iteratedFrameDeriv e w (fun y => L (B t y)) y‖ ≤ C * Real.exp (-(δ * t)) := by
    obtain ⟨δ, hδ, h⟩ := h.exists_iteratedFrameDeriv_le
    refine ⟨δ, hδ, fun w => ?_⟩
    obtain ⟨C, hC⟩ := h w
    refine ⟨‖L‖ * C, fun t ht y => ?_⟩
    have h1 : (fun y => L (B t y)) = fun y => L (B t y - imQ (b y)) := by
      funext y
      rw [map_sub, hL, sub_zero]
    have h2 := congrFun (FurtherProofs.PropertyP.foldr_frameDeriv_clm_apply he w L
      (f := fun y => B t y - imQ (b y)) ((hB t).sub (imQCLM.contMDiff.comp hb))) y
    rw [h1, mul_assoc]
    exact (le_of_eq_of_le (congrArg norm h2) (L.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left (hC t ht y) (norm_nonneg _))
  have hL0 (b : Fin 3 → ℝ) : L (imQ b) = 0 := by rw [hL, imQ_re, zero_div]
  have hAt := IsSmoothFunctionFamily.contMDiff hA
  obtain ⟨δ, hδ, h1⟩ := hbound L hL0 hAt hb hAb
  obtain ⟨δ', hδ', h2⟩ := hbound (-L) (fun b => by simp [hL0]) (fun t => hAt (-t)) ha hAa
  obtain ⟨g, hg, hgθ⟩ := exists_tendsSmoothly he hθ hδ (by simpa only [(hθt _ _).deriv] using h1)
  have hθt' (t : ℝ) (y : Y) : HasDerivAt (fun s => θ (-s) y) ((-L) (A (-t) y)) t := by
    simpa [Function.comp_def] using (hθt (-t) y).scomp t (hasDerivAt_neg t)
  obtain ⟨g', hg', hgθ'⟩ := exists_tendsSmoothly he (f := fun t => θ (-t))
    (hθ.comp_left contDiff_neg) hδ' (by simpa only [(hθt' _ _).deriv] using h2)
  have hneg : TendsSmoothly e atBot θ g' := fun w ε hε => by
    simpa using tendsto_neg_atBot_atTop.eventually (hgθ' w ε hε)
  -- the primitive that vanishes at the lower end
  have hsub {l : Filter ℝ} {h : Y → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
      (hl : TendsSmoothly e l θ h) : TendsSmoothly e l (fun t => θ t - g') (h - g') :=
    fun w ε hε => (hl w ε hε).mono fun t ht y => by
      simp only [iteratedFrameDeriv] at ht ⊢
      rw [foldr_frameDeriv_sub he (hθ.contMDiff t) hg', foldr_frameDeriv_sub he hh hg',
        Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
      exact ht y
  exact ⟨fun t => θ t - g', g - g', hθ.sub (hg'.comp contMDiff_snd), hg.sub hg',
    fun t y => ((hθt t y).sub_const _).deriv.trans (hL _), sub_self g' ▸ hsub hg' hneg,
      hsub hg hgθ⟩

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {A φ : ℝ → Y → ℍ[ℝ]}
  {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hAx : HasEnd e (fun p => imQ (x.1 p)) fun t => A (-t)) (hφx : HasEnd e x.2 fun t => φ (-t))
  (hAy : HasEnd e (fun p => imQ (y.1 p)) A) (hφy : HasEnd e y.2 φ)

include hu hu0 hx hy hA hφ hAx hφx hAy hφy

/-- **Solutions that converge solve an evolution equation** in temporal gauge. The perturbation may
depend on the time. -/
theorem exists_flow_of_pathError_eq_zero {w : ℝ → Y → Fin 3 → ℝ}
    (h : ∀ t p, (pathError he u w A φ t p).fst.im = 0 ∧ (pathError he u w A φ t p).snd = 0) :
    ∃ (θ : ℝ → Y → ℝ) (θ' : Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' ∧ (∀ t p, deriv (fun s => θ s p) t = (A t p).re / 2) ∧
      let z (t : ℝ) := gaugeField he u (fun p => Complex.exp (θ t p * Complex.I))
        (fun p => imPart (A t p), φ t)
      IsSmoothFamily z ∧ (∀ t, timeDeriv 1 z t = -gradient he u (fun _ => (w t, 0)) (z t)) ∧
        TendsToField e atBot z x ∧
        TendsToField e atTop z (gaugeField he u (fun p => Complex.exp (θ' p * Complex.I)) y) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨θ, θ', hθ, hθ', hθt, hbot, htop⟩ := exists_phase he hA hx.1 hy.1 hAx hAy
  have hz : IsSmoothFamily fun t => ((fun p => imPart (A t p), φ t) : MonopoleFloer.Field Y) :=
    ⟨imVecCLM.contMDiff.comp hA, hφ⟩
  have hz' := isSmoothField_slice hz
  have hlim {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {A φ : ℝ → Y → ℍ[ℝ]}
      (hA : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A t)) (hφ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ t))
      (hAx : HasEnd e (fun p => imQ (x.1 p)) A) (hφx : HasEnd e x.2 φ) :
      TendsToField e atTop (fun t => (fun p => imPart (A t p), φ t)) x := by
    refine ⟨?_, hφx.tendsSmoothly he hφ hx.2⟩
    have hxs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => imQ (x.1 p) := imQCLM.contMDiff.comp hx.1
    have h1 := tendsSmoothly_clm_apply he hA hxs (contMDiff_const (c := imVecCLM))
      (hAx.tendsSmoothly he hA hxs)
    have h2 (a : Fin 3 → ℝ) : imVecCLM (imQ a) = a := by
      funext k
      fin_cases k <;> rfl
    simp only [h2] at h1
    exact h1
  have hAt := IsSmoothFunctionFamily.contMDiff hA
  have hφt := IsSmoothFunctionFamily.contMDiff hφ
  refine ⟨θ, θ', hθ, hθ', hθt, ?_, fun t => ?_, ?_, ?_⟩
  · exact isSmoothFamily_gaugeField he hu hu0 hz (G := fun t y => Complex.exp (θ t y * Complex.I))
      (contMDiff_expI hθ) fun t y => Complex.norm_exp_ofReal_mul_I _
  · have hg : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
      simpa only [one_mul] using exp_mem_gaugeGroup (hθ.contMDiff t) 1
    rw [timeDeriv_gaugeField_exp he hu0 hθ hz, gradient_gaugeField_of_equivariant hu0 hn hg (hz' t)
      (Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])),
      orbitDirection_gaugeField hu0, sub_eq_iff_eq_add, ← turnField_neg, ← turnField_add]
    refine congrArg _ ?_
    have h1 := timeDeriv_add_gradient_add_orbitDirection (he := he) (u := u) (v := w t) (b := 0)
      (r := 1) (φ := φ) hA t
    have h2 : (orbitDirection he u (fun p => imPart (A t p), φ t) fun y =>
        -deriv (fun s => θ s y) t) =
          -orbitDirection he u (fun p => imPart (A t p), φ t) fun y => (A t y).re / 2 := by
      simp only [hθt]
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => neg_smul _ _)
      have h3 : frameDeriv e k (fun y => -((A t y).re / 2)) y =
          -frameDeriv e k (fun y => (A t y).re / 2) y := by
        change frameDeriv e k (-fun y => (A t y).re / 2) y = _
        rw [frameDeriv, mfderiv_neg]
        rfl
      exact (congrArg (-2 * ·) h3).trans (mul_neg _ _)
    have h3 : (fun y => imPart (pathCurvature he u A t y - φ t y * imQ (direction he u y) *
        star (φ t y) + (1 : ℝ) • imQ (w t y) - imQ ((0 : Y → Fin 3 → ℝ) y)),
          pathDirac he u A φ t) = (0 : MonopoleFloer.Field Y) := by
      refine Prod.ext (funext fun p => funext fun k => ?_) (funext fun p => (h t p).2)
      have h5 (q : ℍ[ℝ]) (hq : ((1 / 2 : ℝ) • q).im = 0) : imPart q k = 0 := by
        have h6 : q.im = 0 := by simpa using hq
        obtain ⟨-, h7, h8, h9⟩ := Quaternion.ext_iff.1 h6
        fin_cases k
        exacts [h7, h8, h9]
      simp only [one_smul, Pi.zero_apply, show imQ 0 = 0 from imQCLM.map_zero, sub_zero]
      exact h5 _ (h t p).1
    have h4 : perturbation (w t) 0 1 = fun _ => (w t, 0) := by
      funext x
      simp [perturbation]
    rw [h4] at h1
    rw [h2, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_right_comm, h1, h3]
  · have h1 := hlim hx (fun t => hAt (-t)) (fun t => hφt (-t)) hAx hφx
    have h2 := tendsToField_gaugeField_exp he hn hθ.contMDiff (θ' := 0) contMDiff_const hbot
      hz' hx ⟨fun w ε hε => by simpa using tendsto_neg_atBot_atTop.eventually (h1.1 w ε hε),
        fun w ε hε => by simpa using tendsto_neg_atBot_atTop.eventually (h1.2 w ε hε)⟩
    simpa [gaugeField_one] using h2
  · exact tendsToField_gaugeField_exp he hn hθ.contMDiff hθ' htop hz' hy
      (hlim hy hAt hφt hAy hφy)

/-- **Solutions that converge are trajectories** in temporal gauge if the perturbation is fixed. -/
theorem exists_isFlowLine_of_pathError_eq_zero {r : ℝ} {v b : Y → Fin 3 → ℝ}
    (h : ∀ t p, (pathError he u (fun _ z k => r * v z k - b z k) A φ t p).fst.im = 0 ∧
      (pathError he u (fun _ z k => r * v z k - b z k) A φ t p).snd = 0) :
    ∃ (θ : ℝ → Y → ℝ) (θ' : Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' ∧ (∀ t p, deriv (fun s => θ s p) t = (A t p).re / 2) ∧
      IsFlowLine he u (perturbation v b r) x
        (gaugeField he u (fun p => Complex.exp (θ' p * Complex.I)) y) fun t => gaugeField he u
          (fun p => Complex.exp (θ t p * Complex.I)) (fun p => imPart (A t p), φ t) := by
  obtain ⟨θ, θ', hθ, hθ', hθt, h1, h2, h3, h4⟩ :=
    exists_flow_of_pathError_eq_zero hu hu0 hx hy hA hφ hAx hφx hAy hφy h
  exact ⟨θ, θ', hθ, hθ', hθt, h1, h2, h3, h4⟩

end SeibergWitten.VortexSurface
