/-
A perturbation on the flat three-torus with one critical class and only constant trajectories.
-/
import Canon.Lemmas.Manifold.TorusTimeFamily
import Canon.Lemmas.MonopoleFloer.MeanPerturbation

/-!
# The flow with one critical class

The flow of `meanPerturbation u id` has one critical class, and only constant trajectories.  The
linearised flow along them is solvable.

The statements use derivatives and limits in place of the notions for trajectories.

## Main results

* `MonopoleFloer.isCriticalPoint_and_eq_of_flow`: the trajectories are constant.
* `MonopoleFloer.exists_solution_mean`: decaying solutions of the linearised flow.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace MonopoleFloer

/-- A solution of `x' = -x` that converges backwards vanishes. -/
theorem eq_zero_of_hasDerivAt_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → V}
    {x₀ : V} (hd : ∀ t, HasDerivAt x (-x t) t) (h0 : Tendsto x atBot (𝓝 x₀)) (t : ℝ) : x t = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun s => Real.exp s • x s) 0 t :=
    ((Real.hasDerivAt_exp t).fun_smul (hd t)).congr_deriv (by simp)
  have h2 (s : ℝ) : Real.exp s • x s = Real.exp t • x t :=
    is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) s t
  have h3 : Tendsto (fun s => Real.exp s • x s) atBot (𝓝 ((0 : ℝ) • x₀)) :=
    Real.tendsto_exp_atBot.smul h0
  simp only [h2, zero_smul] at h3
  exact (smul_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h3)).resolve_left
    (Real.exp_pos t).ne'

/-- The derivatives of `c G + Z` are close to those of `Z` for small `c`. -/
theorem exists_foldr_frameDeriv_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G Z : FlatTorus 3 → V} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ Z)
    (w : List (Fin 3)) : ∃ C, ∀ (c : ℝ) (x : FlatTorus 3),
      ‖w.foldr (fun i h => frameDeriv torusFrame i h) (c • G + Z) x -
        w.foldr (fun i h => frameDeriv torusFrame i h) Z x‖ ≤ |c| * C := by
  have hs {F : FlatTorus 3 → V} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ F) (w : List (Fin 3)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (w.foldr (fun i h => frameDeriv torusFrame i h) F) := by
    induction w with
    | nil => exact hF
    | cons i w ih => exact contMDiff_frameDeriv_torusFrame ih i
  have h (c : ℝ) (w : List (Fin 3)) : w.foldr (fun i h => frameDeriv torusFrame i h) (c • G + Z) =
      c • w.foldr (fun i h => frameDeriv torusFrame i h) G +
        w.foldr (fun i h => frameDeriv torusFrame i h) Z := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      funext x
      have h1 := (hs hG w).mdifferentiableAt (x := x) (by simp)
      have h2 := (hs hZ w).mdifferentiableAt (x := x) (by simp)
      rw [List.foldr_cons, ih]
      refine (frameDeriv_fun_add torusFrame i (h1.const_smul c) h2).trans ?_
      exact congrArg (· + _) (frameDeriv_clm_apply torusFrame i (c • ContinuousLinearMap.id ℝ V) h1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hs hG w).continuous.continuousOn
  refine ⟨C, fun c x => ?_⟩
  rw [h, Pi.add_apply, add_sub_cancel_right, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC x (mem_univ x)) (abs_nonneg c)

section Family

variable {η : FlatTorus 3 → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)
  {φ : ℝ → FlatTorus 3 → ℍ[ℝ]}
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × FlatTorus 3 => φ p.1 p.2)
include hη hφ

/-- The scalar products with a smooth path of spinors are smooth. -/
theorem contDiff_spinorPairing : ContDiff ℝ ∞ fun t => spinorPairing η (φ t) :=
  contDiff_integral_family (f := fun p : ℝ × FlatTorus 3 => ⟪η p.2, φ p.1 p.2⟫)
    (contDiff_inner.contMDiff.comp ((hη.comp contMDiff_snd).prodMk_space hφ))

/-- The derivative of the scalar product. -/
theorem hasDerivAt_spinorPairing {φ' : FlatTorus 3 → ℍ[ℝ]} {t : ℝ}
    (hd : ∀ y, deriv (fun s => φ s y) t = φ' y) :
    HasDerivAt (fun t => spinorPairing η (φ t)) (spinorPairing η φ') t := by
  refine (hasDerivAt_integral_family (f := fun p : ℝ × FlatTorus 3 => ⟪η p.2, φ p.1 p.2⟫)
    (contDiff_inner.contMDiff.comp ((hη.comp contMDiff_snd).prodMk_space hφ)) t).congr_deriv ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h := ((contDiff_family_time (f := fun p : ℝ × FlatTorus 3 => φ p.1 p.2) hφ
    y).differentiable (by simp) t).hasDerivAt
  rw [hd] at h
  simpa using ((hasDerivAt_const t (η y)).inner ℝ h).deriv

omit hφ in
/-- Solutions of `x' = -x + g` are orthogonal to `η` if the right-hand side is. -/
theorem spinorPairing_timeSolution {g : ℝ × FlatTorus 3 → ℍ[ℝ]}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (h0 : ∀ t, spinorPairing η (fun y => g (t, y)) = 0) (a t : ℝ) :
    spinorPairing η (timeSolution (fun t => Real.exp (-t)) a g t) = 0 := by
  have hh : ContDiff ℝ ∞ fun t => Real.exp (-t) := Real.contDiff_exp.comp contDiff_neg
  have hh0 (t : ℝ) : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  have hhd (t : ℝ) : HasDerivAt (fun t => Real.exp (-t)) (-1 * Real.exp (-t)) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by simp)
  have h1 := contMDiff_timeSolution hh hh0 a hg
  have h2 (t : ℝ) : HasDerivAt
      (fun t => spinorPairing η (timeSolution (fun t => Real.exp (-t)) a g t))
      ((-1 : ℝ) • spinorPairing η (timeSolution (fun t => Real.exp (-t)) a g t)) t := by
    refine (hasDerivAt_spinorPairing hη h1 fun y =>
      (hasDerivAt_timeSolution hh0 hh.continuous a hg.continuous (hhd t) y).deriv).congr_deriv ?_
    have h3 := spinorPairing_add hη.continuous ((contMDiff_family_slice h1 t).continuous.const_smul
      (-1 : ℝ)) (contMDiff_family_slice hg t).continuous
    rw [spinorPairing_smul, h0, add_zero] at h3
    exact h3
  have h3 := exists_eq_smul_of_hasDerivAt hh0 hhd h2
  have h4 : spinorPairing η (timeSolution (fun t => Real.exp (-t)) a g a) = 0 := by
    simp [spinorPairing, timeSolution]
  rw [h3, smul_smul, smul_eq_zero] at h4
  rw [h3, h4.resolve_left (mul_ne_zero (hh0 a) (inv_ne_zero (hh0 0))), smul_zero, smul_zero]

end Family

variable {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x} (hu : ∀ y, u y ≠ 0)
include hu

/-- The axis has norm one. -/
theorem norm_axisSpinor (y : FlatTorus 3) : ‖axisSpinor u y‖ = 1 := by
  have h := inner_mul_axisSpinor_mul hu y 1 1
  rw [one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h

variable (hs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
  (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
include hs

/-- **Paths of unit spinors** that move by the map of spinors and come from the line stay on the
line. -/
theorem offLine_eq_zero_of_flow {φ : ℝ → FlatTorus 3 → ℍ[ℝ]}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × FlatTorus 3 => φ p.1 p.2)
    (h1 : ∀ t, spinorPairing (φ t) (φ t) = 1) (hd : ∀ t y, deriv (fun s => φ s y) t =
      -(lineField u (φ t) - (1 + spinorPairing (offLine u (φ t)) (offLine u (φ t))) • φ t) y)
    {χ : FlatTorus 3 → ℍ[ℝ]} (hχ : Continuous χ) (h2 : spinorPairing χ χ = 1)
    (h0 : offLine u χ = 0) (hl : ∀ ε > 0, ∀ᶠ t in atBot, ∀ y, ‖φ t y - χ y‖ < ε) (t : ℝ) :
    offLine u (φ t) = 0 := by
  have hc (t : ℝ) : Continuous (φ t) := (contMDiff_family_slice hφ t).continuous
  set k : ℝ → ℝ := fun t => spinorPairing (offLine u (φ t)) (offLine u (φ t))
  have hk (t : ℝ) : 0 ≤ k t := integral_nonneg fun y => real_inner_self_nonneg
  have hη {η : FlatTorus 3 → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) (hn : ∀ y, ‖η y‖ = 1)
      (hL : ∀ t, spinorPairing η (lineField u (φ t)) = spinorPairing η (φ t)) :
      (∀ t, HasDerivAt (fun t => spinorPairing η (φ t)) (k t * spinorPairing η (φ t)) t) ∧
        Tendsto (fun t => spinorPairing η (φ t)) atBot (𝓝 (spinorPairing η χ)) := by
    have hcη := hη.continuous
    refine ⟨fun t => ?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    · refine (hasDerivAt_spinorPairing hη hφ (hd t)).congr_deriv ?_
      show spinorPairing η (-(lineField u (φ t) - (1 + k t) • φ t)) = _
      rw [show -(lineField u (φ t) - (1 + k t) • φ t) =
        (-1 : ℝ) • lineField u (φ t) + (1 + k t) • φ t by module, spinorPairing_add hcη
          ((continuous_lineField hu hs (hc t)).const_smul _) ((hc t).const_smul _),
        spinorPairing_smul, spinorPairing_smul, hL]
      ring
    · filter_upwards [hl (ε / 2) (half_pos hε)] with t ht
      have h3 := norm_integral_le_of_norm_le_const (μ := haar 3) (C := ε / 2)
        (f := fun y => ⟪η y, φ t y - χ y⟫) (.of_forall fun y =>
          (norm_inner_le_norm _ _).trans (by rw [hn, one_mul]; exact (ht y).le))
      simp only [inner_sub_right] at h3
      rw [integral_sub (integrable_of_continuous_torus (hcη.inner (hc t)))
        (integrable_of_continuous_torus (hcη.inner hχ)), probReal_univ, mul_one] at h3
      exact (dist_eq_norm _ _).trans_lt (h3.trans_lt (half_lt_self hε))
  obtain ⟨d1, l1⟩ := hη (η := 1) contMDiff_const (fun _ => norm_one)
    fun t => (spinorPairing_lineField hu hs (hc t)).1
  obtain ⟨d2, l2⟩ := hη (contMDiff_axisSpinor hu hs) (norm_axisSpinor hu)
    fun t => (spinorPairing_lineField hu hs (hc t)).2.1
  set a : ℝ → ℝ := fun t => spinorPairing 1 (φ t)
  set b : ℝ → ℝ := fun t => spinorPairing (axisSpinor u) (φ t)
  have hmono : Monotone fun t => a t ^ 2 + b t ^ 2 := by
    have h3 (t : ℝ) := ((d1 t).fun_pow 2).fun_add ((d2 t).fun_pow 2)
    refine monotone_of_deriv_nonneg (fun t => (h3 t).differentiableAt) fun t => ?_
    rw [(h3 t).deriv]
    have h4 := mul_nonneg (hk t) (add_nonneg (sq_nonneg (a t)) (sq_nonneg (b t)))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, a, b] at h4 ⊢
    linarith
  have h3 := hmono.le_of_tendsto ((l1.pow 2).add (l2.pow 2)) t
  have h4 := (spinorPairing_self hu hs hχ).symm.trans h2
  have h5 : k t + a t ^ 2 + b t ^ 2 = 1 := (spinorPairing_self hu hs (hc t)).symm.trans (h1 t)
  rw [h0, show spinorPairing 0 0 = 0 by simp [spinorPairing], zero_add] at h4
  exact eq_zero_of_spinorPairing_self (continuous_offLine hu hs (hc t))
    (le_antisymm (by linarith : k t ≤ 0) (hk t))

/-- **The flow with one critical class** has only constant trajectories. -/
theorem isCriticalPoint_and_eq_of_flow {γ : ℝ → BlownUp (FlatTorus 3)}
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × FlatTorus 3 => (γ p.1).form p.2)
    (hr : ContDiff ℝ ∞ fun t => (γ t).radius)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × FlatTorus 3 => (γ p.1).spinor p.2)
    (hc : ∀ t, IsConfiguration (torusFrame (d := 3)) (γ t))
    (hd : ∀ t, ((fun y k => deriv (fun s => (γ s).form y k) t, deriv (fun s => (γ s).radius) t,
      fun y => deriv (fun s => (γ s).spinor y) t) : Tangent (FlatTorus 3)) =
        -blownGradient isLocalFrameOn_torus u (meanPerturbation u id) (γ t))
    {c : BlownUp (FlatTorus 3)}
    (h : IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u id) c)
    (l1 : ∀ ε > 0, ∀ᶠ t in atBot, ∀ y, ‖(γ t).form y - c.form y‖ < ε)
    (l2 : Tendsto (fun t => (γ t).radius) atBot (𝓝 c.radius))
    (l3 : ∀ ε > 0, ∀ᶠ t in atBot, ∀ y, ‖(γ t).spinor y - c.spinor y‖ < ε) (t : ℝ) :
    IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u id) (γ t) ∧ γ t = γ 0 := by
  obtain ⟨hcc, -, -, ho⟩ := (isCriticalPoint_mean_iff hu hs).1 h
  have h1 (t : ℝ) := spinorPairing_self_of_isConfiguration (hc t)
  have hg (t : ℝ) := (hd t).trans (congrArg Neg.neg (blownGradient_mean (f := id) (c := γ t) hu hs
    (hc t).1.2 rfl))
  have h2 (t : ℝ) : offLine u (γ t).spinor = 0 := by
    refine offLine_eq_zero_of_flow hu hs (φ := fun t => (γ t).spinor) hφ h1 (fun t y => ?_)
      hcc.1.2.continuous (spinorPairing_self_of_isConfiguration hcc) ho l3 t
    have h3 := congrFun (congrArg (fun v => v.2.2) (hg t)) y
    rwa [h1] at h3
  simp only [h1, h2, show spinorPairing 0 0 = 0 by simp [spinorPairing], add_zero, one_mul] at hg
  have h3 (t : ℝ) (y : FlatTorus 3) : (γ t).form y = 0 := by
    refine eq_zero_of_hasDerivAt_neg (x₀ := c.form y) (fun t => hasDerivAt_pi.2 fun k => ?_)
      (Metric.tendsto_nhds.2 fun ε hε => (l1 ε hε).mono fun t ht =>
        (dist_eq_norm _ _).trans_lt (ht y)) t
    have h4 := hasDerivAt_pi.1 ((contDiff_family_time
      (f := fun p : ℝ × FlatTorus 3 => (γ p.1).form p.2) hb y).differentiable (by simp)
        t).hasDerivAt k
    have h5 := congrFun (congrFun (congrArg Prod.fst (hg t)) y) k
    refine h4.congr_deriv (h4.deriv.symm.trans (h5.trans ?_))
    simp
  have h4 : ∀ t, (γ t).radius = 0 := eq_zero_of_hasDerivAt_neg (fun t =>
    ((hr.differentiable (by simp) t).hasDerivAt).congr_deriv (congrArg (fun v => v.2.1) (hg t))) l2
  have h5 (t : ℝ) (y : FlatTorus 3) : (γ t).spinor y = (γ 0).spinor y := by
    refine is_const_of_deriv_eq_zero ((contDiff_family_time
      (f := fun p : ℝ × FlatTorus 3 => (γ p.1).spinor p.2) hφ y).differentiable (by simp))
      (fun t => (congrFun (congrArg (fun v => v.2.2) (hg t)) y).trans ?_) t 0
    simp [lineField, h2]
  exact ⟨(isCriticalPoint_mean_iff hu hs).2 ⟨hc t, ⟨0, rfl, funext (h3 t)⟩, h4 t, h2 t⟩,
    BlownUp.ext (funext fun y => (h3 t y).trans (h3 0 y).symm) ((h4 t).trans (h4 0).symm)
      (funext (h5 t))⟩

/-- The part of a smooth path of spinors is smooth. -/
theorem contMDiff_offLine_family {φ : ℝ → FlatTorus 3 → ℍ[ℝ]}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × FlatTorus 3 => φ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × FlatTorus 3 => offLine u (φ p.1) p.2 :=
  have hN := contMDiff_axisSpinor hu hs
  (hφ.sub ((contMDiff_family_of_contDiff (contDiff_spinorPairing (η := 1) contMDiff_const
    hφ)).smul (contMDiff_const (c := (1 : ℍ[ℝ]))))).sub ((contMDiff_family_of_contDiff
      (contDiff_spinorPairing hN hφ)).smul (hN.comp contMDiff_snd))

/-- **The linearised flow** at a critical point of the flow with one critical class is solvable for
right-hand sides with compact support in time.  The solution vanishes early, and late it is the sum
of a decaying term and of a constant phase. -/
theorem exists_solution_mean {c : BlownUp (FlatTorus 3)}
    (hc : IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u id) c)
    {w : ℝ → Tangent (FlatTorus 3)}
    (hwb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × FlatTorus 3 => (w p.1).1 p.2)
    (hwr : ContDiff ℝ ∞ fun t => (w t).2.1)
    (hwφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × FlatTorus 3 => (w p.1).2.2 p.2)
    (hw : ∀ t, IsTangent (torusFrame (d := 3)) c (w t)) {R : ℝ} (hR : ∀ t, R ≤ |t| → w t = 0) :
    ∃ (v : ℝ → Tangent (FlatTorus 3)) (G : Tangent (FlatTorus 3)) (d : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
          (fun p : ℝ × FlatTorus 3 => (v p.1).1 p.2) ∧
        ContDiff ℝ ∞ (fun t => (v t).2.1) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
          (fun p : ℝ × FlatTorus 3 => (v p.1).2.2 p.2) ∧
        (∀ t, IsTangent (torusFrame (d := 3)) c (v t)) ∧
        (∀ t, ((fun y k => deriv (fun s => (v s).1 y k) t, deriv (fun s => (v s).2.1) t,
          fun y => deriv (fun s => (v s).2.2 y) t) : Tangent (FlatTorus 3)) +
            hessian isLocalFrameOn_torus u (meanPerturbation u id) c (v t) = w t) ∧
        ((∀ t, (w t).2.1 = 0) → ∀ t, (v t).2.1 = 0) ∧ (∀ᶠ t in atBot, v t = 0) ∧
        IsSmoothField (G.1, G.2.2) ∧ ∀ᶠ t in atTop, v t = Real.exp (-t) • G +
          gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus u c fun _ => d := by
  obtain ⟨hcc, -, hr0, ho⟩ := (isCriticalPoint_mean_iff hu hs).1 hc
  have h1 := spinorPairing_self_of_isConfiguration hcc
  have hN := contMDiff_axisSpinor hu hs
  obtain ⟨⟨ha, hφ⟩, -⟩ := id hcc
  dsimp only at ha hφ
  set J : FlatTorus 3 → ℍ[ℝ] := -(c.spinor * axisSpinor u) with hJ
  have hJs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ J := by
    rw [hJ, neg_mul_axisSpinor hu ho]
    exact (contMDiff_const (c := spinorPairing (axisSpinor u) c.spinor • (1 : ℍ[ℝ]))).add
      ((-spinorPairing 1 c.spinor • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hN)
  have hJo : offLine u J = 0 := by
    rw [hJ, neg_mul_axisSpinor hu ho, offLine_eq_zero hu hs]
  set T : ℝ := max R 0
  have hzero (s : ℝ) (h : T ≤ |s|) : w s = 0 := hR s ((le_max_left R 0).trans h)
  have hT : 0 ≤ T := le_max_right R 0
  have hwc (t : ℝ) : Continuous (w t).2.2 := (contMDiff_family_slice hwφ t).continuous
  set δ : ℝ → ℝ := fun t => spinorPairing J (w t).2.2
  have hδ : ContDiff ℝ ∞ δ := contDiff_spinorPairing hJs hwφ
  have hsplit (t : ℝ) : (w t).2.2 = offLine u (w t).2.2 + δ t • J :=
    eq_offLine_add hu hs hφ.continuous ho h1 (hwc t) (by
      have h := (hw t).2
      rwa [frameVolume_torusFrame_eq_haar] at h)
  set g1 : ℝ × FlatTorus 3 → Fin 3 → ℝ := fun p => (w p.1).1 p.2
  set g2 : ℝ × FlatTorus 3 → ℝ := fun p => (w p.1).2.1
  set g3 : ℝ × FlatTorus 3 → ℍ[ℝ] := fun p => offLine u (w p.1).2.2 p.2
  have hg2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ g2 := contMDiff_family_of_contDiff hwr
  have hg3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g3 :=
    contMDiff_offLine_family hu hs (φ := fun t => (w t).2.2) hwφ
  set h : ℝ → ℝ := fun t => Real.exp (-t)
  have hh : ContDiff ℝ ∞ h := Real.contDiff_exp.comp contDiff_neg
  have hh0 (t : ℝ) : h t ≠ 0 := (Real.exp_pos _).ne'
  have hhd (t : ℝ) : HasDerivAt h (-1 * h t) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by simp [h])
  set B : ℝ → FlatTorus 3 → Fin 3 → ℝ := timeSolution h (-T) g1
  set r : ℝ → ℝ := fun t => timeSolution h (-T) g2 t 0
  set U : ℝ → FlatTorus 3 → ℍ[ℝ] := timeSolution h (-T) g3
  set D : ℝ → ℝ := fun t => timeSolution (fun _ => 1) (-T) (fun p : ℝ × FlatTorus 3 => δ p.1) t 0
  have hBs := contMDiff_timeSolution hh hh0 (-T) hwb
  have hrs : ContDiff ℝ ∞ r := contDiff_family_time (contMDiff_timeSolution hh hh0 (-T) hg2) 0
  have hUs := contMDiff_timeSolution hh hh0 (-T) hg3
  have hδf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × FlatTorus 3 => δ p.1 :=
    contMDiff_family_of_contDiff hδ
  have hDs : ContDiff ℝ ∞ D := contDiff_family_time (contMDiff_timeSolution contDiff_const
    (fun _ => one_ne_zero) (-T) hδf) 0
  have hBd (t : ℝ) (y : FlatTorus 3) :
      HasDerivAt (fun s => B s y) ((-1 : ℝ) • B t y + g1 (t, y)) t :=
    hasDerivAt_timeSolution hh0 hh.continuous (-T) hwb.continuous (hhd t) y
  have hrd (t : ℝ) : HasDerivAt r ((-1 : ℝ) • r t + g2 (t, 0)) t :=
    hasDerivAt_timeSolution hh0 hh.continuous (-T) hg2.continuous (hhd t) 0
  have hUd (t : ℝ) (y : FlatTorus 3) :
      HasDerivAt (fun s => U s y) ((-1 : ℝ) • U t y + g3 (t, y)) t :=
    hasDerivAt_timeSolution hh0 hh.continuous (-T) hg3.continuous (hhd t) y
  have hDd (t : ℝ) : HasDerivAt D (δ t) t :=
    (hasDerivAt_timeSolution (fun _ => one_ne_zero) continuous_const (-T) hδf.continuous
      ((hasDerivAt_const t (1 : ℝ)).congr_deriv (zero_mul 1).symm) 0).congr_deriv (by simp)
  have hU1 (t : ℝ) : spinorPairing 1 (U t) = 0 := spinorPairing_timeSolution (η := 1)
    contMDiff_const hg3 (fun t => (spinorPairing_offLine hu hs (hwc t)).1) (-T) t
  have hU2 (t : ℝ) : spinorPairing (axisSpinor u) (U t) = 0 := spinorPairing_timeSolution
    hN hg3 (fun t => (spinorPairing_offLine hu hs (hwc t)).2) (-T) t
  have hU (t : ℝ) : offLine u (U t) = U t := by
    rw [offLine, hU1, hU2]
    module
  have hvs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × FlatTorus 3 => (U p.1 + D p.1 • J) p.2 :=
    hUs.add ((contMDiff_family_of_contDiff hDs).smul (hJs.comp contMDiff_snd))
  have hvt (t : ℝ) : IsTangent (torusFrame (d := 3)) c (B t, r t, U t + D t • J) := by
    have hφU : spinorPairing c.spinor (U t) = 0 := by
      rw [spinorPairing_comm, spinorPairing_eq_add hu hs (contMDiff_family_slice hUs t).continuous
        hφ.continuous, ho, hU1, hU2]
      simp [spinorPairing]
    have hφJ : spinorPairing c.spinor J = 0 := by
      simp [spinorPairing, hJ, inner_self_mul_axisSpinor]
    refine ⟨⟨contMDiff_family_slice hBs t, contMDiff_family_slice hvs t⟩, ?_⟩
    rw [frameVolume_torusFrame_eq_haar]
    refine (spinorPairing_add hφ.continuous (contMDiff_family_slice hUs t).continuous
      (hJs.continuous.const_smul (D t))).trans ?_
    rw [spinorPairing_smul, hφU, hφJ, mul_zero, add_zero]
  refine ⟨fun t => (B t, r t, U t + D t • J), (fun y => (h T)⁻¹ • B T y, (h T)⁻¹ * r T,
    fun y => (h T)⁻¹ • U T y), D T, hBs, hrs, hvs, hvt, fun t => ?_, fun h0 t => ?_, ?_, ?_, ?_⟩
  · rw [hessian_mean hu hs hcc ho (hvt t) (hasFDerivAt_id _)]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · refine (congrArg₂ (· + ·) (hasDerivAt_pi.1 (hBd t y) k).deriv rfl).trans ?_
      simp [g1]
    · refine (congrArg₂ (· + ·) (hrd t).deriv rfl).trans ?_
      simp [g2]
    · refine (congrArg₂ (· + ·) ((hUd t y).fun_add ((hDd t).smul_const (J y))).deriv rfl).trans ?_
      have h2 : offLine u (U t + D t • J) = U t := by
        rw [offLine_add hu hs (contMDiff_family_slice hUs t).continuous
          (hJs.continuous.const_smul (D t)), offLine_smul, hJo, smul_zero, add_zero, hU]
      show (-1 : ℝ) • U t y + offLine u (w t).2.2 y + δ t • J y + offLine u (U t + D t • J) y = _
      rw [h2, congrFun (hsplit t) y, Pi.add_apply, Pi.smul_apply]
      module
  · exact timeSolution_eq_zero (fun s _ _ => h0 s) 0
  · filter_upwards [eventually_le_atBot (-T)] with t ht
    have hz (s : ℝ) (hs : s ∈ uIcc (-T) t) : w s = 0 := hzero s (by
      rw [uIcc_of_ge ht] at hs
      exact le_trans (by linarith [hs.2]) (neg_le_abs s))
    have e1 : B t = 0 :=
      funext fun y => timeSolution_eq_zero (fun s hs y => by simp [g1, hz s hs]) y
    have e2 : r t = 0 := timeSolution_eq_zero (fun s hs y => by simp [g2, hz s hs]) 0
    have e3 : U t = 0 := funext fun y => timeSolution_eq_zero (fun s hs y => by
      simp [g3, hz s hs, offLine, spinorPairing]) y
    have e4 : D t = 0 := timeSolution_eq_zero (fun s hs y => by
      simp [δ, hz s hs, spinorPairing]) 0
    rw [e1, e2, e3, e4, zero_smul, add_zero]
    rfl
  · exact ⟨((h T)⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      (contMDiff_family_slice hBs T), ((h T)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        (contMDiff_family_slice hUs T)⟩
  · filter_upwards [eventually_ge_atTop T] with t ht
    have hz (s : ℝ) (hs : s ∈ uIcc T t) : w s = 0 := hzero s (by
      rw [uIcc_of_le ht] at hs
      exact hs.1.trans (le_abs_self s))
    have e1 (y : FlatTorus 3) : B t y = h t • (h T)⁻¹ • B T y :=
      timeSolution_eq_smul hh0 hh.continuous hwb.continuous (fun s hs y => by simp [g1, hz s hs]) y
    have e2 : r t = h t • (h T)⁻¹ • r T :=
      timeSolution_eq_smul hh0 hh.continuous hg2.continuous (fun s hs y => by simp [g2, hz s hs]) 0
    have e3 (y : FlatTorus 3) : U t y = h t • (h T)⁻¹ • U T y :=
      timeSolution_eq_smul hh0 hh.continuous hg3.continuous (fun s hs y => by
        simp [g3, hz s hs, offLine, spinorPairing]) y
    have e4 : D t = (1 : ℝ) • (1 : ℝ)⁻¹ • D T :=
      timeSolution_eq_smul (fun _ => one_ne_zero) continuous_const hδf.continuous (fun s hs y => by
        simp [δ, hz s hs, spinorPairing]) 0
    rw [inv_one, one_smul, one_smul] at e4
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · show B t y k = h t * ((h T)⁻¹ • B T y) k + -2 * frameDeriv torusFrame k (fun _ => D T) y
      rw [e1, frameDeriv_fun_const, mul_zero, add_zero]
      rfl
    · show r t = h t * ((h T)⁻¹ * r T) + 0
      rw [e2, add_zero]
      rfl
    · show U t y + D t • J y = h t • (h T)⁻¹ • U T y + D T •
        spinorSMul (direction isLocalFrameOn_torus u y) Complex.I (c.spinor y)
      rw [e3, e4, spinorSMul_I_direction]
      rfl

end MonopoleFloer
