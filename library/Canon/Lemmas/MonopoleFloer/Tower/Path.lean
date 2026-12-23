/-
The paths over a reducible zero of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Tower.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SmoothLimits

/-!
# Paths over a flat connection

The positive multiples of norm one of a solution of the linear flow equation solve the flow equation
on the boundary of the blow-up.  At minus infinity they tend to the eigenvector with the largest
eigenvalue that occurs, and at plus infinity to the one with the smallest.

## Main results

* `MonopoleFloer.DiracBasis.tangentTimeDeriv_path`: the flow equation.
* `MonopoleFloer.DiracBasis.tendsSmoothly_flow`: the ends of the solutions of the linear equation.
* `MonopoleFloer.DiracBasis.tendsToPoint_path_atBot`,
  `MonopoleFloer.DiracBasis.tendsToPoint_path_atTop`: the limits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h in
/-- The vector field on the boundary of the blow-up over the flat connection. -/
theorem HasOneZero.blownGradient_eq (φ : Y → ℍ[ℝ]) : blownGradient he u q ⟨a, 0, φ⟩ =
    (0, 0, fun y => reducibleDirac he u q a φ y - rate he u q ⟨a, 0, φ⟩ • φ y) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (mul_zero _) ?_)
  · simp [blownGradient, BlownUp.blowDown, gradient, h.map_reducible a h.contMDiff,
      h.starCurvature_eq_zero, SeibergWitten.im_quadratic_eq_cliffordCLM]
  · simp only [blownGradient, spinorGradient_reducible]

namespace DiracBasis

variable (F : DiracBasis he u q a) {z : ℤ →₀ ℂ} (hz : z ≠ 0)
include h hz

/-- The points of the path are configurations. -/
theorem isConfiguration_path (t : ℝ) : IsConfiguration e (F.path z t) := by
  have h1 := F.integral_norm_sq_flow_pos h hz t
  have h2 := (F.isSmoothFunctionFamily_flow h z).contMDiff t
  refine ⟨⟨h.contMDiff, ((√(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))⁻¹ •
    ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h2⟩, le_rfl, ?_⟩
  simp only [path, BlownUp.spinor_mk, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul]
  rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h1.le,
    inv_mul_cancel₀ h1.ne']

/-- The path is smooth. -/
theorem isSmoothTangentPath_path : IsSmoothTangentPath (coordinates (F.path z)) := by
  have h1 := F.isSmoothFunctionFamily_flow h z
  have h2 : ContDiff ℝ ∞ fun t => ∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e :=
    IsSmoothFunctionFamily.contDiff_integral he (f := fun t y => ‖F.flow z t y‖ ^ 2)
      ((contDiff_norm_sq ℝ).contMDiff.comp h1)
  have h3 := (h2.sqrt fun t => (F.integral_norm_sq_flow_pos h hz t).ne').inv fun t =>
    (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz t)).ne'
  exact ⟨⟨h.contMDiff.comp contMDiff_snd, (h3.contMDiff.comp contMDiff_fst).smul h1⟩,
    contDiff_const⟩

/-- **The flow equation** for the spinor on the boundary of the blow-up. -/
theorem hasDerivAt_path (t : ℝ) (y : Y) : HasDerivAt (fun s => (F.path z s).spinor y)
    (-(reducibleDirac he u q a (F.path z t).spinor y -
      rate he u q (F.path z t) • (F.path z t).spinor y)) t := by
  have h1 := F.isSmoothFunctionFamily_flow h z
  set N : ℝ → ℝ := fun t => ∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e
  have hN0 : 0 < N t := F.integral_norm_sq_flow_pos h hz t
  set D := reducibleDirac he u q a (F.flow z t) with hD
  set I : ℝ := ∫ y, ⟪F.flow z t y, D y⟫ ∂frameVolume e with hI
  have h2 : HasDerivAt N (-(2 * I)) t := by
    refine (hasDerivAt_integral he (f := fun p : ℝ × Y => ‖F.flow z p.1 p.2‖ ^ 2)
      ((contDiff_norm_sq ℝ).contMDiff.comp h1) t).congr_deriv ?_
    rw [hI, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    refine ((F.hasDerivAt_flow h z t y).norm_sq.deriv).trans ?_
    rw [inner_neg_right, mul_neg]
  have h3 : reducibleDirac he u q a (F.path z t).spinor = (√(N t))⁻¹ • D :=
    reducibleDirac_smul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff (h1.contMDiff t) _
  have h4 : rate he u q (F.path z t) = (N t)⁻¹ * I := by
    have h5 (y : Y) : ⟪(F.path z t).spinor y, spinorGradient he u q (F.path z t) y⟫ =
        (N t)⁻¹ * ⟪F.flow z t y, D y⟫ := by
      have h6 : spinorGradient he u q (F.path z t) = (√(N t))⁻¹ • D :=
        spinorGradient_reducible.trans h3
      rw [h6]
      simp only [path, BlownUp.spinor_mk, Pi.smul_apply, real_inner_smul_left,
        real_inner_smul_right]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN0.le]
    simp only [rate, h5, integral_const_mul, hI]
  have h5 := ((h2.sqrt hN0.ne').fun_inv (Real.sqrt_pos.2 hN0).ne').smul
    (F.hasDerivAt_flow h z t y)
  refine h5.congr_deriv ?_
  rw [h3, h4, ← hD, Real.sq_sqrt hN0.le]
  simp only [path, BlownUp.spinor_mk, Pi.smul_apply, smul_smul]
  have h6 : -(-(2 * I) / (2 * √(N t))) / N t = (N t)⁻¹ * I * (√(N t))⁻¹ := by
    field_simp
  rw [h6]
  module

/-- **The flow equation** on the boundary of the blow-up. -/
theorem tangentTimeDeriv_path (t : ℝ) :
    tangentTimeDeriv (coordinates (F.path z)) t = -blownGradient he u q (F.path z t) := by
  refine Eq.trans ?_ (congrArg Neg.neg (h.blownGradient_eq _)).symm
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact (deriv_const t _).trans neg_zero.symm
  · exact (deriv_const t _).trans neg_zero.symm
  · exact (F.hasDerivAt_path h hz t y).deriv

omit hz

section Limits

variable {l : Filter ℝ} {n : ℤ} (hl : ∀ k ∈ z.support, k ≠ n →
  Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0))

include hl

/-- **The end of a solution** of the linear flow equation, where one of the exponential factors
dominates. -/
theorem tendsSmoothly_flow :
    TendsSmoothly e l (fun t => Real.exp (F.value n * t) • F.flow z t) (F.line n (z n)) := by
  have hs (k : ℤ) (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c • F.line k (z k)) :=
    (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (F.contMDiff_line h k (z k))
  let r (k : ℤ) (t : ℝ) : ℝ := Real.exp (-((F.value k - F.value n) * t))
  have key (s : Finset ℤ) (hsz : s ⊆ z.support) :
      (∀ c : ℤ → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ k ∈ s, c k • F.line k (z k))) ∧
        TendsSmoothly e l (fun t => ∑ k ∈ s, r k t • F.line k (z k))
          (∑ k ∈ s, (if k = n then (1 : ℝ) else 0) • F.line k (z k)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => contMDiff_const, fun w ε hε => .of_forall fun t x => by simpa using hε⟩
    | insert k s hk ih =>
      obtain ⟨h1, h2⟩ := ih fun i hi => hsz (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert hk]
      refine ⟨fun c => (hs k _).add (h1 c), tendsSmoothly_add he (fun t => hs k _) (fun t => h1 _)
        (hs k _) (h1 _) (tendsSmoothly_smul he (fun _ => F.contMDiff_line h k (z k))
          (F.contMDiff_line h k (z k)) ?_ fun w ε hε => .of_forall fun t x => by simpa using hε) h2⟩
      split_ifs with hkn
      · exact tendsto_const_nhds.congr fun t => by simp [r, hkn]
      · exact hl k (hsz (Finset.mem_insert_self _ _)) hkn
  have h1 := (key z.support subset_rfl).2
  have h2 : ∑ k ∈ z.support, (if k = n then (1 : ℝ) else 0) • F.line k (z k) = F.line n (z n) := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [Finsupp.notMem_support_iff.1 hn, F.line_eq]
      simp
  have h3 (t : ℝ) : ∑ k ∈ z.support, r k t • F.line k (z k) =
      Real.exp (F.value n * t) • F.flow z t := by
    rw [F.flow_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← Real.exp_add]
    change Real.exp (-((F.value k - F.value n) * t)) • F.line k (z k) = _
    congr 2
    ring
  simpa only [h2, h3] using h1

variable [l.IsCountablyGenerated]

/-- **The norm of a solution at its end**, where one of the exponential factors dominates. -/
theorem tendsto_norm_flow :
    Tendsto (fun t => Real.exp (F.value n * t) * √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e)) l
      (𝓝 ‖z n‖) := by
  have hs (t : ℝ) : Continuous (Real.exp (F.value n * t) • F.flow z t) :=
    ((F.isSmoothFunctionFamily_flow h z).contMDiff t).continuous.const_smul _
  have h1 := (tendsto_integral_inner he hs hs (F.contMDiff_line h n (z n)).continuous
    (F.contMDiff_line h n (z n)).continuous (F.tendsSmoothly_flow h hl)
      (F.tendsSmoothly_flow h hl)).sqrt
  rw [F.integral_inner_line h, if_pos rfl, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr fun t => ?_
  simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg
    (Real.exp_pos _).le]

/-- Where one of the exponential factors dominates, the path tends to the unit eigenvector with this
factor. -/
theorem tendsToPoint_path (hn : z n ≠ 0) :
    TendsToPoint e l (F.path z) ⟨a, 0, F.line n (‖z n‖⁻¹ • z n)⟩ := by
  have hs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Real.exp (F.value n * t) • F.flow z t) :=
    (Real.exp (F.value n * t) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      ((F.isSmoothFunctionFamily_flow h z).contMDiff t)
  have h1 := tendsSmoothly_smul he hs (F.contMDiff_line h n (z n))
    ((F.tendsto_norm_flow h hl).inv₀ (norm_ne_zero_iff.2 hn)) (F.tendsSmoothly_flow h hl)
  have h2 : TendsSmoothly e l (fun _ => a) a := fun w ε hε =>
    .of_forall fun t x => by simpa using hε
  refine ⟨h2, tendsto_const_nhds, ?_⟩
  rw [BlownUp.spinor_mk, F.line_smul]
  refine (funext fun t => ?_ : (fun t => (F.path z t).spinor) = _) ▸ h1
  rw [smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (Real.exp_pos _).ne']
  rfl

end Limits

omit [T2Space Y] [CompactSpace Y] h in
/-- At minus infinity the largest eigenvalue dominates. -/
theorem tendsto_exp_atBot {n : ℤ} (hn : ∀ k ∈ z.support, k ≤ n) (k : ℤ) (hk : k ∈ z.support)
    (hkn : k ≠ n) : Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) atBot (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atBot_of_neg
    (sub_neg.2 (F.strictMono_value ((hn k hk).lt_of_ne hkn))))

omit [T2Space Y] [CompactSpace Y] h in
/-- At plus infinity the smallest eigenvalue dominates. -/
theorem tendsto_exp_atTop {n : ℤ} (hn : ∀ k ∈ z.support, n ≤ k) (k : ℤ) (hk : k ∈ z.support)
    (hkn : k ≠ n) : Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
    (sub_pos.2 (F.strictMono_value ((hn k hk).lt_of_ne' hkn))))

/-- **The limit at minus infinity** is the eigenvector with the largest eigenvalue. -/
theorem tendsToPoint_path_atBot (hz : z.support.Nonempty) : TendsToPoint e atBot (F.path z)
    ⟨a, 0, F.line (z.support.max' hz) (‖z (z.support.max' hz)‖⁻¹ • z (z.support.max' hz))⟩ :=
  F.tendsToPoint_path h (F.tendsto_exp_atBot z.support.le_max')
    (Finsupp.mem_support_iff.1 (z.support.max'_mem hz))

/-- **The limit at plus infinity** is the eigenvector with the smallest eigenvalue. -/
theorem tendsToPoint_path_atTop (hz : z.support.Nonempty) : TendsToPoint e atTop (F.path z)
    ⟨a, 0, F.line (z.support.min' hz) (‖z (z.support.min' hz)‖⁻¹ • z (z.support.min' hz))⟩ :=
  F.tendsToPoint_path h (F.tendsto_exp_atTop fun k hk => z.support.min'_le k hk)
    (Finsupp.mem_support_iff.1 (z.support.min'_mem hz))

end DiracBasis

end MonopoleFloer
