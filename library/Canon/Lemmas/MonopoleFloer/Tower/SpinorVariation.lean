/-
Variations of the paths over a reducible zero of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Tower.Path

/-!
# Variations of the spinors over a flat connection

A second solution of the linear flow equation gives a variation of the path of unit spinors over the
first one: its part orthogonal to the spinors, divided by the norm of the first solution.  It solves
the linearised flow equation.  If no eigenvector outside the range of the first solution occurs, it
tends at both ends to multiples of the spinors by imaginary numbers.

## Main definition

* `MonopoleFloer.DiracBasis.variation F z x`: the variation.

## Main results

* `MonopoleFloer.DiracBasis.hasDerivAt_variation`: the linearised flow equation.
* `MonopoleFloer.DiracBasis.tendsSmoothly_variation`: the ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- The derivative of the scalar product of two smooth paths of spinors. -/
theorem hasDerivAt_integral_inner {ξ ζ : ℝ → Y → ℍ[ℝ]} (hξ : IsSmoothFunctionFamily ξ)
    (hζ : IsSmoothFunctionFamily ζ) {ξ' ζ' : Y → ℍ[ℝ]} {t : ℝ}
    (hξ' : ∀ y, HasDerivAt (fun s => ξ s y) (ξ' y) t)
    (hζ' : ∀ y, HasDerivAt (fun s => ζ s y) (ζ' y) t) :
    HasDerivAt (fun t => ∫ y, ⟪ξ t y, ζ t y⟫ ∂frameVolume e)
      (∫ y, ⟪ξ t y, ζ' y⟫ ∂frameVolume e + ∫ y, ⟪ξ' y, ζ t y⟫ ∂frameVolume e) t := by
  obtain rfl : (fun y => deriv (fun s => ξ s y) t) = ξ' := funext fun y => (hξ' y).deriv
  obtain rfl : (fun y => deriv (fun s => ζ s y) t) = ζ' := funext fun y => (hζ' y).deriv
  refine (hasDerivAt_integral he (f := fun p : ℝ × Y => ⟪ξ p.1 p.2, ζ p.1 p.2⟫)
    ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp (hξ.prodMk_space hζ))
      t).congr_deriv ?_
  rw [← integral_add (integrable_frameVolume he ((hξ.contMDiff t).continuous.inner
    (hζ.deriv.contMDiff t).continuous)) (integrable_frameVolume he
      ((hξ.deriv.contMDiff t).continuous.inner (hζ.contMDiff t).continuous))]
  exact integral_congr_ae (ae_of_all _ fun y => ((hξ' y).inner ℝ (hζ' y)).deriv)

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

namespace DiracBasis

variable (F : DiracBasis he u q a)

omit [CompactSpace Y] in
/-- The solutions of the linear flow equation are additive in their coefficients. -/
theorem flow_add (x z : ℤ →₀ ℂ) (t : ℝ) : F.flow (x + z) t = F.flow x t + F.flow z t := by
  funext y
  refine Finsupp.sum_add_index' (fun n => by simp [spinorSMul]) fun n w w' => ?_
  rw [← smul_add, spinorSMul_re_add_im, spinorSMul_re_add_im _ w, spinorSMul_re_add_im _ w',
    Complex.add_re, Complex.add_im]
  module

omit [CompactSpace Y] in
/-- The solutions of the linear flow equation are homogeneous in their coefficients. -/
theorem flow_smul (r : ℝ) (x : ℤ →₀ ℂ) (t : ℝ) : F.flow (r • x) t = r • F.flow x t := by
  funext y
  change _ = r • ∑ n ∈ x.support, Real.exp (-(F.value n * t)) •
    spinorSMul (direction he u y) (x n) (F.vector n y)
  rw [Finset.smul_sum]
  refine (Finsupp.sum_smul_index' (fun n => by simp [spinorSMul])).trans
    (Finset.sum_congr rfl fun n _ => ?_)
  beta_reduce
  rw [spinorSMul_re_add_im, spinorSMul_re_add_im _ (x n), Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  module

variable [T2Space Y] (h : HasOneZero he u q a)

/-- The variation of the path of unit spinors over the solution with the coefficients `z` by the
solution with the coefficients `x`: its part orthogonal to the spinors, divided by the norm. -/
def variation (z : ℤ →₀ ℂ) (t : ℝ) : (ℤ →₀ ℂ) →ₗ[ℝ] Y → ℍ[ℝ] where
  toFun x := (√(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))⁻¹ • (F.flow x t -
    (∫ y, ⟪(F.path z t).spinor y, F.flow x t y⟫ ∂frameVolume e) • (F.path z t).spinor)
  map_add' x x' := by
    have hφ : Continuous (F.path z t).spinor :=
      ((F.isSmoothFunctionFamily_flow h z).contMDiff t).continuous.const_smul _
    have hi (x : ℤ →₀ ℂ) : Integrable (fun y => ⟪(F.path z t).spinor y, F.flow x t y⟫)
        (frameVolume e) := integrable_frameVolume he
      (hφ.inner ((F.isSmoothFunctionFamily_flow h x).contMDiff t).continuous)
    simp only [F.flow_add, Pi.add_apply, inner_add_right]
    rw [integral_add (hi x) (hi x')]
    module
  map_smul' r x := by
    simp only [F.flow_smul, Pi.smul_apply, real_inner_smul_right, integral_const_mul,
      RingHom.id_apply]
    module

/-- The variation in terms of the second solution. -/
theorem variation_apply (z x : ℤ →₀ ℂ) (t : ℝ) : F.variation h z t x =
    (√(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))⁻¹ • (F.flow x t -
      (∫ y, ⟪(F.path z t).spinor y, F.flow x t y⟫ ∂frameVolume e) • (F.path z t).spinor) :=
  rfl

variable {z : ℤ →₀ ℂ} (hz : z ≠ 0) (x : ℤ →₀ ℂ)

include hz

/-- The variation is orthogonal to the spinors. -/
theorem integral_inner_variation (t : ℝ) :
    ∫ y, ⟪(F.path z t).spinor y, F.variation h z t x y⟫ ∂frameVolume e = 0 := by
  have hc := F.isConfiguration_path h hz t
  have hx := ((F.isSmoothFunctionFamily_flow h x).contMDiff t).continuous
  have hφ : Continuous (F.path z t).spinor := hc.1.2.continuous
  have i1 : Integrable (fun y => ⟪(F.path z t).spinor y, F.flow x t y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner hx)
  have i2 : Integrable (fun y => ‖(F.path z t).spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hφ.norm.pow 2)
  simp only [variation_apply, Pi.smul_apply, Pi.sub_apply, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, integral_const_mul]
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, hc.2.2, mul_one, sub_self, mul_zero]

omit [CompactSpace Y] [T2Space Y] h hz in
/-- The rate of the path of unit spinors. -/
theorem rate_path (t : ℝ) : rate he u q (F.path z t) =
    ∫ y, ⟪(F.path z t).spinor y, reducibleDirac he u q a (F.path z t).spinor y⟫ ∂frameVolume e :=
  congrArg (fun φ : Y → ℍ[ℝ] => ∫ y, ⟪(F.path z t).spinor y, φ y⟫ ∂frameVolume e)
    spinorGradient_reducible

include h

/-- The derivative of the norm of a solution of the linear flow equation. -/
theorem hasDerivAt_norm_flow (t : ℝ) :
    HasDerivAt (fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))
      (-(rate he u q (F.path z t) * √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))) t := by
  have h0 (t : ℝ) := F.integral_norm_sq_flow_pos h hz t
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz).1.2
  have hs := F.isSmoothFunctionFamily_flow h z
  set N : ℝ → ℝ := fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  have hN0 (t : ℝ) : N t ≠ 0 := (Real.sqrt_pos.2 (h0 t)).ne'
  have h1 (t : ℝ) : F.flow z t = N t • (F.path z t).spinor := (smul_inv_smul₀ (hN0 t) _).symm
  have h2 (t : ℝ) : ∫ y, ⟪(F.path z t).spinor y, F.flow z t y⟫ ∂frameVolume e = N t := by
    have h3 := (F.isConfiguration_path h hz t).2.2
    simp only [h1 t, Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      integral_const_mul, h3, mul_one]
  have h3 := hasDerivAt_integral_inner he hφ hs (F.hasDerivAt_path h hz t) (F.hasDerivAt_flow h z t)
  simp only [h2] at h3
  refine h3.congr_deriv ?_
  set φ : Y → ℍ[ℝ] := (F.path z t).spinor
  set D : Y → ℍ[ℝ] := reducibleDirac he u q a φ with hD
  have hφt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hφ.contMDiff t
  have hDs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ D :=
    contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hφt
  have i1 : Integrable (fun y => ⟪φ y, D y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφt.continuous.inner hDs.continuous)
  have i2 : Integrable (fun y => ‖φ y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hφt.continuous.norm.pow 2)
  have h4 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1 := (F.isConfiguration_path h hz t).2.2
  have h5 : rate he u q (F.path z t) = ∫ y, ⟪φ y, D y⟫ ∂frameVolume e := F.rate_path t
  have h6 : reducibleDirac he u q a (F.flow z t) = N t • D := by
    rw [h1 t, reducibleDirac_smul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hφt]
  have h7 (y : Y) : ⟪-(D y - rate he u q (F.path z t) • φ y), F.flow z t y⟫ =
      N t * (rate he u q (F.path z t) * ‖φ y‖ ^ 2 - ⟪φ y, D y⟫) := by
    rw [congrFun (h1 t) y, Pi.smul_apply, real_inner_smul_right, inner_neg_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm, neg_sub]
  simp only [h6, h7, Pi.smul_apply, real_inner_smul_right, inner_neg_right, integral_neg,
    integral_const_mul]
  rw [integral_sub (i2.const_mul _) i1, integral_const_mul, h4, ← h5]
  ring

/-- The norm of a solution of the linear flow equation is smooth. -/
theorem contDiff_norm_flow : ContDiff ℝ ∞ fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) :=
  (IsSmoothFunctionFamily.contDiff_integral he (f := fun t y => ‖F.flow z t y‖ ^ 2)
    ((contDiff_norm_sq ℝ).contMDiff.comp (F.isSmoothFunctionFamily_flow h z))).sqrt fun t =>
      (F.integral_norm_sq_flow_pos h hz t).ne'

/-- The variation is smooth. -/
theorem isSmoothFunctionFamily_variation :
    IsSmoothFunctionFamily fun t => F.variation h z t x := by
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz).1.2
  have hx := F.isSmoothFunctionFamily_flow h x
  have h2 := (F.contDiff_norm_flow h hz).inv fun t =>
    (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz t)).ne'
  have h3 : ContDiff ℝ ∞ fun t => ∫ y, ⟪(F.path z t).spinor y, F.flow x t y⟫ ∂frameVolume e :=
    IsSmoothFunctionFamily.contDiff_integral he
      ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp (hφ.prodMk_space hx))
  exact (h2.contMDiff.comp contMDiff_fst).smul
    (ContMDiff.sub hx ((h3.contMDiff.comp contMDiff_fst).smul hφ))

/-- **The linearised flow equation** for the variation. -/
theorem hasDerivAt_variation (t : ℝ) (y : Y) : HasDerivAt (fun s => F.variation h z s x y)
    (-(reducibleDirac he u q a (F.variation h z t x) y -
      rate he u q (F.path z t) • F.variation h z t x y -
        (2 * ∫ y, ⟪reducibleDirac he u q a (F.path z t).spinor y, F.variation h z t x y⟫
          ∂frameVolume e) • (F.path z t).spinor y)) t := by
  have hφs : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz).1.2
  have hxs := F.isSmoothFunctionFamily_flow h x
  have h0 : √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) ≠ 0 :=
    (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz t)).ne'
  have h1 := hasDerivAt_integral_inner he hφs hxs (F.hasDerivAt_path h hz t)
    (F.hasDerivAt_flow h x t)
  have h2 := ((F.hasDerivAt_norm_flow h hz t).fun_inv h0).smul ((F.hasDerivAt_flow h x t y).sub
    (h1.smul (F.hasDerivAt_path h hz t y)))
  refine h2.congr_deriv ?_
  set N := √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  set φ : Y → ℍ[ℝ] := (F.path z t).spinor with hφ
  set ξ : Y → ℍ[ℝ] := F.flow x t with hξ
  have hφt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hφs.contMDiff t
  have hξt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ := hxs.contMDiff t
  have hsmul (r : ℝ) {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • ψ) := (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ
  have hD {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hψ
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  set c := ∫ y, ⟪φ y, ξ y⟫ ∂frameVolume e with hc
  have h3 : F.variation h z t x = N⁻¹ • (ξ + (-c) • φ) := by
    rw [variation_apply, neg_smul, ← sub_eq_add_neg]
  have h4 : reducibleDirac he u q a (F.variation h z t x) =
      N⁻¹ • (reducibleDirac he u q a ξ + (-c) • reducibleDirac he u q a φ) := by
    rw [h3, reducibleDirac_smul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
      (hξt.add (hsmul _ hφt)), reducibleDirac_add h.contMDiff_field h.field_ne_zero h.isTame
        h.contMDiff hξt (hsmul _ hφt), reducibleDirac_smul h.contMDiff_field h.field_ne_zero
          h.isTame h.contMDiff hφt]
  have h5 := integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
    hφt hξt
  have h6 : rate he u q (F.path z t) = ∫ y, ⟪φ y, reducibleDirac he u q a φ y⟫ ∂frameVolume e :=
    F.rate_path t
  set Λ := rate he u q (F.path z t)
  set P := ∫ y, ⟪reducibleDirac he u q a φ y, ξ y⟫ ∂frameVolume e with hP
  have e1 : ∫ y, ⟪φ y, -reducibleDirac he u q a ξ y⟫ ∂frameVolume e = -P := by
    simp only [inner_neg_right, integral_neg, ← h5]
  have e2 : ∫ y, ⟪-(reducibleDirac he u q a φ y - Λ • φ y), ξ y⟫ ∂frameVolume e = -P + Λ * c := by
    simp only [inner_neg_left, inner_sub_left, real_inner_smul_left, integral_neg]
    rw [integral_sub (hint (hD hφt) hξt) ((hint hφt hξt).const_mul _), integral_const_mul]
    ring
  have e3 : ∫ y, ⟪reducibleDirac he u q a φ y, F.variation h z t x y⟫ ∂frameVolume e =
      N⁻¹ * (P - c * Λ) := by
    simp only [h3, Pi.smul_apply, Pi.add_apply, real_inner_smul_right, inner_add_right,
      integral_const_mul, real_inner_comm (φ _) (reducibleDirac he u q a φ _)]
    rw [integral_add (hint (hD hφt) hξt) ((hint hφt (hD hφt)).const_mul _), integral_const_mul,
      ← h6]
    ring
  rw [e1, e2, e3, h4, h3]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply', ← hφ, ← hξ, ← hc]
  match_scalars <;> field_simp
  ring

omit hz in
/-- The complex multiples of a multiple of an eigenvector. -/
theorem spinorSMul_line (n : ℤ) (w w' : ℂ) (y : Y) :
    spinorSMul (direction he u y) w (F.line n w' y) = F.line n (w' * w) y :=
  SeibergWitten.spinorSMul_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)) _ _ _

omit hz in
/-- **The end of the variation**, where one eigenvector dominates: a multiple of the limit of the
path by an imaginary number. -/
theorem tendsSmoothly_variation {l : Filter ℝ} [l.IsCountablyGenerated] {n : ℤ} (hn : z n ≠ 0)
    (hl : ∀ k ∈ z.support, k ≠ n →
      Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0))
    (hl' : ∀ k ∈ x.support, k ≠ n →
      Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0)) :
    TendsSmoothly e l (fun t => F.variation h z t x) fun y => (x n / z n).im •
      spinorSMul (direction he u y) Complex.I (F.line n (‖z n‖⁻¹ • z n) y) := by
  have hz : z ≠ 0 := fun h0 => hn (by rw [h0, Finsupp.zero_apply])
  have hφs : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz).1.2
  have hsmul (r : ℝ) {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • ψ) := (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ
  have hxt (t : ℝ) := (F.isSmoothFunctionFamily_flow h x).contMDiff t
  have h1 : TendsSmoothly e l (fun t => (F.path z t).spinor) (F.line n (‖z n‖⁻¹ • z n)) :=
    (F.tendsToPoint_path h hl hn).2.2
  set N : ℝ → ℝ := fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  have h2 : TendsSmoothly e l (fun t => (N t)⁻¹ • F.flow x t) (F.line n (‖z n‖⁻¹ • x n)) := by
    have h3 := tendsSmoothly_smul he (fun t => hsmul _ (hxt t)) (F.contMDiff_line h n (x n))
      ((F.tendsto_norm_flow h hl).inv₀ (norm_ne_zero_iff.2 hn)) (F.tendsSmoothly_flow h hl')
    rw [F.line_smul]
    refine (funext fun t => ?_ : (fun t => (N t)⁻¹ • F.flow x t) = _) ▸ h3
    rw [smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (Real.exp_pos _).ne']
  have h3 := tendsto_integral_inner he (fun t => (hφs.contMDiff t).continuous)
    (fun t => (hsmul _ (hxt t)).continuous) (F.contMDiff_line h n _).continuous
      (F.contMDiff_line h n _).continuous h1 h2
  rw [F.integral_inner_line h, if_pos rfl] at h3
  have h4 := tendsSmoothly_add he (fun t => hsmul (N t)⁻¹ (hxt t))
    (fun t => hsmul _ (hφs.contMDiff t)) (F.contMDiff_line h n _)
      (hsmul _ (F.contMDiff_line h n _)) h2
        (tendsSmoothly_smul he hφs.contMDiff (F.contMDiff_line h n _) h3.neg h1)
  convert h4 using 1
  · funext t
    simp only [variation_apply, Pi.smul_apply, real_inner_smul_right, integral_const_mul]
    module
  · funext y
    have h5 : ‖z n‖⁻¹ • x n = ‖z n‖⁻¹ • z n * (x n / z n) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ hn]
    have h6 : (conj (‖z n‖⁻¹ • z n) * (‖z n‖⁻¹ • z n * (x n / z n))).re = (x n / z n).re := by
      have h7 : ‖‖z n‖⁻¹ • z n‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)]
      rw [← mul_assoc, Complex.conj_mul', h7]
      simp
    rw [h5, h6, Pi.add_apply, Pi.smul_apply, ← F.spinorSMul_line h,
      spinorSMul_re_add_im _ (x n / z n)]
    module

omit hz in
/-- Complex multiples of the solutions of the linear flow equation. -/
theorem flow_complex_smul (w : ℂ) (t : ℝ) (y : Y) :
    F.flow (w • x) t y = spinorSMul (direction he u y) w (F.flow x t y) := by
  refine (Finsupp.sum_smul_index' fun n => by simp [spinorSMul]).trans ?_
  rw [flow, Finsupp.sum, Finsupp.sum, spinorSMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul, mul_comm w, smul_mul_assoc]
  exact congrArg _ (F.spinorSMul_line h n w (x n) y).symm

omit hz in
/-- The coefficients of a solution of the linear flow equation are unique. -/
theorem flow_injective (t : ℝ) : Function.Injective fun x => F.flow x t := fun x x' hx => by
  refine Finsupp.ext fun n => ?_
  have h1 (w : ℂ) : (conj w * x n).re = (conj w * x' n).re := by
    have h2 := F.integral_inner_line_flow h n w x t
    rw [show F.flow x t = F.flow x' t from hx, F.integral_inner_line_flow h] at h2
    exact (mul_left_cancel₀ (Real.exp_pos _).ne' h2).symm
  exact Complex.ext (by simpa using h1 1) (by simpa using h1 Complex.I)

/-- The solution in terms of the path of unit spinors. -/
theorem flow_eq_smul_path (t : ℝ) :
    F.flow z t = √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) • (F.path z t).spinor :=
  (smul_inv_smul₀ (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz t)).ne' _).symm

/-- The variation of a path by a multiple of its own solution turns the phase. -/
theorem variation_smul_self (w : ℂ) (t : ℝ) : F.variation h z t (w • z) = fun y =>
    w.im • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y) := by
  have h0 : √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) ≠ 0 :=
    (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz t)).ne'
  have h1 : F.flow (w • z) t = √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) • fun y =>
      spinorSMul (direction he u y) w ((F.path z t).spinor y) := by
    funext y
    rw [F.flow_complex_smul h, congrFun (F.flow_eq_smul_path h hz t) y, Pi.smul_apply,
      SeibergWitten.spinorSMul_smul]
    rfl
  set N := √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e)
  have h2 (y : Y) : ⟪(F.path z t).spinor y, F.flow (w • z) t y⟫ =
      N * w.re * ‖(F.path z t).spinor y‖ ^ 2 := by
    rw [h1, Pi.smul_apply, spinorSMul_re_add_im, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_spinorSMul_I, real_inner_self_eq_norm_sq]
    ring
  have h3 : ∫ y, ‖(F.path z t).spinor y‖ ^ 2 ∂frameVolume e = 1 :=
    (F.isConfiguration_path h hz t).2.2
  have h4 : F.variation h z t (w • z) = N⁻¹ • (F.flow (w • z) t - (N * w.re) •
      (F.path z t).spinor) := by
    rw [variation_apply]
    simp only [h2, integral_const_mul, h3, mul_one, N]
  rw [h4, h1]
  funext y
  simp only [Pi.smul_apply, Pi.sub_apply]
  rw [spinorSMul_re_add_im _ w]
  match_scalars <;> field_simp
  ring

/-- A variation that turns the phase comes from a multiple of the solution itself. -/
theorem exists_eq_smul {t r : ℝ} (hr : F.variation h z t x = fun y =>
    r • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y)) : ∃ w : ℂ, x = w • z := by
  have h0 : √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) ≠ 0 :=
    (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz t)).ne'
  rw [variation_apply] at hr
  set N := √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  set c := ∫ y, ⟪(F.path z t).spinor y, F.flow x t y⟫ ∂frameVolume e
  refine ⟨⟨c / N, r⟩, F.flow_injective h t (funext fun y => ?_)⟩
  have h1 := congrFun hr y
  rw [Pi.smul_apply, Pi.sub_apply, inv_smul_eq_iff₀ h0, sub_eq_iff_eq_add, Pi.smul_apply] at h1
  have h2 : F.flow z t y = N • (F.path z t).spinor y := congrFun (F.flow_eq_smul_path h hz t) y
  beta_reduce
  rw [F.flow_complex_smul h, h2, h1, SeibergWitten.spinorSMul_smul,
    spinorSMul_re_add_im _ ⟨c / N, r⟩]
  match_scalars <;> field_simp

end DiracBasis

end MonopoleFloer
