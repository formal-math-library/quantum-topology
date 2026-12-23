/-
Derivatives of functions along complex lines on an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Field

/-!
# Derivatives along complex lines

Let `s` be the slope of a complex line at every point of an end of `ℂ × ℂ`. The derivatives of a
function along these lines are bounded, in mean square, by the equation of Cauchy and Riemann along
them, if the lines are nearly integrable.

## Main definitions

* `SeibergWitten.VortexEnd.alongDeriv`, `SeibergWitten.VortexEnd.fibreDeriv`: the derivatives along
  the lines and along the fibres.
* `SeibergWitten.VortexEnd.alongDensity`, `SeibergWitten.VortexEnd.slowDensity`: squares of
  derivatives.

## Main result

* `SeibergWitten.VortexEnd.HasEndSupport.integral_alongDensity_le`: the inequality.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {f s : ℂ × ℂ → ℂ}

/-- Functions with support in the end vanish near all other points. -/
theorem HasEndSupport.eventuallyEq {V : Type*} [NormedAddCommGroup V] {f : ℂ × ℂ → V} {p : ℂ × ℂ}
    (h : HasEndSupport S f) (hp : ¬S < p.1.re) : f =ᶠ[𝓝 p] 0 := by
  obtain ⟨S₁, R, hS, h0⟩ := h
  filter_upwards [(continuous_re.comp continuous_fst).continuousAt.eventually_lt_const
    ((not_lt.1 hp).trans_lt hS)] with q hq using h0 q (.inl (le_of_lt hq))

/-- Functions with support in the end are continuous if they are continuous there. -/
theorem HasEndSupport.continuous {V : Type*} [NormedAddCommGroup V] {f : ℂ × ℂ → V}
    (h : HasEndSupport S f) (hf : ContinuousOn f {p | S < p.1.re}) : Continuous f :=
  continuous_iff_continuousAt.2 fun p => by
    by_cases hp : S < p.1.re
    · exact hf.continuousAt ((isOpen_end S).mem_nhds hp)
    · exact (continuousAt_const (y := (0 : V))).congr (h.eventuallyEq hp).symm

/-- The integral of a derivative along the fibres vanishes. -/
theorem HasEndSupport.integral_fderiv_fiber (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ∫ p in period τ, fderiv ℝ f p (0, v) = 0 := by
  have hc : Continuous fun p => fderiv ℝ f p (0, v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [((h.fderiv_apply (0, v)).setIntegral_period hc).1]
  have h1 (b : ℂ) : ∫ z, fderiv ℝ f (b, z) (0, v) = 0 := by
    have h2 (z : ℂ) : fderiv ℝ f (b, z) (0, v) = 1 * fderiv ℝ (fun z => f (b, z)) z v := by
      rw [one_mul, fderiv_fiber (x := fun b z => f (b, z)) (hf.differentiable (by simp) (b, z))]
    simp only [h2]
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => (1 : ℂ))]
    · simp
    · simp
    · simp only [← h2]
      exact (h.fderiv_apply (0, v)).integrable hc b
    · simpa using h.integrable hf.continuous b
    · exact fun z _ => differentiableAt_const _
    · exact fun z _ => (hf.comp (contDiff_prodMk_right b)).differentiable (by simp) z
  simp [h1]

/-- The divergence of a vector field along the planes. -/
def planeDivergence (s : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  (fderiv ℝ s p (0, 1)).re + (fderiv ℝ s p (0, I)).im

/-- The integral of a derivative along a vector field. -/
theorem HasEndSupport.integral_fderiv_field (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f)
    (hτ : 0 ≤ τ) (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = f (b, z))
    (hs : ContDiffOn ℝ ∞ s {p | S < p.1.re}) (v : ℂ) :
    IntegrableOn (fun p => fderiv ℝ f p (v, s p) + planeDivergence s p * f p) (period τ) ∧
      ∫ p in period τ, (fderiv ℝ f p (v, s p) + planeDivergence s p * f p) = 0 := by
  have h1 {g : ℂ × ℂ → ℝ} (hg : ContDiffOn ℝ ∞ g {p | S < p.1.re}) :
      HasEndSupport S (fun p => (g p : ℂ) * f p) ∧ ContDiff ℝ ∞ fun p => (g p : ℂ) * f p := by
    have h2 : HasEndSupport S fun p => (g p : ℂ) * f p :=
      h.of_eventuallyEq fun p hp => by simp [hp.self_of_nhds]
    exact ⟨h2, h2.contDiff ((ofRealCLM.contDiff.comp_contDiffOn hg).mul hf.contDiffOn)⟩
  obtain ⟨h2, h3⟩ := h1 (reCLM.contDiff.comp_contDiffOn hs)
  obtain ⟨h4, h5⟩ := h1 (imCLM.contDiff.comp_contDiffOn hs)
  have h6 (p : ℂ × ℂ) : fderiv ℝ f p (v, s p) + planeDivergence s p * f p =
      fderiv ℝ f p (v, 0) + (fderiv ℝ (fun p => ((reCLM ∘ s) p : ℂ) * f p) p (0, 1) +
        fderiv ℝ (fun p => ((imCLM ∘ s) p : ℂ) * f p) p (0, I)) := by
    by_cases hp : S < p.1.re
    · have h7 := ((hs.contDiffAt ((isOpen_end S).mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt
      have h8 := (hf.differentiable (by simp) p).hasFDerivAt
      have h9 : HasFDerivAt (fun p => ((reCLM ∘ s) p : ℂ)) (ofRealCLM ∘L reCLM ∘L fderiv ℝ s p) p :=
        ofRealCLM.hasFDerivAt.comp p (reCLM.hasFDerivAt.comp p h7)
      have h10 : HasFDerivAt (fun p => ((imCLM ∘ s) p : ℂ))
          (ofRealCLM ∘L imCLM ∘L fderiv ℝ s p) p :=
        ofRealCLM.hasFDerivAt.comp p (imCLM.hasFDerivAt.comp p h7)
      have h11 : fderiv ℝ f p (v, s p) = fderiv ℝ f p (v, 0) +
          ((s p).re • fderiv ℝ f p (0, 1) + (s p).im • fderiv ℝ f p (0, I)) := by
        rw [← map_smul, ← map_smul, ← map_add, ← map_add]
        congr 1
        simp
      rw [(h9.fun_mul h8).fderiv, (h10.fun_mul h8).fderiv, h11, planeDivergence]
      simp
      ring
    · have h7 := h.eventuallyEq hp
      have h8 (g : ℂ × ℂ → ℂ) : (fun p => g p * f p) =ᶠ[𝓝 p] 0 := h7.mono fun q hq => by simp [hq]
      rw [h7.fderiv_eq, (h8 _).fderiv_eq, (h8 _).fderiv_eq, h7.self_of_nhds]
      simp
  have hc {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ × ℂ) : Continuous fun p => fderiv ℝ f p v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 := (h.fderiv_apply (v, 0)).integrableOn (τ := τ) (hc hf _)
  have i2 := (h2.fderiv_apply (0, 1)).integrableOn (τ := τ) (hc h3 _)
  have i3 := (h4.fderiv_apply (0, I)).integrableOn (τ := τ) (hc h5 _)
  simp only [h6]
  refine ⟨i1.add (i2.add i3), (integral_add i1 (i2.add i3)).trans ?_⟩
  rw [integral_add' i2 i3, h.integral_fderiv_base hf hτ hper, h2.integral_fderiv_fiber h3,
    h4.integral_fderiv_fiber h5]
  simp

/-- The derivative along the fibres. -/
def fibreDeriv (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℂ ℂ

/-- Derivatives along the fibres are continuous. -/
theorem continuous_fibreDeriv (hf : ContDiff ℝ ∞ f) : Continuous (fibreDeriv f) :=
  (hf.continuous_fderiv (by simp)).clm_comp continuous_const

/-- The derivative along the fibres is local. -/
theorem fibreDeriv_eq_zero {p : ℂ × ℂ} (h : f =ᶠ[𝓝 p] 0) : fibreDeriv f p = 0 := by
  simp [fibreDeriv, h.fderiv_eq]

/-- The derivatives along the complex lines of slope `s`. -/
def alongDeriv (s f : ℂ × ℂ → ℂ) (v : ℂ) (p : ℂ × ℂ) : ℂ := fderiv ℝ f p (v, v * s p)

/-- The derivatives along the complex lines of a function on the quotient. -/
theorem HasEndSupport.alongDeriv (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f)
    (hs : ContDiffOn ℝ ∞ s {p | S < p.1.re}) (v : ℂ) :
    HasEndSupport S (alongDeriv s f v) ∧ ContDiff ℝ ∞ (VortexEnd.alongDeriv s f v) := by
  have h1 : HasEndSupport S (VortexEnd.alongDeriv s f v) :=
    h.of_eventuallyEq fun p hp => by simp [VortexEnd.alongDeriv, hp.fderiv_eq]
  exact ⟨h1, h1.contDiff ((hf.fderiv_right (by simp)).contDiffOn.clm_apply
    (contDiffOn_const.prodMk (contDiffOn_const.mul hs)))⟩

/-- The derivatives of a function on the quotient after a period. -/
theorem fderiv_apply_add {c : ℂ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z)) (b z v w : ℂ) :
    fderiv ℝ f (b + τ * I, exp (-(φ * I)) * z) (v, exp (-(φ * I)) * w) =
      c * fderiv ℝ f (b, z) (v, w) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => (p.1 + τ * I, exp (-(φ * I)) * p.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (exp (-(φ * I)) • ContinuousLinearMap.snd ℝ ℂ ℂ)) (b, z) :=
    (hasFDerivAt_fst.add_const _).prodMk (hasFDerivAt_snd.const_mul _)
  have h2 := (hf.differentiable (by simp)
    (b + τ * I, exp (-(φ * I)) * z)).hasFDerivAt.comp (b, z) h1
  have h3 : (f ∘ fun p : ℂ × ℂ => (p.1 + τ * I, exp (-(φ * I)) * p.2)) = fun p => c * f p :=
    funext fun p => hper p.1 p.2
  rw [h3] at h2
  have h4 := h2.unique ((hf.differentiable (by simp) (b, z)).hasFDerivAt.const_mul c)
  simpa using congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L (v, w)) h4

/-- The derivatives along the complex lines after a period. -/
theorem alongDeriv_add {c : ℂ} (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f)
    (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z))
    (hs : ∀ b z, S < b.re → s (b + τ * I, exp (-(φ * I)) * z) = exp (-(φ * I)) * s (b, z))
    (v b z : ℂ) : alongDeriv s f v (b + τ * I, exp (-(φ * I)) * z) =
      c * alongDeriv s f v (b, z) := by
  by_cases hb : S < b.re
  · rw [alongDeriv, alongDeriv, hs b z hb, mul_left_comm, fderiv_apply_add hf hper]
  · have h0 {b : ℂ} (hb : ¬S < b.re) (z : ℂ) : alongDeriv s f v (b, z) = 0 := by
      simp [alongDeriv, (h.eventuallyEq (p := (b, z)) hb).fderiv_eq]
    rw [h0 hb, h0 (by simpa using hb), mul_zero]

/-- The size of the derivative along the fibres after a period. -/
theorem norm_fibreDeriv_add {c : ℂ} (hf : ContDiff ℝ ∞ f) (hc : ‖c‖ = 1)
    (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z)) (b z : ℂ) :
    ‖fibreDeriv f (b + τ * I, exp (-(φ * I)) * z)‖ = ‖fibreDeriv f (b, z)‖ := by
  have h1 (r : ℝ) (w : ℂ) : ‖exp (-(r * I)) * w‖ = ‖w‖ := by
    rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  have h2 (w : ℂ) : ‖fibreDeriv f (b + τ * I, exp (-(φ * I)) * z) (exp (-(φ * I)) * w)‖ =
      ‖fibreDeriv f (b, z) w‖ := by
    have h3 := congrArg norm (fderiv_apply_add hf hper b z 0 w)
    rwa [norm_mul, hc, one_mul] at h3
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_)
  · have h3 : exp (-(φ * I)) * (exp (-((-φ : ℝ) * I)) * w) = w := by
      rw [← mul_assoc, ← exp_add, ofReal_neg, neg_mul, neg_neg, neg_add_cancel, exp_zero, one_mul]
    rw [← h3, h2, h1, h1, ← h1 (-φ) w]
    exact ContinuousLinearMap.le_opNorm _ _
  · rw [← h2, ← h1 φ w]
    exact ContinuousLinearMap.le_opNorm _ _

/-- The commutator of the derivatives along the complex lines. -/
theorem alongDeriv_comm {p : ℂ × ℂ} (hf : ContDiff ℝ ∞ f) (hs : DifferentiableAt ℝ s p) :
    alongDeriv s (alongDeriv s f I) 1 p - alongDeriv s (alongDeriv s f 1) I p =
      fderiv ℝ f p (0, I * (fderiv ℝ s p (1, s p) + I * fderiv ℝ s p (I, I * s p))) := by
  have h1 (v : ℂ) : HasFDerivAt (alongDeriv s f v) ((fderiv ℝ (fderiv ℝ f) p).flip (v, v * s p) +
      (fderiv ℝ f p) ∘L (0 : ℂ × ℂ →L[ℝ] ℂ).prod (v • fderiv ℝ s p)) p := by
    have h2 := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
    have h3 := (hasFDerivAt_const v p).prodMk (hs.hasFDerivAt.const_mul v)
    refine (h2.clm_apply h3).congr_fderiv ?_
    ext q <;> simp [add_comm]
  have h2 := ((contDiff_infty.1 hf 2).contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (1, s p)
    (I, I * s p)
  have h3 (v w : ℂ) : alongDeriv s (alongDeriv s f v) w p =
      fderiv ℝ (fderiv ℝ f) p (w, w * s p) (v, v * s p) +
        fderiv ℝ f p (0, v * fderiv ℝ s p (w, w * s p)) := by
    change fderiv ℝ (alongDeriv s f v) p _ = _
    rw [(h1 v).fderiv]
    simp
  rw [h3, h3, one_mul, one_mul, h2, add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  simp
  ring_nf
  simp
  ring

/-- The squares of the derivatives along complex lines, with terms of lower order. -/
def alongDensity (s : ℂ × ℂ → ℂ) (D : ℂ × ℂ → ℝ) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  ‖alongDeriv s f 1 p‖ ^ 2 + ‖alongDeriv s f I p‖ ^ 2 + (D p * ‖fibreDeriv f p‖) ^ 2 + ‖f p‖ ^ 2

/-- The square of the equation of Cauchy and Riemann along complex lines, with terms of lower
order. -/
def slowDensity (s : ℂ × ℂ → ℂ) (D : ℂ × ℂ → ℝ) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  ‖alongDeriv s f 1 p + I * alongDeriv s f I p‖ ^ 2 + (D p * ‖fibreDeriv f p‖) ^ 2 + ‖f p‖ ^ 2

/-- The densities of a function with support in the end. -/
theorem HasEndSupport.density {D : ℂ × ℂ → ℝ} (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f)
    (hs : ContDiffOn ℝ ∞ s {p | S < p.1.re}) (hD : ContinuousOn D {p | S < p.1.re}) :
    (HasEndSupport S (alongDensity s D f) ∧ Continuous (alongDensity s D f)) ∧
      HasEndSupport S (slowDensity s D f) ∧ Continuous (slowDensity s D f) := by
  have h1 : HasEndSupport S (alongDensity s D f) := h.of_eventuallyEq fun p hp => by
    simp [VortexEnd.alongDensity, VortexEnd.alongDeriv, hp.fderiv_eq, fibreDeriv_eq_zero hp,
      hp.self_of_nhds]
  have h2 : HasEndSupport S (slowDensity s D f) := h.of_eventuallyEq fun p hp => by
    simp [VortexEnd.slowDensity, VortexEnd.alongDeriv, hp.fderiv_eq, fibreDeriv_eq_zero hp,
      hp.self_of_nhds]
  have h3 (v : ℂ) := (h.alongDeriv hf hs v).2.continuous
  have h4 := (hD.mul (continuous_fibreDeriv hf).norm.continuousOn).pow 2
  have h5 := (hf.continuous.norm.pow 2).continuousOn (s := {p : ℂ × ℂ | S < p.1.re})
  exact ⟨⟨h1, h1.continuous (((((h3 1).norm.pow 2).add ((h3 I).norm.pow 2)).continuousOn.add h4).add
    h5)⟩, h2, h2.continuous (((((h3 1).add (continuous_const.mul (h3 I))).norm.pow
      2).continuousOn.add h4).add h5)⟩

/-- The densities after a period. -/
theorem HasEndSupport.density_add {D : ℂ × ℂ → ℝ} {c : ℂ} (h : HasEndSupport S f)
    (hf : ContDiff ℝ ∞ f) (hc : ‖c‖ = 1)
    (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z))
    (hs : ∀ b z, S < b.re → s (b + τ * I, exp (-(φ * I)) * z) = exp (-(φ * I)) * s (b, z) ∧
      D (b + τ * I, exp (-(φ * I)) * z) = D (b, z)) (b z : ℂ) :
    alongDensity s D f (b + τ * I, exp (-(φ * I)) * z) = alongDensity s D f (b, z) ∧
      slowDensity s D f (b + τ * I, exp (-(φ * I)) * z) = slowDensity s D f (b, z) := by
  have n1 : ‖f (b + τ * I, exp (-(φ * I)) * z)‖ = ‖f (b, z)‖ := by rw [hper, norm_mul, hc, one_mul]
  have n2 (v : ℂ) := alongDeriv_add h hf hper (fun b z hb => (hs b z hb).1) v b z
  have n3 : D (b + τ * I, exp (-(φ * I)) * z) *
      ‖fibreDeriv f (b + τ * I, exp (-(φ * I)) * z)‖ = D (b, z) * ‖fibreDeriv f (b, z)‖ := by
    rw [norm_fibreDeriv_add hf hc hper]
    by_cases hb : S < b.re
    · rw [(hs b z hb).2]
    · simp [fibreDeriv_eq_zero (h.eventuallyEq (p := (b, z)) hb)]
  simp only [alongDensity, slowDensity, n1, n2, n3, mul_left_comm I c, ← mul_add, norm_mul, hc,
    one_mul, and_self]

/-- **The derivatives along complex lines** are bounded by the equation of Cauchy and Riemann along
these lines, if the lines are nearly integrable. -/
theorem HasEndSupport.integral_alongDensity_le {K : ℝ} {D : ℂ × ℂ → ℝ} {c : ℂ}
    (h : HasEndSupport S f) (hf : ContDiff ℝ ∞ f) (hτ : 0 ≤ τ) (hc : ‖c‖ = 1)
    (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z))
    (hs : ContDiffOn ℝ ∞ s {p | S < p.1.re}) (hD : ContinuousOn D {p | S < p.1.re})
    (hs' : ∀ b z, S < b.re → s (b + τ * I, exp (-(φ * I)) * z) = exp (-(φ * I)) * s (b, z))
    (hK : ∀ p : ℂ × ℂ, S < p.1.re → ‖fderiv ℝ s p‖ ≤ K ∧
      ‖fderiv ℝ s p (1, s p) + I * fderiv ℝ s p (I, I * s p)‖ ≤ K * D p) :
    ∫ p in period τ, alongDensity s D f p ≤
      (8 * K ^ 2 + 2) * ∫ p in period τ, slowDensity s D f p := by
  obtain ⟨⟨A1, A2⟩, B1, B2⟩ := h.density hf hs hD
  set P := VortexEnd.alongDeriv s f 1 with hP
  set Q := VortexEnd.alongDeriv s f I with hQ
  obtain ⟨P1, P2⟩ := h.alongDeriv hf hs 1
  obtain ⟨Q1, Q2⟩ := h.alongDeriv hf hs I
  -- the products with a derivative
  have h1 {v : ℂ} {w : ℂ × ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w {p | S < p.1.re}) (v' : ℂ) :=
    (h.map₂ (h.alongDeriv hf hs v).1 (F := fun x y => x * conj y) (by simp)).integral_fderiv_field
      (φ := φ) (hf.mul (conjCLE.contDiff.comp (h.alongDeriv hf hs v).2)) hτ (fun b z => by
        have h2 : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, hc]; simp
        rw [hper, alongDeriv_add h hf hper hs', map_mul]
        linear_combination f (b, z) * conj (VortexEnd.alongDeriv s f v (b, z)) * h2) hw v'
  obtain ⟨i1, e1⟩ := h1 (v := I) hs 1
  obtain ⟨i2, e2⟩ := h1 (v := 1) (contDiffOn_const.mul hs : ContDiffOn ℝ ∞ (fun p => I * s p) _) I
  have h2 (v : ℂ) {p : ℂ × ℂ} : fderiv ℝ (fun p => f p * conj (VortexEnd.alongDeriv s f v p)) p =
      f p • (conjCLE.toContinuousLinearMap ∘L fderiv ℝ (VortexEnd.alongDeriv s f v) p) +
        conj (VortexEnd.alongDeriv s f v p) • fderiv ℝ f p :=
    ((hf.differentiable (by simp) p).hasFDerivAt.fun_mul (conjCLE.hasFDerivAt.comp p
      ((h.alongDeriv hf hs v).2.differentiable (by simp) p).hasFDerivAt)).fderiv
  set L : ℂ × ℂ → ℂ := fun p =>
    fderiv ℝ (fun p => f p * conj (Q p)) p (1, s p) + planeDivergence s p * (f p * conj (Q p)) -
      (fderiv ℝ (fun p => f p * conj (P p)) p (I, I * s p) +
        planeDivergence (fun p => I * s p) p * (f p * conj (P p))) with hL
  have e3 : IntegrableOn L (period τ) ∧ ∫ p in period τ, L p = 0 :=
    ⟨i1.sub i2, (integral_sub i1 i2).trans (by rw [e1, e2, sub_zero])⟩
  have h3 (p : ℂ × ℂ) : alongDensity s D f p + 2 * (L p).im ≤
      (8 * K ^ 2 + 2) * slowDensity s D f p := by
    suffices h : ‖P p‖ ^ 2 + ‖Q p‖ ^ 2 + 2 * (L p).im ≤ 2 * ‖P p + I * Q p‖ ^ 2 +
        (K * (D p * ‖fibreDeriv f p‖)) ^ 2 + (8 * K ^ 2 + 1) * ‖f p‖ ^ 2 by
      rw [alongDensity, slowDensity]
      nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg ‖P p + I * Q p‖),
        mul_nonneg (sq_nonneg K) (sq_nonneg (D p * ‖fibreDeriv f p‖)),
        sq_nonneg (D p * ‖fibreDeriv f p‖)]
    by_cases hp : S < p.1.re
    · obtain ⟨k1, k2⟩ := hK p hp
      have h4 := (hs.contDiffAt ((isOpen_end S).mem_nhds hp)).differentiableAt (n := ∞) (by simp)
      have h5 := alongDeriv_comm hf h4
      set r := fderiv ℝ s p (1, s p) + I * fderiv ℝ s p (I, I * s p) with hr
      have h6 : L p = P p * conj (Q p) - Q p * conj (P p) + (f p * conj (fderiv ℝ f p (0, I * r)) +
          (planeDivergence s p * (f p * conj (Q p)) -
            planeDivergence (fun p => I * s p) p * (f p * conj (P p)))) := by
        have a1 (g : ℂ × ℂ → ℂ) : fderiv ℝ g p (1, s p) = VortexEnd.alongDeriv s g 1 p := by
          rw [VortexEnd.alongDeriv, one_mul]
        have a2 (g : ℂ × ℂ → ℂ) : fderiv ℝ g p (I, I * s p) = VortexEnd.alongDeriv s g I p := rfl
        rw [← h5, map_sub]
        simp only [hL, hP, hQ, h2]
        simp only [a1, a2, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        change f p * conj _ + _ + _ - (f p * conj _ + _ + _) = _
        ring
      have h7 {w : ℂ × ℂ → ℂ} (hw : ‖fderiv ℝ w p‖ ≤ K) : |planeDivergence w p| ≤ 2 * K := by
        have h8 {v : ℂ} (hv : ‖v‖ = 1) : ‖fderiv ℝ w p (0, v)‖ ≤ K := by
          refine (ContinuousLinearMap.le_of_opNorm_le _ hw _).trans_eq ?_
          simp [Prod.norm_def, hv]
        rw [planeDivergence, two_mul]
        exact (abs_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans (h8 (by simp)))
          ((abs_im_le_norm _).trans (h8 (by simp))))
      have h8 : ‖fderiv ℝ (fun p => I * s p) p‖ ≤ K := by
        rw [fderiv_const_mul h4, norm_smul, norm_I, one_mul]
        exact k1
      have h9 : ‖fderiv ℝ f p (0, I * r)‖ ≤ K * (D p * ‖fibreDeriv f p‖) := by
        refine ((fibreDeriv f p).le_opNorm (I * r)).trans ?_
        rw [norm_mul, norm_I, one_mul, mul_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right k2 (norm_nonneg _)
      have h10 : ‖P p + I * Q p‖ ^ 2 =
          ‖P p‖ ^ 2 + ‖Q p‖ ^ 2 + (P p * conj (Q p) - Q p * conj (P p)).im := by
        simp only [← normSq_eq_norm_sq, normSq_apply]
        simp
        ring
      have h11 {d : ℝ} (hd : |d| ≤ 2 * K) (x : ℂ) :
          ‖(d * (f p * conj x) : ℂ)‖ ≤ 2 * K * (‖f p‖ * ‖x‖) := by
        rw [norm_mul, norm_mul, norm_real, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right hd (by positivity)
      have h12 := (im_le_norm _).trans ((norm_add_le _ _).trans (add_le_add_right
        ((norm_sub_le _ _).trans (add_le_add (h11 (h7 k1) (Q p)) (h11 (h7 h8) (P p))))
          ‖f p * conj (fderiv ℝ f p (0, I * r))‖))
      rw [norm_mul, RCLike.norm_conj] at h12
      rw [h6, add_im, h10]
      have h13 := mul_le_mul_of_nonneg_left h9 (norm_nonneg (f p))
      nlinarith [sq_nonneg (‖f p‖ - K * (D p * ‖fibreDeriv f p‖)),
        sq_nonneg (‖P p‖ - 2 * K * ‖f p‖), sq_nonneg (‖Q p‖ - 2 * K * ‖f p‖)]
    · have h4 := h.eventuallyEq hp
      have h5 (v : ℂ) : VortexEnd.alongDeriv s f v p = 0 := by
        simp [VortexEnd.alongDeriv, h4.fderiv_eq]
      have h6 (g : ℂ × ℂ → ℂ) : (fun p => f p * g p) =ᶠ[𝓝 p] 0 := h4.mono fun q hq => by simp [hq]
      simp [hL, hP, hQ, h5, (h6 _).fderiv_eq, fibreDeriv_eq_zero h4, h4.self_of_nhds]
  have i3 := A1.integrableOn (τ := τ) A2
  have i4 := B1.integrableOn (τ := τ) B2
  have i5 : Integrable (fun p => 2 * (L p).im) (volume.restrict (period τ)) := e3.1.im.const_mul 2
  have h4 : ∫ p in period τ, 2 * (L p).im = 0 := by
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ ((integral_im e3.1).trans (by rw [e3.2]; simp))
  calc _ = ∫ p in period τ, (alongDensity s D f p + 2 * (L p).im) := by
        rw [integral_add i3 i5, h4, add_zero]
    _ ≤ ∫ p in period τ, (8 * K ^ 2 + 2) * slowDensity s D f p :=
        integral_mono (i3.fun_add i5) (i4.const_mul _) h3
    _ = _ := integral_const_mul _ _

end SeibergWitten.VortexEnd
