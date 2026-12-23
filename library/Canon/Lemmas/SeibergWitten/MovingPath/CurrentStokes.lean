/-
Stokes' theorem for positive currents, with weights that decay for large times.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm

/-!
# Stokes' theorem with weights

A positive current on `ℝ × Y` vanishes on the derivatives of one-forms with bounded support. Here we
multiply a one-form without bounded support by a function of the point and by the function
`1 / cosh² (γ t)` of the time. If the derivative of the product is positive, up to the term with the
derivative of the function of the point, then this term bounds the current.

## Main results

* `SeibergWitten.MovingPath.IsPositiveCurrent.apply_le`: Stokes' theorem with weights.
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.MovingPath

open PathForm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}
  {T : PathForm Y →ₗ[ℝ] ℝ} {f : ℝ → Y → ℝ}
  {α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {g : Y → ℝ}

/-- The derivative of a product with a function of the time and a function of the point. -/
private theorem ofOneForm_mul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsSmoothFunctionFamily f) (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ofOneForm e (fun t y => c t * g y * f t y) (fun t y => (c t * g y) • α t y) =
      cutOff (fun t y => c t * g y) (ofOneForm e f α) +
        cutOff (fun t _ => c t) (gradientWedge e g f α) +
          cutOff (fun t y => deriv c t * g y) (fun t => formField e (α t), 0) := by
  have hk : IsSmoothFunctionFamily fun t y => c t * g y :=
    (hc.contMDiff.comp contMDiff_fst).mul (hg.comp contMDiff_snd)
  rw [ofOneForm_smul he hk hf hα, add_assoc]
  congr 1
  have h1 (t : ℝ) (y : Y) : deriv (fun s => c s * g y) t = deriv c t * g y :=
    deriv_mul_const ((hc.differentiable (by simp)) t) _
  have h2 (t : ℝ) (y : Y) (k : Fin 3) :
      frameDeriv e k (fun y => c t * g y) y = c t * frameDeriv e k g y :=
    frameDeriv_clm_apply e k (c t • .id ℝ ℝ) (hg.mdifferentiableAt (by simp))
  refine Prod.ext ?_ ?_ <;> ext t y k
  · change deriv (fun s => c s * g y) t * _ - frameDeriv e k (fun y => c t * g y) y * f t y =
      c t * -(f t y * frameDeriv e k g y) + deriv c t * g y * formField e (α t) y k
    rw [h1, h2]
    ring
  · change ((fun k => frameDeriv e k (fun y => c t * g y) y) ⨯₃ formField e (α t) y) k =
      c t * ((fun k => frameDeriv e k g y) ⨯₃ formField e (α t) y) k + deriv c t * g y * 0
    have h3 : (fun k => frameDeriv e k (fun y => c t * g y) y) =
      c t • fun k => frameDeriv e k g y := funext fun k => h2 t y k
    rw [h3, map_smul, LinearMap.smul_apply, mul_zero, add_zero]
    rfl

/-- The product with the differential of a function is small near the zeros of the field. -/
private theorem exists_isBoundedBy_gradientWedge [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {M : ℝ}
    (hM : ∀ t y, |f t y| + ‖formField e (α t) y‖ ≤ M * √(w t y ⬝ᵥ w t y)) :
    ∃ Q, (gradientWedge e g f α).IsBoundedBy w Q := by
  have h1 (k : Fin 3) : Continuous (frameDeriv e k g) :=
    (((LargeField.isSmoothFunctionFamily_const (P := ℝ) hg).frameDeriv he k).contMDiff 0).continuous
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi h1).continuousOn
  refine ⟨4 * (H * M), fun t y => ?_⟩
  have h2 : pathDeriv e none (fun _ => g) t y = 0 := deriv_const t (g y)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH y trivial)
  have h3 := norm_derivWedge_le (e := e) (χ := fun _ => g) (f := f) (α := α) (t := t) (y := y)
    (Q := H * (M * √(w t y ⬝ᵥ w t y))) fun i => by
      refine mul_le_mul ?_ (hM t y) (by positivity) hH0
      cases i with
      | none => rwa [h2, abs_zero]
      | some k => exact (norm_le_pi_norm (fun k => frameDeriv e k g y) k).trans (hH y trivial)
  have h4 : (derivWedge e (fun _ => g) f α).1 t y = (gradientWedge e g f α).1 t y := by
    ext k
    change pathDeriv e none (fun _ => g) t y * _ - frameDeriv e k g y * f t y =
      -(f t y * frameDeriv e k g y)
    rw [h2]
    ring
  rw [h4] at h3
  exact h3.trans_eq (by ring)

/-- The derivative of `1 / cosh² (γ t)`. -/
private theorem hasDerivAt_inv_cosh_sq (γ t : ℝ) : HasDerivAt (fun t => (Real.cosh (γ * t) ^ 2)⁻¹)
    (-2 * γ * Real.tanh (γ * t) * (Real.cosh (γ * t) ^ 2)⁻¹) t := by
  have h := Real.cosh_pos (γ * t)
  refine ((((hasDerivAt_id t).const_mul γ).cosh.pow 2).inv (pow_ne_zero 2 h.ne')).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [id_eq, Pi.pow_apply]
  field_simp
  ring

/-- The product with a function of the time with support in a unit interval. -/
private theorem exists_abs_apply_le [CompactSpace Y] (h : IsPositiveCurrent e w T)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {M : ℝ}
    (hA : IsBoundedBy w M (fun t => formField e (α t), 0)) :
    ∃ K, ∀ (s ε : ℝ) (u : ℝ → ℝ), ContDiff ℝ ∞ u → (∀ t, |u t| ≤ ε) →
      (∀ t ∉ Icc s (s + 1), u t = 0) →
        |T (cutOff (fun t y => u t * g y) (fun t => formField e (α t), 0))| ≤ K * ε := by
  obtain ⟨K, hK⟩ := h.exists_abs_le
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨K * (G * M), fun s ε u hu hu1 hu0 => ?_⟩
  have h3 : IsSmoothFunctionFamily fun t y => u t * g y :=
    (hu.contMDiff.comp contMDiff_fst).mul (hg.comp contMDiff_snd)
  have h0 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (0 : Fin 3 → ℝ) := contMDiff_const
  refine (hK s (ε * G * M) _ ⟨h3.smul hα, h3.smul h0, |s| + 2, fun t ht => ?_⟩
    (hA.cutOff_mul fun t y => ?_) fun t ht => ?_).trans_eq (by ring)
  · have h4 : t ∉ Icc s (s + 1) := fun h5 => by
      have h6 := abs_sub_abs_le_abs_sub t s
      rw [abs_of_nonneg (sub_nonneg.2 h5.1)] at h6
      linarith only [h6, ht, h5.2]
    constructor <;> ext y k <;> simp [cutOff, hu0 t h4]
  · rw [abs_mul]
    exact mul_le_mul (hu1 t) (hG y trivial) (abs_nonneg _) ((abs_nonneg _).trans (hu1 t))
  · constructor <;> ext y k <;> simp [cutOff, hu0 t ht]

/-- Cut-off functions of the time. -/
private theorem exists_timeCutOff {R : ℝ} (hR : 0 < R) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ t, χ t ∈ Icc 0 1) ∧ (∀ t, |t| ≤ R → χ t = 1) ∧ (∀ t, R + 1 ≤ |t| → χ t = 0) ∧
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ (∀ t, deriv χ t = u t - v t) ∧
      (∀ t, |u t| ≤ 2) ∧ (∀ t, |v t| ≤ 2) ∧ (∀ t ∉ Icc (-R - 1) (-R - 1 + 1), u t = 0) ∧
        ∀ t ∉ Icc R (R + 1), v t = 0 := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 (t : ℝ) : |deriv Real.smoothTransition t| ≤ 2 :=
    (abs_of_nonneg (Real.deriv_smoothTransition_nonneg t)).trans_le
      (Real.deriv_smoothTransition_le_two t)
  have h2 (r t : ℝ) (ht : t ∉ Icc (-r) (-r + 1)) : deriv Real.smoothTransition (t + r) = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact Real.deriv_smoothTransition_of_nonpos (by linarith only [ht])
    · exact Real.deriv_smoothTransition_of_one_le (by linarith only [ht])
  have h3 (r t : ℝ) : HasDerivAt (fun t => Real.smoothTransition (t + r))
      (deriv Real.smoothTransition (t + r)) t :=
    ((hS.differentiable (by simp)) (t + r)).hasDerivAt.comp_add_const t r
  have h4 (r : ℝ) : ContDiff ℝ ∞ fun t => deriv Real.smoothTransition (t + r) :=
    (contDiff_infty_iff_deriv.1 hS).2.comp (by fun_prop)
  refine ⟨fun t => Real.smoothTransition (t + (R + 1)) - Real.smoothTransition (t + -R),
    (hS.comp (by fun_prop)).sub (hS.comp (by fun_prop)), fun t => ⟨sub_nonneg.2
      (Real.smoothTransition.monotone (by linarith only [hR])), (sub_le_self _
        (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩,
    fun t ht => ?_, fun t ht => ?_, _, _, h4 (R + 1), h4 (-R),
    fun t => ((h3 (R + 1) t).sub (h3 (-R) t)).deriv, fun t => h1 _, fun t => h1 _,
    fun t ht => h2 _ _ ?_, fun t ht => h2 _ _ ?_⟩
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith only [(abs_le.1 ht).1]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [(abs_le.1 ht).2]), sub_zero]
  · beta_reduce
    rcases le_abs.1 ht with ht | ht
    · rw [Real.smoothTransition.one_of_one_le (by linarith only [ht, hR]),
        Real.smoothTransition.one_of_one_le (by linarith only [ht]), sub_self]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [ht]),
        Real.smoothTransition.zero_of_nonpos (by linarith only [ht, hR]), sub_self]
  · rwa [neg_add']
  · rwa [neg_neg]

/-- **Stokes' theorem with weights** for positive currents. -/
theorem IsPositiveCurrent.apply_le [CompactSpace Y] (h : IsPositiveCurrent e w T)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : ∃ D, ∀ t y, w t y ⬝ᵥ w t y ≤ D) (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (h1 : ∃ C, ∀ t y, |f t y| + ‖formField e (α t) y‖ ≤ C * (w t y ⬝ᵥ w t y))
    (h2 : ∃ C, (PathForm.ofOneForm e f α).IsBoundedBy w C)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hg0 : ∀ y, 0 ≤ g y) {γ : ℝ} (hγ : 0 < γ)
    (hpos : ∀ c, |c| ≤ 2 * γ → ∀ t y, g y ≠ 0 → let θ := PathForm.ofSlowForm e (fun _ => c) f α
      IsPositiveAt (w t y) (θ.1 t y) (θ.2 t y)) {E : ℝ}
    (hE : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) → -E ≤
      T ((fun (t : ℝ) (_ : Y) => χ t / Real.cosh (γ * t) ^ 2) • PathForm.gradientWedge e g f α))
    {θ : PathForm Y} (hθ : θ.IsTest) (hθw : ∃ C, θ.IsBoundedBy w C)
    (hle : ∀ t y, let η := (fun (t : ℝ) (y : Y) => g y / Real.cosh (γ * t) ^ 2) •
        PathForm.ofSlowForm e (fun t => -2 * γ * Real.tanh (γ * t)) f α - θ
      IsPositiveAt (w t y) (η.1 t y) (η.2 t y)) : T θ ≤ E := by
  obtain ⟨D, hD⟩ := hw
  obtain ⟨C, hC⟩ := h1
  obtain ⟨C', hC'⟩ := h2
  obtain ⟨C₀, hC₀⟩ := hθw
  obtain ⟨R₀, hR₀⟩ := hθ.exists_eq_zero
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  replace hG (y : Y) : |g y| ≤ G := hG y trivial
  have hww (t : ℝ) (y : Y) : 0 ≤ w t y ⬝ᵥ w t y := Finset.sum_nonneg fun k _ =>
    mul_self_nonneg (w t y k)
  -- the one-form is small near the zeros of the field
  have hM (t : ℝ) (y : Y) : |f t y| + ‖formField e (α t) y‖ ≤ |C| * √|D| * √(w t y ⬝ᵥ w t y) := by
    refine (hC t y).trans ?_
    rw [mul_assoc, ← Real.sqrt_mul (abs_nonneg D)]
    refine mul_le_mul (le_abs_self C) (Real.le_sqrt_of_sq_le ?_) (hww t y) (abs_nonneg C)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((hD t y).trans (le_abs_self D)) (hww t y)
  let A : PathForm Y := (fun t => formField e (α t), 0)
  have hA : A.IsBoundedBy w (|C| * √|D|) := fun t y => by
    refine le_trans ?_ (hM t y)
    simp [A]
  obtain ⟨Q, hQ⟩ := exists_isBoundedBy_gradientWedge (f := f) (α := α) he hg hM
  obtain ⟨K, hK⟩ := exists_abs_apply_le h hα hg hA
  obtain ⟨hs1, hs2⟩ := isSmoothFunctionFamily_ofOneForm he hf hα
  -- the weight and its logarithmic derivative
  let b (t : ℝ) : ℝ := (Real.cosh (γ * t) ^ 2)⁻¹
  have hb : ContDiff ℝ ∞ b := ((Real.contDiff_cosh.comp (by fun_prop)).pow 2).inv fun t =>
    pow_ne_zero 2 (Real.cosh_pos _).ne'
  have hb0 (t : ℝ) : 0 ≤ b t := by positivity
  have hb1 (t : ℝ) : b t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))
  let κ (t : ℝ) : ℝ := -2 * γ * Real.tanh (γ * t)
  have hκ : ContDiff ℝ ∞ κ := by
    simp only [κ, Real.tanh_eq_sinh_div_cosh]
    exact contDiff_const.mul ((Real.contDiff_sinh.comp (by fun_prop)).div
      (Real.contDiff_cosh.comp (by fun_prop)) fun t => (Real.cosh_pos _).ne')
  have hκ1 (t : ℝ) : |κ t| ≤ 2 * γ := by
    simp only [κ, abs_mul, abs_neg, abs_two, abs_of_pos hγ]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one _).le
  have hslow : ofSlowForm e κ f α = ofOneForm e f α + cutOff (fun t _ => κ t) A := by
    refine congrArg (ofOneForm e f α + ·) (Prod.ext rfl ?_)
    ext t y k
    simp [cutOff, A]
  have hR (R : ℝ) (hR : max R₀ 1 ≤ R) : T θ ≤ E + 2 * (K * (2 / (1 + (γ * R) ^ 2))) := by
    have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
    obtain ⟨χ, hχ, hχI, hχ1, hχ0, u, v, hu, hv, huv, hu2, hv2, hu0, hv0⟩ := exists_timeCutOff hR0
    have hχs : HasCompactSupport χ := HasCompactSupport.intro (isCompact_Icc (a := -(R + 1))
      (b := R + 1)) fun t ht => hχ0 t (le_of_not_ge fun h => ht (abs_le.1 h))
    -- the terms with the derivative of the cut-off function are small
    have hsmall (q : ℝ → ℝ) (t : ℝ) (hq : |q t| ≤ 2) (ht : q t = 0 ∨ R ≤ |t|) :
        |q t * b t| ≤ 2 / (1 + (γ * R) ^ 2) := by
      rcases ht with ht | ht
      · rw [ht, zero_mul, abs_zero]
        positivity
      have h1 : (γ * R) ^ 2 ≤ (γ * t) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.2 ((abs_of_pos hR0).trans_le ht)) (sq_nonneg γ)
      rw [abs_mul, abs_of_nonneg (hb0 t), div_eq_mul_inv]
      exact mul_le_mul hq (inv_anti₀ (by positivity) ((add_le_add_right h1 1).trans
        (Real.one_add_sq_le_cosh_sq _))) (hb0 t) two_pos.le
    have h3 := hK (-R - 1) _ (fun t => u t * b t) (hu.mul hb) (fun t => hsmall u t (hu2 t) (by
      by_cases ht : t ∈ Icc (-R - 1) (-R - 1 + 1)
      · exact .inr (le_abs.2 (.inr (by linarith only [ht.2])))
      · exact .inl (hu0 t ht))) fun t ht => by rw [hu0 t ht, zero_mul]
    have h4 := hK R _ (fun t => v t * b t) (hv.mul hb) (fun t => hsmall v t (hv2 t) (by
      by_cases ht : t ∈ Icc R (R + 1)
      · exact .inr (ht.1.trans (le_abs_self t))
      · exact .inl (hv0 t ht))) fun t ht => by rw [hv0 t ht, zero_mul]
    -- the product of the cut-off function and the weight
    let c (t : ℝ) : ℝ := χ t * b t
    have hc : ContDiff ℝ ∞ c := hχ.mul hb
    have hc0 (t : ℝ) : 0 ≤ c t := mul_nonneg (hχI t).1 (hb0 t)
    have hc1 (t : ℝ) : |c t| ≤ 1 :=
      (abs_of_nonneg (hc0 t)).trans_le (mul_le_one₀ (hχI t).2 (hb0 t) (hb1 t))
    have hc2 (t : ℝ) : deriv c t = u t * b t - v t * b t + κ t * c t := by
      refine (((hχ.differentiable (by simp)) t).hasDerivAt.mul
        (hasDerivAt_inv_cosh_sq γ t)).deriv.trans ?_
      rw [huv]
      simp only [κ, c, b]
      ring
    have hk : IsSmoothFunctionFamily fun t y => c t * g y :=
      (hc.contMDiff.comp contMDiff_fst).mul (hg.comp contMDiff_snd)
    have hk1 (t : ℝ) (y : Y) : |c t * g y| ≤ G := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc1 t)).trans (hG y)
    let θ₁ := cutOff (fun t y => c t * g y) (ofSlowForm e κ f α)
    have hθ₁ : θ₁.IsTest := by
      simp only [θ₁, hslow]
      refine ⟨hk.smul (hs1.add ((hκ.contMDiff.comp contMDiff_fst).smul hα)),
        hk.smul (hs2.add ((hκ.contMDiff.comp contMDiff_fst).smul contMDiff_const)), R + 1,
          fun t ht => ?_⟩
      constructor <;> ext y k <;> simp [cutOff, c, hχ0 t ht]
    have hθ₁w : θ₁.IsBoundedBy w (G * (C' + 2 * γ * (|C| * √|D|))) := by
      simp only [θ₁, hslow]
      exact (hC'.add (hA.cutOff_mul fun t _ => hκ1 t)).cutOff_mul hk1
    have h5 : T θ₁ + T (cutOff (fun t _ => c t) (gradientWedge e g f α)) +
        (T (cutOff (fun t y => u t * b t * g y) A) - T (cutOff (fun t y => v t * b t * g y) A)) =
          0 := by
      obtain ⟨B, hB⟩ := (hc.continuous_deriv (by simp)).bounded_above_of_compact_support
        (hχs.mul_right (f' := b)).deriv
      have h6 := h.map_ofOneForm (fun t y => c t * g y * f t y) (fun t y => (c t * g y) • α t y)
        (hk.mul hf) (hk.smul hα) ⟨R + 1, fun t ht => ⟨by ext y; simp [c, hχ0 t ht],
          by ext y; simp [c, hχ0 t ht]⟩⟩ ⟨G * C, fun t y => by
            change |c t * g y * f t y| + ‖(c t * g y) • formField e (α t) y‖ ≤ _
            rw [abs_mul, norm_smul, Real.norm_eq_abs, ← mul_add, mul_assoc G]
            exact mul_le_mul (hk1 t y) (hC t y) (by positivity)
              ((abs_nonneg _).trans (hk1 t y))⟩ ⟨_, by
            rw [ofOneForm_mul he hf hα hg hc]
            exact ((hC'.cutOff_mul hk1).add (hQ.cutOff fun t y => hc1 t)).add
              (hA.cutOff_mul (M := B * G) fun t y => (abs_mul _ _).trans_le
                (mul_le_mul (hB t) (hG y) (abs_nonneg _) ((norm_nonneg _).trans (hB t))))⟩
      have h7 : θ₁ = cutOff (fun t y => c t * g y) (ofOneForm e f α) +
          cutOff (fun t y => κ t * c t * g y) A := by
        simp only [θ₁, hslow, map_add]
        congr 1
        ext t y k <;> simp [cutOff] <;> ring
      have h8 : cutOff (fun t y => deriv c t * g y) A = cutOff (fun t y => u t * b t * g y) A -
          cutOff (fun t y => v t * b t * g y) A + cutOff (fun t y => κ t * c t * g y) A := by
        simp only [hc2]
        ext t y k <;> simp [cutOff] <;> ring
      rw [ofOneForm_mul he hf hα hg hc, map_add, map_add, h8, map_add, map_sub] at h6
      rw [h7, map_add]
      linarith only [h6]
    have h6 : 0 ≤ T (θ₁ - θ) := by
      have h7 : θ₁ - θ = θ₁ + cutOff (fun _ _ => -1) θ := by
        rw [sub_eq_add_neg]
        congr 1
        ext <;> simp [cutOff]
      refine h.nonneg _ (h7 ▸ hθ₁.add (hθ.cutOff contMDiff_const))
        ⟨_, h7 ▸ hθ₁w.add (hC₀.cutOff fun t y => by simp)⟩ fun t y => ?_
      change IsPositiveAt _ ((c t * g y) • (ofSlowForm e κ f α).1 t y - θ.1 t y)
        ((c t * g y) • (ofSlowForm e κ f α).2 t y - θ.2 t y)
      rcases le_or_gt |t| R with ht | ht
      · have h8 : c t * g y = g y / Real.cosh (γ * t) ^ 2 := by
          simp only [c, hχ1 t ht, one_mul, b]
          rw [mul_comm, div_eq_mul_inv]
        rw [h8]
        exact hle t y
      · obtain ⟨h8, h9⟩ := hR₀ t (((le_max_left _ _).trans hR).trans ht.le)
        rw [h8, h9, Pi.zero_apply, sub_zero, sub_zero]
        by_cases hy : g y = 0
        · simp [IsPositiveAt, hy]
        · exact (hpos (κ t) (hκ1 t) t y hy).smul (mul_nonneg (hc0 t) (hg0 y))
    have h7 : -E ≤ T (cutOff (fun t _ => c t) (gradientWedge e g f α)) := hE χ hχ hχs hχI
    rw [map_sub] at h6
    linarith only [h5, h6, h7, (abs_le.1 h3).1, (abs_le.1 h4).2]
  have h3 : Tendsto (fun R : ℝ => E + 2 * (K * (2 / (1 + (γ * R) ^ 2)))) atTop
      (𝓝 (E + 2 * (K * 0))) := by
    refine tendsto_const_nhds.add ((Tendsto.const_mul _ ?_).const_mul _)
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.const_mul_atTop hγ)
  exact (ge_of_tendsto h3 ((eventually_ge_atTop (max R₀ 1)).mono hR)).trans_eq (by ring)

end SeibergWitten.MovingPath
