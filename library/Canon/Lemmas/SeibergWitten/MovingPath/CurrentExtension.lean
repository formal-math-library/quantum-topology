/-
From currents off the zeros of a moving field to currents on all small two-forms.
-/
import Canon.Lemmas.Analysis.LimitFunctional
import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent

/-!
# Currents off the zeros of a field

A functional on the two-forms that vanish near the zeros of a moving field `w` is extended to the
two-forms that are bounded by a multiple of `w`. We multiply the forms by cut-off functions and take
a limit. For logarithmic cut-off functions the limit is closed if the given functional is.

## Main definitions

* `SeibergWitten.MovingPath.PathForm.cutOff`: the product of a function and a two-form.
* `SeibergWitten.MovingPath.PathForm.derivWedge`: the product of the derivative of a function and a
  one-form.

## Main results

* `SeibergWitten.MovingPath.ofOneForm_smul`: the derivative of a product.
* `SeibergWitten.MovingPath.exists_cutOff`: the cut-off functions.
* `SeibergWitten.MovingPath.exists_isPositiveCurrent_of_forall`: the extension.
-/

open Filter Manifold Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Matrix Topology

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {w : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {θ θ' : PathForm Y} {M M' : ℝ}

/-- Multiples of positive two-forms are positive. -/
theorem IsPositiveAt.smul {v η ζ : Fin 3 → ℝ} (h : IsPositiveAt v η ζ) {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveAt v (c • η) (c • ζ) := by
  rw [IsPositiveAt, ← smul_sub, ← smul_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_smul, smul_eq_mul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left h hc

namespace PathForm

/-- The product of a function and a two-form. -/
def cutOff (χ : ℝ → Y → ℝ) : PathForm Y →ₗ[ℝ] PathForm Y where
  toFun θ := (fun t y => χ t y • θ.1 t y, fun t y => χ t y • θ.2 t y)
  map_add' θ θ' := by ext <;> simp [mul_add]
  map_smul' c θ := by ext <;> simp [mul_left_comm]

theorem IsTest.add (h : θ.IsTest) (h' : θ'.IsTest) : (θ + θ').IsTest := by
  obtain ⟨R, hR⟩ := h.exists_eq_zero
  obtain ⟨R', hR'⟩ := h'.exists_eq_zero
  refine ⟨h.smooth_fst.add h'.smooth_fst, h.smooth_snd.add h'.smooth_snd, max R R', fun t ht => ?_⟩
  have h1 := hR t ((le_max_left _ _).trans ht)
  have h2 := hR' t ((le_max_right _ _).trans ht)
  simp [h1, h2]

theorem IsTest.cutOff (hχ : IsSmoothFunctionFamily χ) (h : θ.IsTest) : (cutOff χ θ).IsTest := by
  obtain ⟨R, hR⟩ := h.exists_eq_zero
  refine ⟨hχ.smul h.smooth_fst, hχ.smul h.smooth_snd, R, fun t ht => ?_⟩
  constructor <;> ext y k <;> simp [PathForm.cutOff, hR t ht]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem IsBoundedBy.add (h : θ.IsBoundedBy w M) (h' : θ'.IsBoundedBy w M') :
    (θ + θ').IsBoundedBy w (M + M') := fun t y => by
  have h1 := norm_add_le (θ.1 t y) (θ'.1 t y)
  have h2 := norm_add_le (θ.2 t y) (θ'.2 t y)
  rw [add_mul]
  exact (add_le_add h1 h2).trans (by linarith [h t y, h' t y])

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem IsBoundedBy.cutOff_mul (h1 : ∀ t y, |χ t y| ≤ M) (h : θ.IsBoundedBy w M') :
    (PathForm.cutOff χ θ).IsBoundedBy w (M * M') := fun t y => by
  change ‖χ t y • θ.1 t y‖ + ‖χ t y • θ.2 t y‖ ≤ _
  rw [norm_smul, norm_smul, ← mul_add, mul_assoc]
  exact mul_le_mul (h1 t y) (h t y) (by positivity) ((abs_nonneg _).trans (h1 t y))

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem IsBoundedBy.cutOff (h1 : ∀ t y, |χ t y| ≤ 1) (h : θ.IsBoundedBy w M) :
    (PathForm.cutOff χ θ).IsBoundedBy w M := one_mul M ▸ h.cutOff_mul h1

/-- Two-forms that vanish near the zeros of a field are bounded by a multiple of the field. -/
theorem IsTest.exists_isBoundedBy [CompactSpace Y] (h : θ.IsTest) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) : ∃ M, θ.IsBoundedBy w M := by
  obtain ⟨R, hR⟩ := h.exists_eq_zero
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn
      (h.smooth_fst.continuous.norm.add h.smooth_snd.continuous.norm).continuousOn
  refine ⟨|B| / √c, fun t y => ?_⟩
  rcases lt_or_ge (w t y ⬝ᵥ w t y) c with h1 | h1
  · simp only [h0 t y h1, norm_zero, add_zero]
    positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc)]
    refine mul_le_mul ?_ (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (abs_nonneg _)
    rcases le_or_gt |t| R with ht | ht
    · exact (le_abs_self _).trans ((hB (t, y) ⟨abs_le.1 ht, mem_univ y⟩).trans (le_abs_self B))
    · simp [hR t ht.le]

end PathForm

open PathForm

/-- **Forms with bounded support** are sums of forms with supports in unit intervals. -/
theorem exists_abs_le_of_forall {T : PathForm Y →ₗ[ℝ] ℝ}
    (h : ∃ C, ∀ (s M : ℝ) (θ : PathForm Y), θ.IsTest → θ.IsBoundedBy w M →
      (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) →
      (∀ t ∉ Icc s (s + 1), θ.1 t = 0 ∧ θ.2 t = 0) → |T θ| ≤ C * M) (R : ℝ) :
    ∃ C, ∀ (M : ℝ) (θ : PathForm Y), θ.IsTest → θ.IsBoundedBy w M →
      (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) →
      (∀ t, R ≤ |t| → θ.1 t = 0 ∧ θ.2 t = 0) → |T θ| ≤ C * M := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R + 1)
  let S := Real.smoothTransition
  let ρ (j : ℕ) (t : ℝ) (_ : Y) : ℝ := S (2 * t + N - j) - S (2 * t + N - (j + 1 : ℕ))
  have hρ (j : ℕ) : IsSmoothFunctionFamily (ρ j) := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => S (2 * t + N - j) - S (2 * t + N - (j + 1 : ℕ)) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact h1.contMDiff.comp contMDiff_fst
  have hρ1 (j : ℕ) (t : ℝ) (y : Y) : |ρ j t y| ≤ 1 := by
    have h1 (x : ℝ) := Real.smoothTransition.nonneg x
    have h2 (x : ℝ) := Real.smoothTransition.le_one x
    exact abs_le.2 ⟨by linarith [h1 (2 * t + N - j), h2 (2 * t + N - (j + 1 : ℕ))],
      by linarith [h2 (2 * t + N - j), h1 (2 * t + N - (j + 1 : ℕ))]⟩
  have hρ0 (j : ℕ) (t : ℝ) (ht : t ∉ Icc ((j - N : ℝ) / 2) ((j - N : ℝ) / 2 + 1)) (y : Y) :
      ρ j t y = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    simp only [ρ, S]
    push_cast
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  refine ⟨(2 * N : ℕ) * C, fun M θ h1 h2 h3 h4 => ?_⟩
  have h5 : θ = ∑ j ∈ Finset.range (2 * N), cutOff (ρ j) θ := by
    have h6 (t : ℝ) (y : Y) (ht : |t| < R) : ∑ j ∈ Finset.range (2 * N), ρ j t y = 1 := by
      obtain ⟨h7, h8⟩ := abs_lt.1 ht
      refine (Finset.sum_range_sub' (fun j : ℕ => S (2 * t + N - j)) (2 * N)).trans ?_
      simp only [S]
      push_cast
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    refine Prod.ext ?_ ?_ <;> ext t y k <;> rcases lt_or_ge |t| R with ht | ht
    · simp [Prod.fst_sum, Finset.sum_apply, cutOff, ← Finset.sum_mul, h6 t y ht]
    · simp [Prod.fst_sum, Finset.sum_apply, cutOff, (h4 t ht).1]
    · simp [Prod.snd_sum, Finset.sum_apply, cutOff, ← Finset.sum_mul, h6 t y ht]
    · simp [Prod.snd_sum, Finset.sum_apply, cutOff, (h4 t ht).2]
  rw [h5, map_sum, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (C * M)
    fun (j : ℕ) _ => hC ((j - N) / 2) M _ (h1.cutOff (hρ j)) (h2.cutOff (hρ1 j)) ?_
      fun t ht => ?_).trans ?_)
  · obtain ⟨c, hc, h6⟩ := h3
    exact ⟨c, hc, fun t y hy => by simp [cutOff, h6 t y hy]⟩
  · constructor <;> ext y k <;> simp [cutOff, hρ0 j t ht y]
  · simp

/-- The components of the cross product. -/
private theorem cross_apply_eq (a b : Fin 3 → ℝ) (k : Fin 3) :
    (a ⨯₃ b) k = a (k + 1) * b (k + 2) - a (k + 2) * b (k + 1) := by
  fin_cases k <;> simp [cross_apply]

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {f : ℝ → Y → ℝ}
  {α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The product of the derivative of the function `χ` and the one-form `f dt + α t`. -/
def PathForm.derivWedge (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (χ f : ℝ → Y → ℝ)
    (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : PathForm Y :=
  (fun t y k => pathDeriv e none χ t y * formField e (α t) y k - pathDeriv e (some k) χ t y * f t y,
    fun t y => (fun k => pathDeriv e (some k) χ t y) ⨯₃ formField e (α t) y)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem norm_derivWedge_le {Q t : ℝ} {y : Y}
    (h : ∀ i, |pathDeriv e i χ t y| * (|f t y| + ‖formField e (α t) y‖) ≤ Q) :
    ‖(derivWedge e χ f α).1 t y‖ + ‖(derivWedge e χ f α).2 t y‖ ≤ 4 * Q := by
  have h0 : 0 ≤ 2 * Q := mul_nonneg two_pos.le ((by positivity : (0 : ℝ) ≤ _).trans (h none))
  have h1 (i : Option (Fin 3)) : |pathDeriv e i χ t y| * |f t y| ≤ Q :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)).trans (h i)
  have h2 (i : Option (Fin 3)) (k : Fin 3) :
      |pathDeriv e i χ t y| * |formField e (α t) y k| ≤ Q :=
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (formField e (α t) y) k).trans
      (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _)).trans (h i)
  have h3 : ‖(derivWedge e χ f α).1 t y‖ ≤ 2 * Q := (pi_norm_le_iff_of_nonneg h0).2 fun k => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [h2 none k, h1 (some k)]
  have h4 : ‖(derivWedge e χ f α).2 t y‖ ≤ 2 * Q := (pi_norm_le_iff_of_nonneg h0).2 fun k => by
    refine (congrArg abs (cross_apply_eq _ _ k)).trans_le ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    linarith [h2 (some (k + 1)) (k + 2), h2 (some (k + 2)) (k + 1)]
  linarith

include he

/-- One-forms with smooth components are smooth. -/
theorem isSmoothForm_of_formField {β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e β)) : IsSmoothForm (𝓡 3) β := by
  have h1 : ofFrame he (fun k x => formField e β x k) = β := funext fun x => by
    refine FrameHodge.form_ext_frame he fun w => ?_
    have hw : (fun i => e (w i) x) = ![e (w 0) x] := funext fun i => by fin_cases i; rfl
    rw [hw, ofFrame_apply_frame]
    exact congrArg (β x) (Matrix.vec_single_eq_const _).symm
  exact h1 ▸ isSmoothForm_ofFrame he fun k => contMDiff_pi_space.1 h k

/-- The derivative of the product of a function and a one-form. -/
theorem ofOneForm_smul (hχ : IsSmoothFunctionFamily χ) (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t)) :
    ofOneForm e (fun t y => χ t y * f t y) (fun t y => χ t y • α t y) =
      cutOff χ (ofOneForm e f α) + derivWedge e χ f α := by
  have ha (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e (α t)) := hα.contMDiff t
  have ha' (t : ℝ) (k : Fin 3) (y : Y) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => formField e (α t) y k) y :=
    (contMDiff_pi_space.1 (ha t) k).mdifferentiableAt (by simp)
  have h1 (t : ℝ) : formField e (fun y => χ t y • α t y) = fun y => χ t y • formField e (α t) y :=
    rfl
  have hχ' (t : ℝ) (y : Y) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (χ t) y :=
    (hχ.contMDiff t).mdifferentiableAt (by simp)
  have h2 (t : ℝ) (i k : Fin 3) (y : Y) :
      frameDeriv e i (fun y => χ t y * formField e (α t) y k) y =
        χ t y * frameDeriv e i (fun y => formField e (α t) y k) y +
          frameDeriv e i (χ t) y * formField e (α t) y k :=
    frameDeriv_fun_smul e i (hχ' t y) (ha' t k y)
  have h3 (t : ℝ) : IsSmoothForm (𝓡 3) (α t) := isSmoothForm_of_formField he (ha t)
  have h4 (t : ℝ) : IsSmoothForm (𝓡 3) fun y => χ t y • α t y :=
    isSmoothForm_of_formField he ((hχ.contMDiff t).smul (ha t))
  refine Prod.ext ?_ ?_ <;> ext t y k
  · have h5 : deriv (fun s => χ s y * formField e (α s) y k) t =
        deriv (fun s => χ s y) t * formField e (α t) y k +
          χ t y * deriv (fun s => formField e (α s) y k) t :=
      deriv_fun_mul (hχ.differentiableAt y t)
        (differentiableAt_pi.1 (hα.differentiableAt y t) k)
    have h6 : frameDeriv e k (fun y => χ t y * f t y) y =
        χ t y * frameDeriv e k (f t) y + frameDeriv e k (χ t) y * f t y :=
      frameDeriv_fun_smul e k (hχ' t y) ((hf.contMDiff t).mdifferentiableAt (by simp))
    change deriv (fun s => χ s y * formField e (α s) y k) t - frameDeriv e k _ y =
      χ t y * (deriv (fun s => formField e (α s) y k) t - frameDeriv e k (f t) y) +
        (deriv (fun s => χ s y) t * _ - frameDeriv e k (χ t) y * _)
    rw [h5, h6]
    ring
  · change curlField e (fun y => χ t y • α t y) y k = χ t y * curlField e (α t) y k +
      ((fun k => frameDeriv e k (χ t) y) ⨯₃ formField e (α t) y) k
    rw [← frameCurl_formField he (h4 t), ← frameCurl_formField he (h3 t)]
    simp only [frameCurl, h1, Pi.smul_apply, smul_eq_mul, h2, mul_sub, Finset.mul_sum,
      cross_apply_eq, mul_left_comm (χ t y)]
    ring

/-- The derivative of a smooth one-form is smooth. -/
theorem isSmoothFunctionFamily_ofOneForm (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t)) :
    IsSmoothFunctionFamily (ofOneForm e f α).1 ∧ IsSmoothFunctionFamily (ofOneForm e f α).2 := by
  have h1 (t : ℝ) : curlField e (α t) =
      fun y k => frameCurl he (fun k y => formField e (α t) y k) k y := by
    ext y k
    exact (frameCurl_formField he (isSmoothForm_of_formField he (hα.contMDiff t)) k y).symm
  have ha (k : Fin 3) : IsSmoothFunctionFamily fun t y => formField e (α t) y k :=
    contMDiff_pi_space.1 hα k
  refine ⟨contMDiff_pi_space.2 fun k => (ha k).deriv.sub (hf.frameDeriv he k), ?_⟩
  simp only [ofOneForm, h1]
  exact isSmoothFunctionFamily_frameCurl hα

/-- The derivative of a smooth one-form with bounded support. -/
theorem isTest_ofOneForm (hf : IsSmoothFunctionFamily f)
    (hα : IsSmoothFunctionFamily fun t => formField e (α t))
    (h : ∃ R, ∀ t, R ≤ |t| → f t = 0 ∧ α t = 0) : (ofOneForm e f α).IsTest := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨h0, h1⟩ := isSmoothFunctionFamily_ofOneForm he hf hα
  refine ⟨h0, h1, R + 1, fun t ht => ⟨?_, ?_⟩⟩
  · ext y k
    have h2 : (fun s => formField e (α s) y k) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show R < |t| by linarith)] with s hs
      simp [formField, (hR s (le_of_lt hs)).2]
    have h3 : frameDeriv e k (f t) y = 0 := by
      rw [(hR t (by linarith)).1]
      exact frameDeriv_fun_const e k 0 y
    simp [ofOneForm, h2.deriv_eq, h3]
  · ext y k
    have h2 (k : Fin 3) : (fun y => formField e (α t) y k) = fun _ => 0 := by
      ext y
      simp [formField, (hR t (by linarith)).2]
    have h3 := frameCurl_formField he (isSmoothForm_of_formField he (hα.contMDiff t)) k y
    refine h3.symm.trans ?_
    simp [frameCurl, h2, frameDeriv_fun_const, fun l => congrFun (h2 l) y]

omit [IsManifold (𝓡 3) ∞ Y] he in
/-- **Cut-off functions** near the zeros of a field. Their derivatives are as small as one likes,
compared with the inverse of the length of the field. -/
theorem exists_cutOff (hw : IsSmoothFunctionFamily w) {D : ℝ} (hD : ∀ t y, derivSize e 1 w t y ≤ D)
    {c : ℝ} (hc : 0 < c) : ∃ χ : ℝ → Y → ℝ, IsSmoothFunctionFamily χ ∧
      (∀ t y, 0 ≤ χ t y ∧ χ t y ≤ 1) ∧ (∃ ε > 0, ∀ t y, w t y ⬝ᵥ w t y < ε → χ t y = 0) ∧
      (∀ t y, c ≤ w t y ⬝ᵥ w t y → χ t y = 1) ∧ ∀ i t y,
        |pathDeriv e i χ t y| * (w t y ⬝ᵥ w t y) ≤ 6 * D * c * √(w t y ⬝ᵥ w t y) := by
  obtain ⟨ε, g, hε0, -, hg, hg1, hg2, hg3, hg4⟩ := exists_logCutoff hc hc
  let B := (dotProductBilin ℝ ℝ (m := Fin 3) (A := ℝ)).toContinuousBilinearMap
  have hww : IsSmoothFunctionFamily fun t y => w t y ⬝ᵥ w t y :=
    isSmoothFunctionFamily_bilin B hw hw
  have hg' : ContDiff ℝ ∞ fun x => 1 - g x := contDiff_const.sub hg
  refine ⟨fun t y => 1 - g (w t y ⬝ᵥ w t y), hg'.contMDiff.comp hww, fun t y =>
    ⟨sub_nonneg.2 (hg1 _).2, sub_le_self _ (hg1 _).1⟩, ⟨ε, hε0, fun t y h => ?_⟩, fun t y h => ?_,
    fun i t y => ?_⟩
  · simp [hg2 _ h.le]
  · simp [hg3 _ h]
  set a := w t y ⬝ᵥ w t y with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun k _ => mul_self_nonneg (w t y k)
  set b := pathDeriv e i w t y
  have h3 : ‖b‖ ≤ D := (norm_le_derivSize (e := e) 0 (pathDeriv e i w) t y).trans
    ((derivSize_pathDeriv_le 0 w i t y).trans (hD t y))
  have hD0 : 0 ≤ D := (norm_nonneg b).trans h3
  have h4 : |w t y ⬝ᵥ b| ≤ 3 * (√a * D) := by
    have h5 (k : Fin 3) : |w t y k * b k| ≤ √a * D := by
      rw [abs_mul]
      refine mul_le_mul (Real.abs_le_sqrt ?_) ((norm_le_pi_norm b k).trans h3) (abs_nonneg _)
        (Real.sqrt_nonneg _)
      rw [ha, dotProduct, sq]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (w t y j)) (Finset.mem_univ k)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun k _ => h5 k).trans_eq ?_)
    simp
  have h5 : pathDeriv e i (fun t y => 1 - g (w t y ⬝ᵥ w t y)) t y =
      -(2 * (w t y ⬝ᵥ b) * deriv g a) := by
    have h6 : pathDeriv e i (fun t y => 1 - g (w t y ⬝ᵥ w t y)) t y = deriv (fun x => 1 - g x) a *
      pathDeriv e i (fun t y => w t y ⬝ᵥ w t y) t y := congrFun₂ (pathDeriv_comp hg' hww i) t y
    have h7 : pathDeriv e i (fun t y => w t y ⬝ᵥ w t y) t y = b ⬝ᵥ w t y + w t y ⬝ᵥ b :=
      congrFun₂ (pathDeriv_bilin B hw hw i) t y
    rw [h6, h7, dotProduct_comm b, deriv_const_sub]
    ring
  have h6 : |a * deriv g a| ≤ c := abs_le.2 ⟨(hg4 a ha0).1, (hg4 a ha0).2.trans hc.le⟩
  rw [h5, abs_neg, abs_mul, abs_mul, abs_two]
  calc 2 * |w t y ⬝ᵥ b| * |deriv g a| * a = 2 * |w t y ⬝ᵥ b| * |a * deriv g a| := by
        rw [abs_mul, abs_of_nonneg ha0]
        ring
    _ ≤ 2 * (3 * (√a * D)) * c := by gcongr
    _ = 6 * D * c * √a := by ring

/-- **Currents off the zeros** are currents on all small forms. -/
theorem exists_isPositiveCurrent_of_forall [CompactSpace Y]
    (hw : IsSmoothFunctionFamily w) (hD : ∃ D, ∀ t y, derivSize e 1 w t y ≤ D)
    {T₀ : PathForm Y →ₗ[ℝ] ℝ}
    (h0 : ∀ (f : ℝ → Y → ℝ) (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothFunctionFamily f → (IsSmoothFunctionFamily fun t => formField e (α t)) →
      (∃ R, ∀ t, R ≤ |t| → f t = 0 ∧ α t = 0) →
      (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → f t y = 0 ∧ α t y = 0) →
        T₀ (.ofOneForm e f α) = 0)
    (h1 : ∀ θ : PathForm Y, θ.IsTest →
      (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) →
      (∀ t y, IsPositiveAt (w t y) (θ.1 t y) (θ.2 t y)) → 0 ≤ T₀ θ)
    (h2 : ∃ C, ∀ (s M : ℝ) (θ : PathForm Y), θ.IsTest → θ.IsBoundedBy w M →
      (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) →
      (∀ t ∉ Icc s (s + 1), θ.1 t = 0 ∧ θ.2 t = 0) → |T₀ θ| ≤ C * M) :
    ∃ T, IsPositiveCurrent e w T ∧ ∀ θ : PathForm Y, θ.IsTest →
      (∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) → T θ = T₀ θ := by
  obtain ⟨D, hD⟩ := hD
  have hpos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have hww : IsSmoothFunctionFamily fun t y => w t y ⬝ᵥ w t y :=
    isSmoothFunctionFamily_bilin (dotProductBilin ℝ ℝ (m := Fin 3) (A := ℝ)).toContinuousBilinearMap
      hw hw
  choose χ hχ hχ1 hχ0 hχ2 hχ3 using fun n : ℕ => exists_cutOff hw hD (hpos n)
  have hχ1' (n : ℕ) (t : ℝ) (y : Y) : |χ n t y| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hχ1 n t y).1], (hχ1 n t y).2⟩
  have hzero (n : ℕ) (θ : PathForm Y) : ∃ c > 0, ∀ t y, w t y ⬝ᵥ w t y < c →
      (cutOff (χ n) θ).1 t y = 0 ∧ (cutOff (χ n) θ).2 t y = 0 := by
    obtain ⟨c, hc, h⟩ := hχ0 n
    exact ⟨c, hc, fun t y hy => by simp [cutOff, h t y hy]⟩
  let V : Submodule ℝ (PathForm Y) :=
    { carrier := {θ | θ.IsTest ∧ ∃ M, θ.IsBoundedBy w M}
      add_mem' := fun ⟨h3, M, hM⟩ ⟨h4, M', hM'⟩ => ⟨h3.add h4, M + M', hM.add hM'⟩
      zero_mem' := ⟨⟨contMDiff_const, contMDiff_const, 0, fun _ _ => ⟨rfl, rfl⟩⟩, 0,
        fun t y => by simp⟩
      smul_mem' := fun c θ ⟨h3, M, hM⟩ => ⟨h3.cutOff (χ := fun _ _ => c) contMDiff_const, |c| * M,
        fun t y => by
          change ‖c • θ.1 t y‖ + ‖c • θ.2 t y‖ ≤ _
          rw [norm_smul, norm_smul, ← mul_add, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hM t y) (abs_nonneg c)⟩ }
  obtain ⟨T, hT⟩ := exists_linearMap_tendsto (hyperfilter ℕ) (V := V)
    (fun n => (T₀ ∘ₗ cutOff (χ n)) ∘ₗ V.subtype) fun ⟨θ, h3, M, hM⟩ => by
      obtain ⟨R, hR⟩ := h3.exists_eq_zero
      obtain ⟨C, hC⟩ := exists_abs_le_of_forall h2 R
      refine ⟨C * M, .of_forall fun n => hC M _ (h3.cutOff (hχ n)) (hM.cutOff (hχ1' n)) (hzero n θ)
        fun t ht => ?_⟩
      constructor <;> ext y k <;> simp [cutOff, hR t ht]
  replace hT (θ : PathForm Y) (h3 : θ.IsTest) (h4 : ∃ M, θ.IsBoundedBy w M) :
      Tendsto (fun n => T₀ (cutOff (χ n) θ)) (hyperfilter ℕ) (𝓝 (T θ)) := hT ⟨θ, h3, h4⟩
  refine ⟨T, ⟨fun f α hf hα h3 h4 h5 => ?_, fun θ h3 h4 h5 => ?_, ?_⟩, fun θ h3 h4 => ?_⟩
  · obtain ⟨R, hR⟩ := h3
    obtain ⟨C, hC⟩ := h4
    obtain ⟨C', hC'⟩ := exists_abs_le_of_forall h2 R
    have ha (k : Fin 3) : IsSmoothFunctionFamily fun t y => formField e (α t) y k :=
      contMDiff_pi_space.1 hα k
    have h6 (n : ℕ) : T₀ (cutOff (χ n) (ofOneForm e f α)) = -T₀ (derivWedge e (χ n) f α) := by
      obtain ⟨c, hc, h7⟩ := hχ0 n
      have h8 : T₀ (ofOneForm e (fun t y => χ n t y * f t y) fun t y => χ n t y • α t y) = 0 :=
        h0 _ _ ((hχ n).smul hf) ((hχ n).smul hα) ⟨R, fun t ht => ⟨by ext y; simp [hR t ht],
          by ext y; simp [hR t ht]⟩⟩ ⟨c, hc, fun t y hy => by simp [h7 t y hy]⟩
      rw [ofOneForm_smul he (hχ n) hf hα, map_add] at h8
      exact eq_neg_of_add_eq_zero_left h8
    have h7 (n : ℕ) : |T₀ (derivWedge e (χ n) f α)| ≤ C' * (24 * |C| * D * (1 / (n + 1))) := by
      have h8 (t : ℝ) (ht : R ≤ |t|) :
          (derivWedge e (χ n) f α).1 t = 0 ∧ (derivWedge e (χ n) f α).2 t = 0 := by
        have h9 (y : Y) : formField e (α t) y = 0 := by
          ext k
          simp [formField, hR t ht]
        constructor <;> ext y k <;> simp [derivWedge, (hR t ht).1, h9]
      refine hC' _ _ ⟨?_, ?_, R, h8⟩ (fun t y => ?_) ?_ h8
      · exact contMDiff_pi_space.2 fun k => (((hχ n).pathDeriv he none).smul (ha k)).sub
          (((hχ n).pathDeriv he (some k)).smul hf)
      · exact isSmoothFunctionFamily_bilin (crossProduct (R := ℝ)).toContinuousBilinearMap
          (contMDiff_pi_space.2 fun k => (hχ n).pathDeriv he (some k)) hα
      · have h9 : 0 ≤ w t y ⬝ᵥ w t y := Finset.sum_nonneg fun k _ => mul_self_nonneg (w t y k)
        refine (norm_derivWedge_le fun i => ?_).trans_eq (b := 4 * (|C| *
          (6 * D * (1 / (n + 1)) * √(w t y ⬝ᵥ w t y)))) (by ring)
        calc |pathDeriv e i (χ n) t y| * (|f t y| + ‖formField e (α t) y‖) ≤
              |pathDeriv e i (χ n) t y| * (|C| * (w t y ⬝ᵥ w t y)) :=
              mul_le_mul_of_nonneg_left ((hC t y).trans (mul_le_mul_of_nonneg_right
                (le_abs_self C) h9)) (abs_nonneg _)
          _ = |C| * (|pathDeriv e i (χ n) t y| * (w t y ⬝ᵥ w t y)) := by ring
          _ ≤ |C| * (6 * D * (1 / (n + 1)) * √(w t y ⬝ᵥ w t y)) :=
              mul_le_mul_of_nonneg_left (hχ3 n i t y) (abs_nonneg C)
      · obtain ⟨c, hc, h9⟩ := hχ0 n
        refine ⟨c, hc, fun t y hy => ?_⟩
        have h10 (i : Option (Fin 3)) : pathDeriv e i (χ n) t y = 0 := by
          refine (pathDeriv_congr (g := fun _ _ => 0) ?_ i).trans (by simp [pathDeriv_const])
          exact ((hww.continuous.tendsto (t, y)).eventually_lt_const hy).mono fun p hp => h9 _ _ hp
        constructor <;> ext k <;> simp [derivWedge, h10, cross_apply_eq]
    refine tendsto_nhds_unique (hT _ (isTest_ofOneForm he hf hα ⟨R, hR⟩) h5) ?_
    simp only [h6]
    have h8 : Tendsto (fun n : ℕ => C' * (24 * |C| * D * (1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (24 * |C| * D)).const_mul C'
    simpa using ((squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (h7 n)) h8).mono_left
      Nat.hyperfilter_le_atTop).neg
  · refine ge_of_tendsto' (hT θ h3 h4) fun n => h1 _ (h3.cutOff (hχ n)) (hzero n θ) fun t y =>
      (h5 t y).smul (hχ1 n t y).1
  · obtain ⟨C, hC⟩ := h2
    refine ⟨C, fun s M θ h3 h4 h5 => le_of_tendsto' (hT θ h3 ⟨M, h4⟩).abs fun n =>
      hC s M _ (h3.cutOff (hχ n)) (h4.cutOff (hχ1' n)) (hzero n θ) fun t ht => ?_⟩
    constructor <;> ext y k <;> simp [cutOff, h5 t ht]
  · obtain ⟨c, hc, h5⟩ := h4
    refine tendsto_nhds_unique (hT θ h3 (h3.exists_isBoundedBy hc h5))
      (tendsto_const_nhds.congr' ?_)
    have h6 : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < c :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hc
    filter_upwards [Nat.hyperfilter_le_atTop h6] with n hn
    refine congrArg T₀ (Prod.ext ?_ ?_) <;> ext t y k <;>
      rcases lt_or_ge (w t y ⬝ᵥ w t y) c with h | h
    · simp [cutOff, h5 t y h]
    · simp [cutOff, hχ2 n t y (hn.le.trans h)]
    · simp [cutOff, h5 t y h]
    · simp [cutOff, hχ2 n t y (hn.le.trans h)]

end SeibergWitten.MovingPath
