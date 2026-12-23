/-
The averaged homotopies of the translations near the diagonal of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalWidthTerm

/-!
# The averaged homotopies of the translations

The velocity of a translation by a multiple of the width is the width over the order of the
heights times a tame one, and the translated velocities of feet and width are tame at the moved
feet, whose scale is that of the feet up to a constant.  So the homotopies of a form small of
exponent one at the centre heights are small of exponent two.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_abs_mollifyHomotopy_le`
-/

open Set Filter Function Manifold Metric MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → E} {κ : E → F}
  {O O' : Set (E × E)} {V : Set F} {ρ ρ₀ L : ℝ}
  (hmove : ∀ v ∈ O', ∀ w ∈ Icc 0 ρ, ∀ ξ : F × F,
    ‖ξ‖ ≤ 1 → (κ v.1 + w • ξ.1 ∈ V ∧ κ v.2 + w • ξ.2 ∈ V ∧ movedFeet g κ v w ξ ∈ O) ∧
    ‖(movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2 - (v.1 - v.2)‖ ≤ L * w ∧
    ∀ (u : E × E) (b lam : ℝ), ‖movedVelocity g κ v w ξ u b‖ ≤ L * (‖u‖ + |b|) ∧
      ‖(movedVelocity g κ v w ξ u b).1 - (movedVelocity g κ v w ξ u b).2 -
          lam • ((movedFeet g κ v w ξ).1 - (movedFeet g κ v w ξ).2)‖ ≤
        L * (windowScale v w * ‖u‖ + ‖u.1 - u.2 - lam • (v.1 - v.2)‖ + |b - lam * w| +
          |lam| * windowScale v w ^ 2))
  {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {e : (F × F) × ℝ → ((F × F) × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  (he : ∀ y ∈ V ×ˢ V, ∀ t ∈ Ioc 0 ρ₀, ∀ W : Fin (q + 1) → (F × F) × ℝ, e (y, t) W =
    D ((g y.1, g y.2), centreHeights t) fun i =>
      ((fderiv ℝ g y.1 (W i).1.1, fderiv ℝ g y.2 (W i).1.2), (W i).2 • centreHeights 1))

variable [MeasurableSpace F] {μ : Measure (F × F)} {φ : F × F → ℝ} {Mφ : ℝ}

include hmove he in
omit [MeasurableSpace F] in
/-- The homotopy of one translation, from a bound of the form on tame velocities. -/
theorem translation_value_le {C G B : ℝ} {v : E × E} {w τ : ℝ} {ξ : F × F}
    {U : Fin q → (E × E) × ℝ} (hL : 1 ≤ L) (hw : w ∈ Ioc 0 ρ) (hw' : w ≤ ρ₀)
    (hS : windowScale v w ≤ 1) (hv : v ∈ O') (hU : IsFootTame C v w U)
    (hσ : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1) (hξ : ‖ξ‖ ≤ 1)
    (hG : |deriv Real.smoothTransition τ| ≤ |G|)
    (hD : ∀ v' ∈ O, ‖v'.1 - v'.2‖ ≤ ‖v.1 - v.2‖ + L * w →
      windowScale v w ≤ (L + 1) * windowScale v' w →
      windowScale v' w ≤ (L + 1) * windowScale v w →
      ∀ η : E × E, ‖η‖ ≤ 4 * L * |C| + |C| + |G| * L + L + 1 →
      ∀ (β : Fin q → E × E) (b lam : Fin q → ℝ),
        (∀ i, ‖β i‖ ≤ 4 * L * |C| + |C| + |G| * L + L + 1 ∧
          |lam i| * √(windowScale v w) ≤ 4 * L * |C| + |C| + |G| * L + L + 1 ∧
          ‖(β i).1 - (β i).2 - lam i • (v'.1 - v'.2)‖ ≤
            (4 * L * |C| + |C| + |G| * L + L + 1) * windowScale v w ∧
          |b i - lam i * w| ≤ (4 * L * |C| + |C| + |G| * L + L + 1) * heightOrder v w) →
        |D (v', centreHeights w) (Fin.cons (w • η, 0) fun i => (β i, b i • centreHeights 1))| ≤ B) :
    |e (translationPath ξ (((κ v.1, κ v.2), w), τ))
      (fun i => fderiv ℝ (translationPath ξ) (((κ v.1, κ v.2), w), τ)
        (Fin.cons (α := fun _ => ((F × F) × ℝ) × ℝ) (0, 1)
          (fun j => (((fderiv ℝ κ v.1 (U j).1.1, fderiv ℝ κ v.2 (U j).1.2), (U j).2), 0)) i))| ≤
      B := by
  set σ := Real.smoothTransition τ
  set σ' := deriv Real.smoothTransition τ with hσ'
  have hσw : σ * w ∈ Icc 0 ρ :=
    ⟨mul_nonneg hσ.1 hw.1.le, (mul_le_of_le_one_left hw.1.le hσ.2).trans hw.2⟩
  obtain ⟨⟨hV₁, hV₂, hOξ⟩, hdist, hvel⟩ := hmove v hv _ hσw ξ hξ
  choose lam hlam hlamw hβn hβd using exists_movedVelocity_tame hmove hv hw hS hσ
    (zero_le_one.trans hL) hξ hU
  set y' : F × F := (κ v.1, κ v.2) + (σ * w) • ξ with hy'
  set v' := movedFeet g κ v (σ * w) ξ with hv'
  have hdA : |‖v'.1 - v'.2‖ - ‖v.1 - v.2‖| ≤ L * w :=
    ((abs_norm_sub_norm_le _ _).trans hdist).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hw.1.le hσ.2) (zero_le_one.trans hL))
  rw [abs_le] at hdA
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  set η : E × E := σ' • movedVelocity g κ v (σ * w) ξ 0 1 with hη
  set β : Fin q → E × E := fun i => movedVelocity g κ v (σ * w) ξ (U i).1 (σ * (U i).2) with hβ
  have hηn : ‖η‖ ≤ |G| * L := by
    rw [hη, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hG (by simpa using (hvel 0 1 0).1) (norm_nonneg _) (abs_nonneg G)
  have h4 : 4 * L * C ≤ 4 * L * |C| :=
    mul_le_mul_of_nonneg_left (le_abs_self C) (by linarith)
  have hG0 : 0 ≤ |G| * L := by positivity
  have hCa : 0 ≤ 4 * L * |C| := by positivity
  have hS0 := (windowScale_pos (v := v) hw.1).le
  have h := hD v' hOξ (by linarith [hdA.2])
    (by
      show ‖v.1 - v.2‖ + w ≤ (L + 1) * (‖v'.1 - v'.2‖ + w)
      nlinarith [norm_nonneg (v'.1 - v'.2)])
    (by
      show ‖v'.1 - v'.2‖ + w ≤ (L + 1) * (‖v.1 - v.2‖ + w)
      nlinarith [norm_nonneg (v.1 - v.2)])
    η (hηn.trans (by linarith [abs_nonneg C])) β (fun i => (U i).2) lam fun i =>
      ⟨(hβn i).trans (by linarith [abs_nonneg C]),
        (hlam i).trans (by linarith [le_abs_self C]),
        (hβd i).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hS0),
        (hlamw i).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C])
          (heightOrder_pos hw.1).le)⟩
  rw [show translationPath ξ (((κ v.1, κ v.2), w), τ) = (y', w) by
      rw [translationPath_apply, widthTranslation_apply, smul_smul, mul_comm w],
    he y' ⟨hV₁, hV₂⟩ w ⟨hw.1, hw'⟩]
  refine (le_of_eq ?_).trans h
  refine congrArg abs (congrArg (D (v', centreHeights w)) (funext (Fin.cases ?_ fun i => ?_)))
  · rw [Fin.cons_zero, Fin.cons_zero, fderiv_translationPath_apply]
    simp [hη, movedVelocity, hy', smul_smul, ← hσ']
  · rw [Fin.cons_succ, Fin.cons_succ, fderiv_translationPath_apply]
    simp [hβ, movedVelocity, hy', smul_smul, mul_comm σ, σ]

include hmove he in
/-- **The averaged homotopies are small of exponent two.** -/
theorem exists_abs_mollifyHomotopy_le (hD : IsDiagonalSmall O wrongHeights 1 D)
    (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀) (hL : 1 ≤ L)
    (hφ : ∀ ξ, |φ ξ| ≤ Mφ) (hsupp : ∀ ξ, φ ξ ≠ 0 → ‖ξ‖ < 1)
    (hball : MeasurableSet (ball (0 : F × F) 1)) (hμ : μ (ball 0 1) ≠ ⊤)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ v ∈ O', ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      ∀ U : Fin q → (E × E) × ℝ, IsFootTame C v w U →
        |mollifyHomotopy φ μ e ((κ v.1, κ v.2), w)
            fun i => ((fderiv ℝ κ v.1 (U i).1.1, fderiv ℝ κ v.2 (U i).1.2), (U i).2)| ≤
          ε * (w / heightOrder v w) ^ 2 := by
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  set K := 4 * L * |C| + |C| + |G| * L + L + 1 with hKd
  have hMφ : 0 ≤ Mφ := (abs_nonneg _).trans (hφ 0)
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  set T := Mφ * μ.real (ball 0 1) + 1
  have hT : 0 < T := by positivity
  obtain ⟨r₀, hr₀, hb⟩ := hD.exists_translation_le hK (ε := ε / T) (by positivity)
  set r := min (min (r₀ / (L + 1)) (1 / (2 * (L + 1)))) (min ρ ρ₀)
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (lt_min hρ hρ₀)
  refine ⟨r, hr, fun v hv hd w hw U hU => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  have hrr : r ≤ r₀ / (L + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 / (2 * (L + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hrr hr1
  have hwρ : w ∈ Ioc 0 ρ := ⟨hw0, hwr.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hwρ₀ : w ≤ ρ₀ := hwr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : r ≤ 1 / 2 := by nlinarith
  have hS1 : windowScale v w ≤ 1 := by
    rw [windowScale]
    linarith
  set γ := w / heightOrder v w
  set B := ε / T * γ ^ 2
  have hB : 0 ≤ B := mul_nonneg (by positivity) (sq_nonneg γ)
  refine (abs_integral_apply_le (g := (ball (0 : F × F) 1).indicator fun _ => Mφ * B)
    ((integrable_indicator_iff hball).2 (integrableOn_const hμ))
    (indicator_nonneg fun ξ _ => mul_nonneg hMφ hB) _ (Eventually.of_forall fun ξ => ?_)).trans ?_
  swap
  · rw [integral_indicator hball, setIntegral_const, smul_eq_mul,
      show μ.real (ball 0 1) * (Mφ * B) = ε * γ ^ 2 * (Mφ * μ.real (ball 0 1) / T) by ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hT).2 (lt_add_one _).le)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul]
  by_cases hξ0 : φ ξ = 0
  · rw [hξ0, abs_zero, zero_mul]
    exact indicator_nonneg (fun ξ _ => mul_nonneg hMφ hB) _
  rw [indicator_of_mem (mem_ball_zero_iff.2 (hsupp ξ hξ0))]
  refine mul_le_mul (hφ ξ) ?_ (abs_nonneg _) hMφ
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (abs_integral_apply_le (g := fun _ => B) (integrable_const _) (fun _ => hB) _
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_))).trans_eq ?_
  swap
  · simp
  have hσ : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hG' : |deriv Real.smoothTransition τ| ≤ |G| :=
    ((Real.norm_eq_abs _).symm.le.trans (hG τ ⟨hτ.1.le, hτ.2⟩)).trans (le_abs_self G)
  have hLK : L + 1 ≤ K := by
    rw [hKd]
    linarith [abs_nonneg C, mul_nonneg (zero_le_one.trans hL) (abs_nonneg C),
      mul_nonneg (abs_nonneg G) (zero_le_one.trans hL)]
  rw [timeInsertion_apply]
  exact translation_value_le hmove he hL hwρ hwρ₀ hS1 hv hU hσ (hsupp ξ hξ0).le hG'
    fun v' hv' hd' h₁ h₂ η hη β b lam hβ => hb v v' hv' (hd'.trans (by nlinarith)) w
      ⟨hw0, by nlinarith⟩
      (h₁.trans (mul_le_mul_of_nonneg_right hLK (windowScale_pos hw0).le))
      (h₂.trans (mul_le_mul_of_nonneg_right hLK (windowScale_pos hw0).le)) hS1 η hη β b lam hβ

end QuantisationTheory.BVBFV.SeamRegularisation

end
