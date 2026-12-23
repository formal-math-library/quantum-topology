/-
The part of type `(0, 2)` of the curvature for the standard structure near a thin sheet of zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.Curvature
import Canon.Lemmas.SeibergWitten.VortexPosition.ThinSheet

/-!
# The torsion near the axis

The part of type `(0, 2)` of the curvature of a vortex section is small for an almost complex
structure that is standard on the axis. Near a thin sheet of zeros we compare it with the one for
the standard structure: up to a small error the difference is that for the two-form of the zeros.

## Main definition

* `SeibergWitten.VortexPosition.defect`: the sum of the curvature and the two-form of the zeros.

## Main result

* `SeibergWitten.VortexPosition.exists_abs_integral_axisCutoff_pullback_le`.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.VortexPosition

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}

/-- Bounds for the coefficients of the almost complex structure. -/
theorem IsAlongAxis.norm_fderiv_apply_le (h : IsAlongAxis J K) {p : ℂ × ℂ} (hp : p ∈ ball 0 2)
    (β : ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ) : ‖fderiv ℝ (fun q => β (J q x)) p‖ ≤ |K| * (‖β‖ * ‖x‖) ∧
      ‖iteratedFDeriv ℝ 2 (fun q => β (J q x)) p‖ ≤ |K| * (‖β‖ * ‖x‖) := by
  let L : (ℂ × ℂ →L[ℝ] ℂ × ℂ) →L[ℝ] ℝ := β.comp (.apply ℝ (ℂ × ℂ) x)
  have hL : ‖L‖ ≤ ‖β‖ * ‖x‖ := L.opNorm_le_bound (by positivity) fun A => by
    refine (β.le_opNorm _).trans ?_
    rw [mul_assoc, mul_comm ‖x‖]
    gcongr
    exact A.le_opNorm x
  have hJ := h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hp)
  have h1 (i : ℕ) {M : ℝ} (hM : ‖iteratedFDeriv ℝ i J p‖ ≤ M) :
      ‖iteratedFDeriv ℝ i (fun q => β (J q x)) p‖ ≤ M * (‖β‖ * ‖x‖) := by
    refine (L.norm_iteratedFDeriv_comp_left hJ (WithTop.coe_le_coe.2 le_top)).trans ?_
    have := (norm_nonneg _).trans hM
    rw [mul_comm]
    gcongr
  constructor
  · rw [← norm_iteratedFDeriv_one]
    exact h1 1 (by
      rw [norm_iteratedFDeriv_one]
      exact h.isNearlyStandard.norm_fderiv_le isOpen_ball hp)
  · exact h1 2 ((h.norm_iteratedFDeriv_le p hp).trans (le_abs_self K))

/-- The structure is near the standard one. -/
theorem IsAlongAxis.norm_sub_smul_le (h : IsAlongAxis J K) {p : ℂ × ℂ} (hp : p ∈ ball 0 2)
    (x : ℂ × ℂ) : ‖J p x - I • x‖ ≤ |K| * ‖p.2‖ * ‖x‖ := by
  have hp1 : ‖p.1‖ < 2 := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp)
  have h1 := (J p - J (p.1, 0)).le_of_opNorm_le (h.isNearlyStandard.norm_sub_le p (p.1, 0) hp
    (mem_ball_zero_iff.2 (by simpa using hp1))) x
  have h2 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  rw [sub_apply, h.apply_eq p.1 hp1, h2] at h1
  refine h1.trans ?_
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  gcongr
  exact le_abs_self K

/-- The coefficients of the pullback of a two-form by the structure. -/
theorem IsAlongAxis.coefficient_le (h : IsAlongAxis J K) (β γ : ℂ × ℂ →L[ℝ] ℝ) (x y : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (fun p => β (J p x) * γ (J p y) - β (I • x) * γ (I • y)) (ball 0 2) ∧
      ∀ p ∈ ball 0 2, |β (J p x) * γ (J p y) - β (I • x) * γ (I • y)| ≤
          (4 * |K| + 2 * K ^ 2) * (‖β‖ * ‖x‖ * (‖γ‖ * ‖y‖)) * ‖p.2‖ ∧
        ‖fderiv ℝ (fun p => β (J p x) * γ (J p y) - β (I • x) * γ (I • y)) p‖ ≤
          (4 * |K| + 2 * K ^ 2) * (‖β‖ * ‖x‖ * (‖γ‖ * ‖y‖)) ∧
        ‖iteratedFDeriv ℝ 2 (fun p => β (J p x) * γ (J p y) - β (I • x) * γ (I • y)) p‖ ≤
          (4 * |K| + 2 * K ^ 2) * (‖β‖ * ‖x‖ * (‖γ‖ * ‖y‖)) := by
  have hs (β : ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => β (J p x)) (ball 0 2) :=
    β.contDiff.comp_contDiffOn (h.contDiffOn.clm_apply contDiffOn_const)
  refine ⟨((hs β x).mul (hs γ y)).sub contDiffOn_const, fun p hp => ?_⟩
  have h1 {β : ℂ × ℂ →L[ℝ] ℝ} {x : ℂ × ℂ} : |β (J p x)| ≤ 2 * (‖β‖ * ‖x‖) := by
    refine (β.le_opNorm _).trans ?_
    have := h.isNearlyStandard.norm_apply_le hp x
    have h2 : ‖J p x‖ ≤ 2 * ‖x‖ := by linarith [norm_nonneg x]
    calc _ ≤ ‖β‖ * (2 * ‖x‖) := by gcongr
      _ = _ := by ring
  obtain ⟨hβ1, hβ2⟩ := h.norm_fderiv_apply_le hp β x
  obtain ⟨hγ1, hγ2⟩ := h.norm_fderiv_apply_le hp γ y
  set b := ‖β‖ * ‖x‖
  set c := ‖γ‖ * ‖y‖
  have hK2 : 0 ≤ K ^ 2 * (b * c) := by positivity
  have hK3 : 0 ≤ |K| * (b * c) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : β (J p x) * γ (J p y) - β (I • x) * γ (I • y) =
        β (J p x - I • x) * γ (J p y) + β (I • x) * γ (J p y - I • y) := by
      rw [map_sub, map_sub]
      ring
    have h2 (β : ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ) :
        |β (J p x - I • x)| ≤ |K| * ‖p.2‖ * (‖β‖ * ‖x‖) := by
      refine (β.le_opNorm _).trans ?_
      calc _ ≤ ‖β‖ * (|K| * ‖p.2‖ * ‖x‖) := by gcongr; exact h.norm_sub_smul_le hp x
        _ = _ := by ring
    have h3 : |β (I • x)| ≤ b := by
      refine (β.le_opNorm _).trans_eq ?_
      rw [norm_smul, norm_I, one_mul]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ |K| * ‖p.2‖ * b * (2 * c) + b * (|K| * ‖p.2‖ * c) := by
          gcongr
          exacts [h2 β x, h1, h2 γ y]
      _ = 3 * |K| * (b * c) * ‖p.2‖ := by ring
      _ ≤ _ := by
        gcongr ?_ * _
        linarith
  · rw [fderiv_sub_const, fderiv_fun_mul
      ((hs β x).contDiffAt (isOpen_ball.mem_nhds hp) |>.differentiableAt (by simp))
      ((hs γ y).contDiffAt (isOpen_ball.mem_nhds hp) |>.differentiableAt (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ 2 * b * (|K| * c) + 2 * c * (|K| * b) := by gcongr <;> exact h1
      _ ≤ _ := by linarith
  · rw [← norm_fderiv_fderiv, show fderiv ℝ (fun p => β (J p x) * γ (J p y) -
      β (I • x) * γ (I • y)) = fderiv ℝ fun p => β (J p x) * γ (J p y) from
        funext fun q => fderiv_sub_const _, norm_fderiv_fderiv]
    refine (norm_iteratedFDeriv_two_mul_le isOpen_ball (hs β x) (hs γ y) hp).trans ?_
    calc _ ≤ 2 * b * (|K| * c) + 2 * (|K| * b) * (|K| * c) + |K| * b * (2 * c) := by
          gcongr <;> exact h1
      _ = _ := by
        rw [← sq_abs K]
        ring

/-- The sum of the curvature and the two-form of the zeros as a bilinear form. -/
def defect (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) :
    LinearMap.BilinForm ℝ (ℂ × ℂ) :=
  LinearMap.mk₂ ℝ
    (fun x y => 2 * π * windingForm w A p ![x, y] + connectionCurvature A p x y)
    (fun x x' y => by
      simp only [connectionCurvature, ← twoForm_apply, map_add, LinearMap.add_apply, add_apply]
      ring)
    (fun c x y => by
      simp only [connectionCurvature, ← twoForm_apply, map_smul, LinearMap.smul_apply, smul_apply,
        smul_eq_mul]
      ring)
    (fun x y y' => by
      simp only [connectionCurvature, ← twoForm_apply, map_add, add_apply]
      ring)
    (fun c x y => by
      simp only [connectionCurvature, ← twoForm_apply, map_smul, smul_apply, smul_eq_mul]
      ring)

theorem defect_apply (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p x y : ℂ × ℂ) :
    defect w A p x y = 2 * π * windingForm w A p ![x, y] + connectionCurvature A p x y := rfl

/-- The values of the two-form of the zeros are continuous. -/
theorem continuousOn_windingForm {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U) (x y : ℂ × ℂ) :
    ContinuousOn (fun p => windingForm w A p ![x, y]) U :=
  (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp_continuousOn
    (contDiffOn_windingForm hU hw hA).continuousOn

variable {k : ℂ → ℝ}

/-- **The curvature and the two-form of the zeros**: the change of the structure. -/
theorem exists_abs_integral_axisCutoff_pullback_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 ≤ C ∧ ∀ {J r σ w A},
      IsThinSheet J K r σ w A → ∀ x y, |∫ p, axisCutoff k (σ ^ 3) p *
        (defect w A p (J p x) (J p y) - defect w A p (I • x) (I • y))| ≤ C * σ ^ 6 * ‖x‖ * ‖y‖ := by
  obtain ⟨C, hC, hweak⟩ := exists_abs_integral_axisCutoff_mul_le K hk hc hk1
  let b := Module.finBasis ℝ (ℂ × ℂ)
  let β (i : Fin (Module.finrank ℝ (ℂ × ℂ))) : ℂ × ℂ →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, ∑ j, C * (4 * |K| + 2 * K ^ 2) * (‖β i‖ * ‖b i‖) * (‖β j‖ * ‖b j‖), by positivity,
    fun {J r σ w A} h x y => ?_⟩
  have hexp (B : LinearMap.BilinForm ℝ (ℂ × ℂ)) (x y : ℂ × ℂ) :
      B x y = ∑ i, ∑ j, β i x * β j y * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, β,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hσ := h.pos
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le (by linarith [h.lt_one])
  have hsup := tsupport_axisCutoff_subset_ball hk1 hs hs1
  let c (i j) (p : ℂ × ℂ) : ℝ := β i (J p x) * β j (J p y) - β i (I • x) * β j (I • y)
  have hcij (i j) := h.isAlongAxis.coefficient_le (β i) (β j) x y
  have h1 (p : ℂ × ℂ) : axisCutoff k (σ ^ 3) p *
      (defect w A p (J p x) (J p y) - defect w A p (I • x) (I • y)) =
        ∑ i, ∑ j, axisCutoff k (σ ^ 3) p * c i j p * defect w A p (b i) (b j) := by
    rw [hexp _ (J p x), hexp _ (I • x), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi (i j) : Integrable fun p => axisCutoff k (σ ^ 3) p * c i j p *
      defect w A p (b i) (b j) :=
    integrable_mul_of_tsupport_subset (contDiff_smul_of_tsupport_subset (contDiff_axisCutoff hk)
      isOpen_ball hsup (hcij i j).1).continuous (hasCompactSupport_axisCutoff hs hc).mul_right
        (tsupport_mul_subset_left.trans hsup) ((continuousOn_const.mul (continuousOn_windingForm
          isOpen_ball h.isNearAxis.isVortexSection.contDiffOn
          h.isNearAxis.isVortexSection.contDiffOn_form _ _)).add (contDiffOn_connectionCurvature
            isOpen_ball h.isNearAxis.isVortexSection.contDiffOn_form _ _).continuousOn)
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (hweak h (hcij i j).1 (hcij i j).2 (b i) (b j)).trans_eq (by ring)

end SeibergWitten.VortexPosition
