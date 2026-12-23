/-
The explicit field along a holomorphic curve for a perturbation of variable length.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldError
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumBounds

/-!
# Perturbations of variable length

The explicit field along a holomorphic curve nearly solves the Seiberg-Witten equations for a large
multiple of a field `v` of length one.  For `μ v`, with a positive function `μ`, the spinor of a
vacuum is multiplied by the root of `μ`, and the connection changes by the gradient of `log μ`.  If
`μ` is one on the curve, up to second order, the error of the explicit field is as small as before.

## Main definition

* `SeibergWitten.VortexSurface.strengthForm`: the change of the connection.

## Main results

* `SeibergWitten.VortexSurface.pathDirac_strength`: the Dirac equation.
* `SeibergWitten.VortexSurface.exists_hasBoundedDerivs_strengthCurvature`: the curvature of vacua.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_pathError_strength_le`: the error.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The change of the connection of a vacuum if the perturbation has the length `μ` instead of
one. -/
def strengthForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)
    (μ : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  imQ (v t y) * pathGradient e (fun s z => Real.log (μ s z)) t y

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {A Q φ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- The curvature of a sum of one-forms. -/
theorem pathCurvature_add
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A p.1 p.2) (t, y))
    (hQ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => Q p.1 p.2) (t, y)) :
    pathCurvature he u (fun s z => A s z + Q s z) t y =
      pathCurvature he u A t y + pathCurvature he u Q t y - pathCurvature he u 0 t y := by
  have h0 : pathGradient e (fun _ _ => (1 / 2 : ℝ)) t y = 0 := by
    simp [pathGradient, pathDeriv_const]
  have h1 {P P' : ℝ → Y → ℍ[ℝ]}
      (hP : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P p.1 p.2) (t, y))
      (hP' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P' p.1 p.2)
        (t, y)) :
      pathCurvature he u (fun s z => (1 / 2 : ℝ) • (P s z + P' s z)) t y =
        (1 / 2 : ℝ) • (pathCurvature he u P t y + pathCurvature he u P' t y) := by
    have h2 := pathCurvature_add_smul (he := he) (u := u) (c := fun _ _ => 1 / 2) hP hP'
      mdifferentiableAt_const
    rw [h0, zero_mul, Quaternion.im_zero, sub_zero] at h2
    refine Eq.trans (congrArg (fun f => pathCurvature he u f t y)
      (funext fun s => funext fun z => ?_)) (h2.trans ?_) <;> module
  have hA2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => (2 : ℝ) • A p.1 p.2) (t, y) := hA.const_smul (2 : ℝ)
  have hQ2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => (2 : ℝ) • Q p.1 p.2) (t, y) := hQ.const_smul (2 : ℝ)
  have h2 := h1 (P := fun s z => (2 : ℝ) • A s z) (P' := fun s z => (2 : ℝ) • Q s z) hA2 hQ2
  have h3 := h1 (P := fun s z => (2 : ℝ) • A s z) (P' := 0) hA2 mdifferentiableAt_const
  have h4 := h1 (P := fun s z => (2 : ℝ) • Q s z) (P' := 0) hQ2 mdifferentiableAt_const
  simp only [Pi.zero_apply, add_zero, ← smul_add, smul_smul, one_div,
    inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] at h2 h3 h4
  rw [h2, h3, h4]
  module

/-- The Dirac equation for a perturbation of variable length. -/
theorem pathDirac_strength
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => μ p.1 p.2)
    (hμ0 : ∀ t y, 0 < μ t y)
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y)) :
    pathDirac he u (fun s z => A s z + strengthForm e v μ s z) (fun s z => √(μ s z) • φ s z) t y =
      √(μ t y) • (pathDirac he u A φ t y + (1 / 2 : ℝ) •
        (star (pathGradient e (fun s z => Real.log (μ s z)) t y) *
          (φ t y + imQ (v t y) * φ t y * imQ (direction he u y)))) := by
  have hμ1 := hμ.mdifferentiableAt (x := (t, y)) (by simp)
  have h1 (w : ℍ[ℝ]) : pathDeriv e (fun s z => √(μ s z)) t y w =
      √(μ t y) / 2 * pathDeriv e (fun s z => Real.log (μ s z)) t y w := by
    have h0 := (hμ0 t y).ne'
    have h2 := pathDeriv_comp (e := e) hμ1 (Real.hasDerivAt_sqrt h0).differentiableAt w
    have h3 := pathDeriv_comp (e := e) hμ1 (Real.hasDerivAt_log h0).differentiableAt w
    rw [h2, h3, (Real.hasDerivAt_sqrt h0).hasFDerivAt.fderiv,
      (Real.hasDerivAt_log h0).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have h4 := Real.sqrt_pos.2 (hμ0 t y)
    have h5 := Real.mul_self_sqrt (hμ0 t y).le
    field_simp
    rw [sq, h5]
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => √(μ p.1 p.2)) (t, y) :=
    (Real.hasDerivAt_sqrt (hμ0 t y).ne').differentiableAt.mdifferentiableAt.comp (t, y) hμ1
  rw [pathDirac_eq_sub A, pathDirac_smul h2 hφ, pathGradient_eq_smul h1, add_sub_cancel_left,
    strengthForm, star_mul, star_imQ, Quaternion.star_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, mul_neg, neg_mul, smul_add, smul_neg,
    smul_smul, mul_assoc]
  module

/-- The vector of a corrected spinor. -/
private theorem norm_correctedSpinor_mul_sub_le {κ ρ Q T S : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ)
    {v n d : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hd : ‖imQ d‖ ≤ Q) {φ : ℍ[ℝ]}
    (hφ : ‖φ‖ ≤ S * ρ)
    (hT : ‖φ * imQ n * star φ - (2 * κ * ρ ^ 2) • imQ v‖ ≤ T) :
    ‖(φ - (4 * κ * ρ ^ 2)⁻¹ • (imQ d * imQ v * φ)) * imQ n *
        star (φ - (4 * κ * ρ ^ 2)⁻¹ • (imQ d * imQ v * φ)) - (2 * κ * ρ ^ 2) • imQ v - imQ d‖ ≤
      (1 + Q / (2 * κ)) * T + Q ^ 2 * S ^ 2 / (4 * κ) ^ 2 * ρ⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hd
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (4 * κ * ρ ^ 2)⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hε1 : 2 * ε * (2 * κ * ρ ^ 2) = 1 := by rw [hε]; field_simp; norm_num
  rw [← hε, mul_imQ_mul_star_sub hv n d φ hε1]
  have hv2 := norm_imQ hv
  have hφ2 : ‖φ * imQ n * star φ‖ ≤ (S * ρ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_star, norm_imQ hn, mul_one, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hφ 2
  generalize φ * imQ n * star φ = W at hT hφ2 ⊢
  generalize imQ d = d at hd
  have h1 : ‖d * imQ v * (W - (2 * κ * ρ ^ 2) • imQ v) +
      (W - (2 * κ * ρ ^ 2) • imQ v) * imQ v * d‖ ≤ 2 * (Q * T) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hv2, mul_one, mul_one, mul_comm _ ‖d‖, ← two_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hd hT (norm_nonneg _) hQ) zero_le_two
  have h2 : ‖d * imQ v * W * imQ v * d‖ ≤ Q ^ 2 * (S * ρ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hv2, mul_one, mul_one, mul_right_comm, ← sq]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd 2) hφ2 (norm_nonneg _) (sq_nonneg Q)
  have h3 := norm_add_le_of_le (norm_sub_le_of_le hT ((norm_smul_le ε _).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))) ((norm_smul_le (ε ^ 2) _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
  refine (h3.trans' (le_of_eq (congrArg _ ?_))).trans ?_
  · abel
  · rw [Real.norm_of_nonneg hε0, Real.norm_of_nonneg (sq_nonneg ε)]
    have h4 : ε ≤ (4 * κ)⁻¹ := by
      rw [hε]
      exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ))
    have h5 : ε ^ 2 * (Q ^ 2 * (S * ρ) ^ 2) = Q ^ 2 * S ^ 2 / (4 * κ) ^ 2 * ρ⁻¹ ^ 2 := by
      rw [hε]
      field_simp
    have h6 : ρ⁻¹ ^ 2 ≤ ρ⁻¹ :=
      pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hρ) two_ne_zero
    have h7 : ε * (2 * (Q * T)) ≤ Q / (2 * κ) * T := by
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
      field_simp
      norm_num
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ Q ^ 2 * S ^ 2 / (4 * κ) ^ 2 by positivity)
    rw [h5]
    linarith

section Bounds

variable {m : ℝ}

include he in
/-- Smooth functions of functions with bounded derivatives that are larger than a positive
constant. -/
theorem HasBoundedDerivs.comp_of_pos {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y) {F : ℝ → W}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) : HasBoundedDerivs e fun t y => F (μ t y) := by
  let w (x : ℝ) : ℝ := Real.smoothTransition (2 * x / m - 1)
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 (x : ℝ) : 0 < w x * x + (1 - w x) := by
    rcases le_or_gt x 0 with hx | hx
    · have h2 : w x = 0 := Real.smoothTransition.zero_of_nonpos (by
        have := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hx) hm.le
        linarith)
      simp [h2]
    · rcases (Real.smoothTransition.nonneg (2 * x / m - 1)).eq_or_lt with h2 | h2
      · simp [w, ← h2]
      · have h3 : w x ≤ 1 := Real.smoothTransition.le_one _
        have h4 : 0 < w x * x := mul_pos h2 hx
        linarith
  have h2 : (fun t y => F (μ t y)) = fun t y => F (w (μ t y) * μ t y + (1 - w (μ t y))) := by
    funext t y
    have h3 : w (μ t y) = 1 := Real.smoothTransition.one_of_one_le (by
      have := (one_le_div hm).2 (hμm t y)
      rw [mul_div_assoc]
      linarith)
    rw [h3, one_mul, sub_self, add_zero]
  rw [h2]
  exact hμ.comp he (Φ := fun x => F (w x * x + (1 - w x))) (hF.comp_contDiff
    ((hw.mul contDiff_id).add (contDiff_const.sub hw)) h1)

include he in
/-- The change of the connection has bounded derivatives. -/
theorem hasBoundedDerivs_strengthForm (hv : HasBoundedDerivs e v) (hμ : HasBoundedDerivs e μ)
    (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y) : HasBoundedDerivs e (strengthForm e v μ) := by
  have h1 := hμ.comp_of_pos (he := he) hm hμm (F := Real.log)
    (contDiffOn_id.log fun x hx => (Set.mem_Ioi.1 hx).ne')
  have h2 (k : Fin 4) : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 4 → ℝ) => x.2 k :=
    (contDiff_apply ℝ ℝ k).comp contDiff_snd
  exact (hv.prodMk he (HasBoundedDerivs.pi he fun k => h1.pathDeriv he k)).comp he
    (Φ := fun x : (Fin 3 → ℝ) × (Fin 4 → ℝ) => imQ x.1 * ∑ k, x.2 k • unit k)
    ((imQCLM.contDiff.comp contDiff_fst).mul (ContDiff.sum fun k _ => (h2 k).smul contDiff_const))

end Bounds

/-- The part of a corrected vortex off the line bundle is small. -/
private theorem norm_add_mul_mul_le {σ P B : ℝ → Y → ℍ[ℝ]} {κ ρ C K Q δ : ℝ} {g : ℂ → ℝ}
    (hκ : 0 < κ) (hρ : 1 ≤ ρ) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y)))
    (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K) {d : ℝ → Y → Fin 3 → ℝ}
    (hd : ‖imQ (d t y)‖ ≤ Q) :
    ‖correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y + imQ (v t y) *
        correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y * imQ (direction he u y)‖ ≤
      2 * (√(κ / 2) * C ^ 2 * K) * Real.exp (-(δ * (ρ * ‖σ t y‖))) +
        2 * ((4 * κ)⁻¹ * (Q * ((√(2 * κ) + √(κ / 2)) * (C ^ 2 * K)))) * ρ⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hd
  have hn2 := imQ_mul_self_of_dotProduct_self (hn1 y)
  have h1 := norm_vortexSpinor_le (κ := κ) hC hK hρ t y
  have h2 : vortexSpinor κ g ρ σ B t y + imQ (v t y) * vortexSpinor κ g ρ σ B t y *
      imQ (direction he u y) = (2 * (√(κ / 2) * ((1 - (ρ * ‖σ t y‖ *
        Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) * Real.exp (-g (ρ * ‖σ t y‖ : ℝ))))) • B t y := by
    rw [vortexSpinor, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, hσv, hBv, neg_mul, mul_assoc (σ t y), mul_assoc (B t y), hn2]
    simp only [mul_neg, mul_one, neg_neg]
    module
  have h3 : ‖vortexSpinor κ g ρ σ B t y + imQ (v t y) * vortexSpinor κ g ρ σ B t y *
      imQ (direction he u y)‖ ≤ 2 * (√(κ / 2) * C ^ 2 * K) * Real.exp (-(δ * (ρ * ‖σ t y‖))) := by
    have h4 := hC.one_sub_mul_exp_neg_nonneg hr
    have h5 := hC.one_sub_mul_exp_neg_le hr
    rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h6 := mul_le_mul h5 (hK.norm_spinor_le t y) (norm_nonneg _)
      (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (κ / 2))
    linarith
  have h4 : ‖imQ (d t y) * imQ (v t y) * vortexSpinor κ g ρ σ B t y‖ ≤
      Q * ((√(2 * κ) + √(κ / 2)) * (C ^ 2 * K) * ρ) := by
    rw [norm_mul, norm_mul, norm_imQ (hv1 t y), mul_one]
    exact mul_le_mul hd h1 (norm_nonneg _) hQ
  rw [correctedSpinor]
  generalize vortexSpinor κ g ρ σ B t y = φ at h3 h4 ⊢
  generalize imQ (d t y) * imQ (v t y) * φ = χ at h4 ⊢
  have h5 : φ - (4 * κ * ρ ^ 2)⁻¹ • χ + imQ (v t y) * (φ - (4 * κ * ρ ^ 2)⁻¹ • χ) *
      imQ (direction he u y) = φ + imQ (v t y) * φ * imQ (direction he u y) -
        (4 * κ * ρ ^ 2)⁻¹ • (χ + imQ (v t y) * χ * imQ (direction he u y)) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  have h6 : ‖χ + imQ (v t y) * χ * imQ (direction he u y)‖ ≤ 2 * ‖χ‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_imQ (hv1 t y), norm_imQ (hn1 y), one_mul, mul_one, two_mul]
  rw [h5]
  refine norm_sub_le_of_le h3 ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h6.trans (mul_le_mul_of_nonneg_left h4 zero_le_two))
    (by positivity)).trans_eq ?_
  field_simp

section Error

variable [CompactSpace Y] {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {κ m : ℝ} {g : ℂ → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hn

/-- The curvature of the vacuum for a perturbation of variable length is a sum. -/
private theorem exists_curvature_eq (hv : HasBoundedDerivs e v) (hμ : HasBoundedDerivs e μ)
    (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y) : ∃ q : ℝ → Y → Fin 3 → ℝ, HasBoundedDerivs e q ∧
      (∀ (A : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y), MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
        (fun p : ℝ × Y => A p.1 p.2) (t, y) →
          pathCurvature he u (fun s z => A s z + strengthForm e v μ s z) t y =
            pathCurvature he u A t y + imQ (q t y)) ∧
      ∀ σ : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => σ p.1 p.2) →
        ∀ t y, σ t y ≠ 0 →
          pathCurvature he u (fun s z => vacuumForm he u v σ s z + strengthForm e v μ s z) t y =
            pathCurvature he u (vacuumForm he u v σ) t y + imQ (q t y) := by
  have h1 := hasBoundedDerivs_strengthForm (he := he) hv hμ hm hμm
  have h2 := hasBoundedDerivs_pathCurvature hn h1
  have h3 : HasBoundedDerivs e (pathCurvature he u 0) :=
    hasBoundedDerivs_pathCurvature hn (hasBoundedDerivs_const he contMDiff_const)
  have h4 (A : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => A p.1 p.2) (t, y)) :
      pathCurvature he u (fun s z => A s z + strengthForm e v μ s z) t y =
        pathCurvature he u A t y + imQ (imPart (pathCurvature he u (strengthForm e v μ) t y -
          pathCurvature he u 0 t y)) := by
    have h5 : imQ (imPart (pathCurvature he u (strengthForm e v μ) t y -
        pathCurvature he u 0 t y)) = pathCurvature he u (strengthForm e v μ) t y -
          pathCurvature he u 0 t y := by
      simp only [pathCurvature]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart]
    rw [pathCurvature_add hA (h1.contMDiff.mdifferentiableAt (by simp)), h5, add_sub_assoc]
  refine ⟨_, (h2.prodMk he h3).comp he (Φ := fun x : ℍ[ℝ] × ℍ[ℝ] => imPart (x.1 - x.2))
    (imVecCLM.contDiff.comp (contDiff_fst.sub contDiff_snd)), h4, fun σ hσ t y h0 => ?_⟩
  obtain ⟨V, hV, hV'⟩ := exists_contMDiff_eq_vacuumForm (he := he) (p := (t, y)) hn hv.contMDiff
    hσ h0
  rw [pathCurvature_congr hV', ← h4 V t y (hV.mdifferentiableAt (by simp))]
  exact pathCurvature_congr (hV'.mono fun p hp => by rw [hp])

/-- **The curvature of the vacuum** for a perturbation of variable length. -/
theorem exists_hasBoundedDerivs_strengthCurvature
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hμ : HasBoundedDerivs e μ) (hm : 0 < m)
    (hμm : ∀ t y, m ≤ μ t y) : ∃ c : ℝ → Y → Fin 3 → ℝ, HasBoundedDerivs e c ∧
      ∀ σ : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => σ p.1 p.2) →
        (∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) → ∀ t y, σ t y ≠ 0 →
          pathCurvature he u (fun s z => vacuumForm he u v σ s z + strengthForm e v μ s z) t y =
            imQ (c t y) := by
  obtain ⟨q, hq, -, h1⟩ := exists_curvature_eq hn hv hμ hm hμm
  obtain ⟨c, hc, h2⟩ := exists_hasBoundedDerivs_vacuumCurvature hn hn1 hv hv1
  refine ⟨_, (hc.prodMk he hq).comp he (Φ := fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 + x.2)
    (contDiff_fst.add contDiff_snd), fun σ hσ hσv t y h0 => ?_⟩
  rw [h1 σ hσ t y h0, h2 σ hσ hσv t y h0]
  exact (map_add imQCLM _ _).symm

/-- **The error of the explicit field** for a perturbation that has the length one on the curve, up
to second order. -/
theorem IsNormalSection.exists_norm_pathError_strength_le (hg : IsProfile κ g) (hκ : 0 < κ)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m) (hμm : ∀ t y, m ≤ μ t y) {M : ℝ}
    (hμσ : ∀ t y, (t, y) ∈ Ω → |μ t y - 1| ≤ M * ‖σ t y‖ ^ 2) {b c : ℝ → Y → Fin 3 → ℝ}
    (hb : HasBoundedDerivs e b) (hc : HasBoundedDerivs e c) (hcσ : ∀ t y, σ t y ≠ 0 →
      pathCurvature he u (fun s z => vacuumForm he u v σ s z + strengthForm e v μ s z) t y =
        imQ (c t y)) :
    ∃ C δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ t y, (t, y) ∈ Ω →
      ‖pathError he u (fun s z => (2 * κ * ρ ^ 2 * μ s z) • v s z - b s z)
        (fun s z => vortexForm he u v g ρ P σ s z + strengthForm e v μ s z)
        (fun s z => √(μ s z) • correctedSpinor κ ρ v (fun s z => (μ s z)⁻¹ • (c s z - b s z))
          (vortexSpinor κ g ρ σ B) s z) t y‖ ≤
      C * (Real.exp (-(δ * ρ * ‖σ t y‖)) + ρ⁻¹) := by
  obtain ⟨q, hq, h1, h2⟩ := exists_curvature_eq hn hv hμ hm hμm
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  have hμ0 (t : ℝ) (y : Y) : 0 < μ t y := hm.trans_le (hμm t y)
  -- the correction
  obtain ⟨d, hdμ⟩ : ∃ d : ℝ → Y → Fin 3 → ℝ, d = fun t y => (μ t y)⁻¹ • (c t y - b t y) := ⟨_, rfl⟩
  have hd : HasBoundedDerivs e d := by
    rw [hdμ]
    exact ((hμ.comp_of_pos (he := he) hm hμm (F := fun x => x⁻¹) (contDiffOn_id.inv fun x hx =>
      (Set.mem_Ioi.1 hx).ne')).prodMk he (hc.prodMk he hb)).comp he
        (Φ := fun x : ℝ × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) => x.1 • (x.2.1 - x.2.2))
        (contDiff_fst.smul ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)))
  have hcq : HasBoundedDerivs e fun t y => c t y - q t y := (hc.prodMk he hq).comp he
    (Φ := fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 - x.2) (contDiff_fst.sub contDiff_snd)
  have hcqd : HasBoundedDerivs e fun t y => c t y - q t y - d t y := (hcq.prodMk he hd).comp he
    (Φ := fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 - x.2) (contDiff_fst.sub contDiff_snd)
  obtain ⟨C₀, δ₀, ρ₀, hδ₀, h3⟩ := hσ.exists_norm_pathError_le hg hκ hn hn1 hv.contMDiff
    hv.exists_norm_le hv1 hcqd.contMDiff hcqd.exists_norm_le hcq.contMDiff hcq.exists_norm_le
    fun t y h0 => by
      rw [eq_sub_of_add_eq ((h2 σ hσ.contMDiff t y h0).symm.trans (hcσ t y h0))]
      exact (map_sub imQCLM _ _).symm
  simp only [sub_sub_cancel] at h3
  rw [← hdμ]
  -- bounds for the length, its gradient and the correction
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ t y, ‖imQ (d t y)‖ ≤ Q := by
    obtain ⟨D, hD⟩ := hd.exists_norm_le []
    exact ⟨‖imQCLM‖ * D, fun t y => (imQCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hD t y) (norm_nonneg _))⟩
  obtain ⟨N, hN⟩ := hμ.exists_norm_le []
  obtain ⟨L, hL⟩ : ∃ L, ∀ t y, ‖pathGradient e (fun s z => Real.log (μ s z)) t y‖ ≤ L := by
    choose L hL using fun k : Fin 4 => (hμ.comp_of_pos (he := he) hm hμm (F := Real.log)
      (contDiffOn_id.log fun x hx => (Set.mem_Ioi.1 hx).ne')).exists_norm_le [k]
    refine ⟨∑ k, L k, fun t y => norm_sum_le_of_le _ fun k _ => ?_⟩
    rw [norm_smul, norm_unit, mul_one]
    exact hL k t y
  obtain ⟨R, hR0, hR⟩ := exists_pow_mul_exp_le hC.pos 2
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  obtain ⟨S, hS⟩ : ∃ S, S = (√(2 * κ) + √(κ / 2)) * (C ^ 2 * K) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = (1 + |Q| / (2 * κ)) * (|M| * (5 * κ * C ^ 4 * K ^ 2) * R) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = (|N| + 1) * (Q ^ 2 * S ^ 2 / (4 * κ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a, a = |L| * (√(κ / 2) * C ^ 2 * K) := ⟨_, rfl⟩
  obtain ⟨a₄, ha₄⟩ : ∃ a, a = |L| * ((4 * κ)⁻¹ * (|Q| * S)) := ⟨_, rfl⟩
  refine ⟨|C₀| + (a₁ + a₂) + √|N| * (|C₀| + (a₃ + a₄)), min δ₀ (δ / 2), max ρ₀ 1,
    lt_min hδ₀ (half_pos hC.pos), fun ρ hρ t y hp => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(min δ₀ (δ / 2) * ρ * ‖σ t y‖)) := ⟨_, rfl⟩
  have hE0 : Real.exp (-(δ₀ * ρ * ‖σ t y‖)) ≤ E := by
    rw [hE, mul_assoc, mul_assoc]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hr))
  have hE1 : Real.exp (-(δ / 2 * (ρ * ‖σ t y‖))) ≤ E := by
    rw [hE, mul_assoc (min _ _)]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hr))
  have hE2 : Real.exp (-(δ * (ρ * ‖σ t y‖))) ≤ E := hE1.trans' (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (half_le_self hC.pos.le) hr)))
  have h4 := (h3 ρ ((le_max_left _ _).trans hρ) t y hp).trans ((mul_le_mul_of_nonneg_right
    (le_abs_self C₀) (by positivity)).trans (mul_le_mul_of_nonneg_left (add_le_add_left hE0 _)
      (abs_nonneg C₀)))
  have h5 := norm_vortexSpinor_le (κ := κ) hC hK hρ1 t y
  have h7 := norm_add_mul_mul_le hκ hρ1 hn1 hv1 hσ.imQ_mul hσ.imQ_mul_spinor hC hK (hQ t y)
  rw [← hS] at h5 h7
  have h6 : ‖correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y * imQ (direction he u y) *
      star (correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y) - (2 * κ * ρ ^ 2) • imQ (v t y) -
        imQ (d t y)‖ ≤ (1 + Q / (2 * κ)) * (5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 *
          Real.exp (-(δ * (ρ * ‖σ t y‖)))) + Q ^ 2 * S ^ 2 / (4 * κ) ^ 2 * ρ⁻¹ :=
    norm_correctedSpinor_mul_sub_le hκ hρ1 (hv1 t y) (hn1 y) (hQ t y) h5
      (norm_vortexSpinor_mul_sub_le hκ hC hK hρ1 hn1 hv1 hσ.imQ_mul hσ.imQ_mul_spinor t y)
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv.contMDiff hv1
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hφ' : IsSmoothFunctionFamily (correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B)) := by
    have hd1 : IsSmoothFunctionFamily d := hd.contMDiff
    have hv2 : IsSmoothFunctionFamily v := hv.contMDiff
    exact IsSmoothFunctionFamily.sub hφ (IsSmoothFunctionFamily.const_smul
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
        (hd1.clm_comp imQCLM) (hv2.clm_comp imQCLM)) hφ) _)
  have h8 := pathDirac_strength (he := he) (u := u) (v := v) (A := vortexForm he u v g ρ P σ)
    hμ.contMDiff hμ0 (hφ'.mdifferentiableAt (x := (t, y)) (by simp))
  have h9 := h1 _ t y (hA.mdifferentiableAt (x := (t, y)) (by simp))
  have hdv : μ t y • d t y = c t y - b t y := by
    rw [hdμ, smul_inv_smul₀ (hμ0 t y).ne']
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ t y)
  have h10 : ‖(1 / 2 : ℝ) • (pathCurvature he u (vortexForm he u v g ρ P σ) t y -
      correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y * imQ (direction he u y) *
        star (correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y) +
          imQ ((2 * κ * ρ ^ 2) • v t y - (c t y - q t y - d t y)))‖ ≤ |C₀| * (E + ρ⁻¹) :=
    (WithLp.norm_fst_le _ _).trans h4
  have h11 : ‖pathDirac he u (vortexForm he u v g ρ P σ)
      (correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B)) t y‖ ≤ |C₀| * (E + ρ⁻¹) :=
    (WithLp.norm_snd_le _ _).trans h4
  rw [pathError, h8, h9]
  clear h8 h9 h4 h3
  generalize pathCurvature he u (vortexForm he u v g ρ P σ) t y = F at h10 ⊢
  generalize pathDirac he u (vortexForm he u v g ρ P σ)
    (correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B)) t y = D at h11 ⊢
  generalize correctedSpinor κ ρ v d (vortexSpinor κ g ρ σ B) t y = Φ at h6 h7 h10 ⊢
  have hsq := Real.mul_self_sqrt (hμ0 t y).le
  have hE' : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have hx : 0 ≤ ρ⁻¹ := by positivity
  -- the curvature
  have h12 : (1 / 2 : ℝ) • (F + imQ (q t y) - √(μ t y) • Φ * imQ (direction he u y) *
      star (√(μ t y) • Φ) + imQ ((2 * κ * ρ ^ 2 * μ t y) • v t y - b t y)) =
        (1 / 2 : ℝ) • (F - Φ * imQ (direction he u y) * star Φ +
          imQ ((2 * κ * ρ ^ 2) • v t y - (c t y - q t y - d t y))) +
        (1 / 2 * (1 - μ t y)) • (Φ * imQ (direction he u y) * star Φ -
          (2 * κ * ρ ^ 2) • imQ (v t y) - imQ (d t y)) := by
    have k1 (x y : Fin 3 → ℝ) : imQ (x - y) = imQ x - imQ y := map_sub imQCLM x y
    have k2 (r : ℝ) (x : Fin 3 → ℝ) : imQ (r • x) = r • imQ x := map_smul imQCLM r x
    have k3 : imQ (c t y) = μ t y • imQ (d t y) + imQ (b t y) := by
      rw [← k2, hdv, k1, sub_add_cancel]
    simp only [k1, k2, k3, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
    module
  have h13 : |1 - μ t y| * ((1 + Q / (2 * κ)) * (5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 *
      Real.exp (-(δ * (ρ * ‖σ t y‖)))) + Q ^ 2 * S ^ 2 / (4 * κ) ^ 2 * ρ⁻¹) ≤
        a₁ * E + a₂ * ρ⁻¹ := by
    have k2 : |1 - μ t y| ≤ |N| + 1 := by
      rw [add_comm]
      refine (abs_sub _ _).trans (add_le_add abs_one.le ((hN t y).trans (le_abs_self N)))
    have k3 : (ρ * ‖σ t y‖) ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) ≤ R * E :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by linarith) 2) (Real.exp_pos _).le).trans
        ((hR _ hr).trans (mul_le_mul_of_nonneg_left hE1 hR0))
    have k4 : |1 - μ t y| * (ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖)))) ≤ |M| * (R * E) := by
      rw [abs_sub_comm]
      refine (mul_le_mul_of_nonneg_right ((hμσ t y hp).trans (mul_le_mul_of_nonneg_right
        (le_abs_self M) (sq_nonneg _))) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left k3 (abs_nonneg M)).trans_eq' (by ring)
    have k5 := mul_le_mul_of_nonneg_left k4
      (show 0 ≤ (1 + Q / (2 * κ)) * (5 * κ * C ^ 4 * K ^ 2) by positivity)
    have k6 := mul_le_mul_of_nonneg_right k2
      (show 0 ≤ Q ^ 2 * S ^ 2 / (4 * κ) ^ 2 * ρ⁻¹ by positivity)
    rw [ha₁, ha₂, abs_of_nonneg hQ0]
    linarith
  -- the Dirac operator
  have h14 : ‖√(μ t y) • (D + (1 / 2 : ℝ) •
      (star (pathGradient e (fun s z => Real.log (μ s z)) t y) *
        (Φ + imQ (v t y) * Φ * imQ (direction he u y))))‖ ≤
          √|N| * (|C₀| * (E + ρ⁻¹) + (a₃ * E + a₄ * ρ⁻¹)) := by
    have k1 : √(μ t y) ≤ √|N| :=
      Real.sqrt_le_sqrt ((le_abs_self _).trans ((hN t y).trans (le_abs_self N)))
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul k1 (norm_add_le_of_le h11 ?_) (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [norm_smul, norm_mul, norm_star, Real.norm_of_nonneg (by norm_num)]
    have k2 := mul_le_mul ((hL t y).trans (le_abs_self L)) h7 (norm_nonneg _) (abs_nonneg L)
    have k3 := mul_le_mul_of_nonneg_left hE2 (show 0 ≤ |L| * (√(κ / 2) * C ^ 2 * K) by positivity)
    rw [ha₃, ha₄, abs_of_nonneg hQ0]
    linarith
  have h15 (x y : ℍ[ℝ]) : ‖(WithLp.toLp 2 (x, y) : SpinorPair)‖ ≤ ‖x‖ + ‖y‖ := by
    have h16 : (WithLp.toLp 2 (x, y) : SpinorPair) =
        WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y) := by
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [h16]
    exact norm_add_le_of_le (WithLp.norm_toLp_fst 2 _ _ _).le (WithLp.norm_toLp_snd 2 _ _ _).le
  refine (h15 _ _).trans ?_
  rw [h12, ← hE]
  have h17 := norm_smul_le (1 / 2 * (1 - μ t y)) (Φ * imQ (direction he u y) * star Φ -
    (2 * κ * ρ ^ 2) • imQ (v t y) - imQ (d t y))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h17
  have h18 := (mul_le_mul_of_nonneg_left h6 (abs_nonneg (1 - μ t y))).trans h13
  refine (add_le_add (norm_add_le_of_le h10 h17) h14).trans ?_
  have ha1 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha2 : 0 ≤ a₂ := by rw [ha₂]; positivity
  have ha3 : 0 ≤ a₃ := by rw [ha₃]; positivity
  have ha4 : 0 ≤ a₄ := by rw [ha₄]; positivity
  have h19 := mul_nonneg (Real.sqrt_nonneg |N|)
    (add_nonneg (mul_nonneg ha3 hx) (mul_nonneg ha4 hE'))
  linarith [mul_nonneg ha1 hx, mul_nonneg ha2 hE', mul_nonneg ha1 hE', mul_nonneg ha2 hx]

end Error

end SeibergWitten.VortexSurface
