/-
The first derivatives of the connection of the vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# The derivatives of the connection of the vortex

The connection of the vortex of width `ρ⁻¹` along the zeros of a section `σ` is of size `ρ`. Its
derivatives are of size `ρ ^ 2` near the curve, but only those across the curve of components across
the curve; the other ones are of size `ρ`.

## Main results

* `SeibergWitten.VortexSurface.hasDerivAt_slope`: the derivative of the slope of a radial vortex.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_abs_inner_pathDeriv_vortexForm_le`: the
  derivatives of the connection.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The derivative of the slope of a radial vortex. -/
theorem hasDerivAt_slope {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (slope g) (-(κ * (1 - (r * Real.exp (g r)) ^ 2) + 2 * slope g r) / r) r := by
  have h1 := (hasDerivAt_sq_mul_slope hg hr).div (hasDerivAt_pow 2 r) (pow_pos hr 2).ne'
  refine (h1.neg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with t ht
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
  · field_simp
    push_cast
    ring

/-- The derivative of the slope decays. -/
theorem HasRadialBounds.sq_mul_add_le {κ : ℝ} {g : ℂ → ℝ} {C δ r : ℝ} (hC : HasRadialBounds g C δ)
    (hκ : 0 < κ) (hr : 0 ≤ r) : (1 + r) ^ 2 *
      |κ * (1 - (r * Real.exp (g r)) ^ 2) + 2 * slope g r| ≤ (κ + 2) * C := by
  have h1 := hC.one_sub_nonneg r hr
  have h2 : (1 + r) ^ 2 * (1 - (r * Real.exp (g r)) ^ 2) ≤ C := by
    have h3 : (1 + r) ^ 2 ≤ (1 + r) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    refine (mul_le_mul_of_nonneg_right h3 h1).trans ((hC.mul_one_sub_le r hr).trans ?_)
    exact mul_le_of_le_one_right hC.nonneg (hC.exp_neg_le_one hr)
  have h3 := hC.mul_slope_le r hr
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_mul, abs_two, abs_of_pos hκ, abs_of_nonneg h1]
  nlinarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {t : ℝ} {y : Y}

/-- The derivative of the slope at the distance from the zeros of a section. -/
theorem pathDeriv_slope {κ ρ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hρ : 0 < ρ)
    {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h0 : σ t y ≠ 0) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => slope g (ρ * ‖σ p.1 p.2‖)) (t, y) ∧
    ∀ h, pathDeriv e (fun s z => slope g (ρ * ‖σ s z‖)) t y h =
      -(κ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) +
        2 * slope g (ρ * ‖σ t y‖)) * (⟪pathDeriv e σ t y h, σ t y⟫ / ‖σ t y‖ ^ 2) := by
  have hs : 0 < ‖σ t y‖ := norm_pos_iff.2 h0
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2) (t, y) :=
    (isSmoothFunctionFamily_norm_sq hσ).mdifferentiableAt (by simp)
  have h1 : HasDerivAt (fun x : ℝ => slope g (ρ * √x))
      (-(κ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) +
        2 * slope g (ρ * ‖σ t y‖)) / (2 * ‖σ t y‖ ^ 2)) (‖σ t y‖ ^ 2) := by
    have h2 := (Real.hasDerivAt_sqrt (pow_pos hs 2).ne').const_mul ρ
    have h3 := hasDerivAt_slope hg (r := ρ * √(‖σ t y‖ ^ 2)) (by positivity)
    refine (h3.comp (h := fun x => ρ * √x) (‖σ t y‖ ^ 2) h2).congr_deriv ?_
    rw [Real.sqrt_sq hs.le]
    field_simp
  constructor
  · have h2 := h1.differentiableAt.comp_mdifferentiableAt (f := fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2)
      (x := (t, y)) hN
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2
  · intro h
    have h2 := pathDeriv_comp (e := e) (f := fun s z => ‖σ s z‖ ^ 2) hN h1.differentiableAt h
    simp only [Real.sqrt_sq (norm_nonneg _), fderiv_eq_smul_deriv, h1.deriv, smul_eq_mul,
      pathDeriv_norm_sq (hσ.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ (t, y))] at h2
    rw [h2]
    field_simp

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The terms of order zero in the connection of the vacuum of a section, without the factor `σ`. -/
def sectionFactor (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) : ℍ[ℝ] :=
  ∑ k, imQ (direction he u y) * star (betaPart (v t y) (direction he u y)
    (pathDeriv e σ t y (unit k))) * unit k -
      imQ (direction he u y) * star (dirac he u y 0 (σ t y) 0)

/-- The terms of order zero as a product. -/
theorem mul_sectionFactor (t : ℝ) (y : Y) :
    σ t y * sectionFactor he u v σ t y = sectionTerm he u v σ t y := by
  simp only [sectionFactor, sectionTerm, mul_sub, Finset.mul_sum, mul_assoc]

/-- The second factor of the terms of order zero is small near the zeros, too. -/
theorem HasFieldBounds.norm_sectionFactor_le {K : ℝ} (hK : HasFieldBounds he u v σ P B K)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (t : ℝ) (y : Y) :
    ‖sectionFactor he u v σ t y‖ ≤ 5 * K * ‖σ t y‖ := by
  have h1 (q : ℍ[ℝ]) : ‖imQ (direction he u y) * star q‖ = ‖q‖ := by
    rw [norm_mul, norm_imQ (hn1 y), one_mul, norm_star]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sum_le_of_le _ (n := fun _ => K * ‖σ t y‖)
    fun k _ => ?_) ((h1 _).trans_le (hK.norm_dirac_le y (σ t y)))).trans_eq (by simp; ring))
  rw [norm_mul, norm_unit, mul_one, h1]
  exact (hK.norm_betaPart_le t y (unit k)).trans_eq (by rw [norm_unit, mul_one])

/-- The derivatives of the second factor are bounded. -/
theorem hasBoundedDerivs_sectionFactor [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hv : HasBoundedDerivs e v)
    (hσ : HasBoundedDerivs e σ) : HasBoundedDerivs e (sectionFactor he u v σ) := by
  have h1 := ((hv.prodMk he (hasBoundedDerivs_const he hn)).prodMk he
    (hasBoundedDerivs_dirac hn hσ)).prodMk he (HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k)
  have h2 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℍ[ℝ]) × (Fin 4 → ℍ[ℝ]) =>
      imQ x.1.1.1 := imQCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  have h3 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℍ[ℝ]) × (Fin 4 → ℍ[ℝ]) =>
      imQ x.1.1.2 := imQCLM.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  have h4 (k : Fin 4) : ContDiff ℝ ∞
      fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℍ[ℝ]) × (Fin 4 → ℍ[ℝ]) => x.2 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp contDiff_snd
  have h5 {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℍ[ℝ]}
      (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => star (f x) := starQuaternionCLM.contDiff.comp hf
  exact h1.comp he ((ContDiff.sum fun k _ => (h3.mul (h5 (((h4 k).add
    ((h2.mul (h4 k)).mul h3)).const_smul (1 / 2 : ℝ)))).mul (contDiff_const (c := unit k))).sub
      (h3.mul (h5 (contDiff_snd.comp contDiff_fst))))

/-- The connection of the vortex along the tangent vector `h` is that of `P` plus a multiple of the
product of `σ` with the value at `h`. -/
def formOperator (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (P σ : ℝ → Y → ℍ[ℝ]) (t : ℝ)
    (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (innerSL ℝ (P t y)).smulRight (σ t y) +
    (2 : ℝ) • (∑ k, (innerSL ℝ (unit k)).smulRight
      (pathDeriv e σ t y (unit k) * imQ (direction he u y)) -
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star (sectionFactor he u v σ t y)))

/-- The operator on a tangent vector. -/
theorem formOperator_apply (t : ℝ) (y : Y) (h : ℍ[ℝ]) : formOperator he u v P σ t y h =
    ⟪P t y, h⟫ • σ t y + (2 : ℝ) • (pathDeriv e σ t y h * imQ (direction he u y) -
      h * star (sectionFactor he u v σ t y)) := by
  rw [pathDeriv_eq_sum σ t y h, Finset.sum_mul]
  simp [formOperator]

/-- The operator is small along the curve. -/
theorem HasFieldBounds.norm_formOperator_le {K : ℝ} (hK : HasFieldBounds he u v σ P B K)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ‖formOperator he u v P σ t y h‖ ≤ 2 * ‖pathDeriv e σ t y h‖ + 11 * K * ‖σ t y‖ * ‖h‖ := by
  have h1 := (norm_inner_le_norm (𝕜 := ℝ) (P t y) h).trans
    (mul_le_mul_of_nonneg_right (hK.norm_form_le t y) (norm_nonneg h))
  have h2 := mul_le_mul_of_nonneg_left (hK.norm_sectionFactor_le hn1 t y) (norm_nonneg h)
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (σ t y))
  rw [formOperator_apply]
  refine (norm_add_le_of_le (norm_smul_le _ _) (norm_smul_le _ _)).trans ?_
  have h4 := norm_sub_le (pathDeriv e σ t y h * imQ (direction he u y))
    (h * star (sectionFactor he u v σ t y))
  rw [norm_mul, norm_mul, norm_imQ (hn1 y), mul_one, norm_star] at h4
  rw [Real.norm_of_nonneg (zero_le_two (α := ℝ))]
  linarith

/-- The derivatives of the operator are bounded. -/
theorem hasBoundedDerivs_formOperator [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hv : HasBoundedDerivs e v)
    (hP : HasBoundedDerivs e P) (hσ : HasBoundedDerivs e σ) :
    HasBoundedDerivs e (formOperator he u v P σ) := by
  have h1 := (((hasBoundedDerivs_const he hn).prodMk he hP).prodMk he
    (hσ.prodMk he (hasBoundedDerivs_sectionFactor hn hv hσ))).prodMk he
      (HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k)
  refine h1.comp he (Φ := fun x : (((Fin 3 → ℝ) × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ])) × (Fin 4 → ℍ[ℝ]) =>
    (innerSL ℝ x.1.1.2).smulRight x.1.2.1 + (2 : ℝ) • (∑ k, (innerSL ℝ (unit k)).smulRight
      (x.2 k * imQ x.1.1.1) - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star x.1.2.2)))
      (contDiff_clm_apply_iff.2 fun h => ?_)
  simp only [add_apply, smul_apply, sub_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  have h2 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ])) × (Fin 4 → ℍ[ℝ]) =>
      imQ x.1.1.1 := imQCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
  have h3 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ])) × (Fin 4 → ℍ[ℝ]) =>
      star x.1.2.2 :=
    starQuaternionCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have h4 (k : Fin 4) : ContDiff ℝ ∞
      fun x : (((Fin 3 → ℝ) × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ])) × (Fin 4 → ℍ[ℝ]) => x.2 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp contDiff_snd
  exact (((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).inner ℝ contDiff_const).smul
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).add ((ContDiff.sub (ContDiff.sum
      fun k _ => ((h4 k).mul h2).const_smul ⟪unit k, h⟫) (contDiff_const.mul h3)).const_smul 2)

section Vortex

variable {κ ρ C K δ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))

include hg hn hn1 hv hv1 hσ hσv

/-- The connection of the vortex along a tangent vector, as a product with the section. -/
theorem inner_vortexForm_eq (hρ : 0 < ρ) (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    ⟪vortexForm he u v g ρ P σ t y, h⟫ = ⟪P t y, h⟫ +
      ρ ^ 2 * (slope g (ρ * ‖σ t y‖) * ⟪σ t y, formOperator he u v P σ t y h⟫) := by
  have h1 := inner_mul_imQ (direction he u y) (pathDeriv e σ t y h) (σ t y)
  have h2 := inner_mul_star_left (σ t y) (star (sectionFactor he u v σ t y)) h
  rw [star_star, mul_sectionFactor] at h2
  rw [real_inner_comm] at h1
  rw [inner_vortexForm hg hρ hn hn1 hv hv1 hσ hσv, formOperator_apply, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_sub_right, h2, h1,
    real_inner_self_eq_norm_sq]
  ring

/-- The derivatives of the connection of the vortex off the zeros of the section. -/
theorem abs_inner_pathDeriv_vortexForm_le (hκ : 0 < κ) (h1 : 1 ≤ ρ) (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => vortexForm he u v g ρ P σ p.1 p.2)
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hP1 : ∀ t y h, ‖pathDeriv e P t y h‖ ≤ K * ‖h‖)
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      fun p : ℝ × Y => formOperator he u v P σ p.1 p.2)
    (hL1 : ∀ t y h, ‖pathDeriv e (formOperator he u v P σ) t y h‖ ≤ K * ‖h‖)
    {t : ℝ} {y : Y} (h0 : σ t y ≠ 0) (h w : ℍ[ℝ]) :
    |⟪pathDeriv e (vortexForm he u v g ρ P σ) t y h, w⟫| ≤
      (κ + 2) * (30 * C * K ^ 2) * (ρ * ‖h‖ * ‖w‖ + ρ ^ 2 / (1 + ρ * ‖σ t y‖) ^ 2 *
        (‖pathDeriv e σ t y h‖ * ‖pathDeriv e σ t y w‖)) := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have hs : 0 < ‖σ t y‖ := norm_pos_iff.2 h0
  obtain ⟨hS, hS1⟩ := pathDeriv_slope (e := e) hg hρ hσ h0
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hP2 := hP.mdifferentiableAt (x := (t, y)) (by simp)
  have hL2 := hL.mdifferentiableAt (x := (t, y)) (by simp)
  have hA1 := hA.mdifferentiableAt (x := (t, y)) (by simp)
  have h2 : pathDeriv e (fun s z => ⟪vortexForm he u v g ρ P σ s z, w⟫) t y h =
      ⟪pathDeriv e (vortexForm he u v g ρ P σ) t y h, w⟫ := by
    have h3 := pathDeriv_comp (e := e) (g := innerSL ℝ w) hA1
      (ContinuousLinearMap.differentiableAt _) h
    simpa only [ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_comm w] using h3
  have h3 : pathDeriv e (fun s z => ⟪P s z, w⟫) t y h = ⟪pathDeriv e P t y h, w⟫ := by
    have h3 := pathDeriv_comp (e := e) (g := innerSL ℝ w) hP2
      (ContinuousLinearMap.differentiableAt _) h
    simpa only [ContinuousLinearMap.fderiv, innerSL_apply_apply, real_inner_comm w] using h3
  have hLw : IsSmoothFunctionFamily fun s z => formOperator he u v P σ s z w :=
    IsSmoothFunctionFamily.clm_comp hL (ContinuousLinearMap.apply ℝ ℍ[ℝ] w)
  have h4 : pathDeriv e (fun s z => formOperator he u v P σ s z w) t y h =
      pathDeriv e (formOperator he u v P σ) t y h w := by
    have h3 := pathDeriv_comp (e := e) (g := ContinuousLinearMap.apply ℝ ℍ[ℝ] w) hL2
      (ContinuousLinearMap.differentiableAt _) h
    simpa only [ContinuousLinearMap.fderiv, ContinuousLinearMap.apply_apply] using h3
  have hZ : IsSmoothFunctionFamily fun s z => ⟪σ s z, formOperator he u v P σ s z w⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) hσ hLw
  have h5 : pathDeriv e (fun s z => ⟪σ s z, formOperator he u v P σ s z w⟫) t y h =
      ⟪pathDeriv e σ t y h, formOperator he u v P σ t y w⟫ +
        ⟪σ t y, pathDeriv e (formOperator he u v P σ) t y h w⟫ := by
    have h3 := pathDeriv_bilin (e := e) (innerSL ℝ) hσ1
      (g := fun s z => formOperator he u v P σ s z w) (hLw.mdifferentiableAt (by simp)) h
    rwa [h4] at h3
  have hZ1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ⟪σ p.1 p.2, formOperator he u v P σ p.1 p.2 w⟫) (t, y) :=
    hZ.mdifferentiableAt (by simp)
  have h6 : ⟪pathDeriv e (vortexForm he u v g ρ P σ) t y h, w⟫ = ⟪pathDeriv e P t y h, w⟫ +
      ρ ^ 2 * (pathDeriv e (fun s z => slope g (ρ * ‖σ s z‖)) t y h *
        ⟪σ t y, formOperator he u v P σ t y w⟫ + slope g (ρ * ‖σ t y‖) *
          (⟪pathDeriv e σ t y h, formOperator he u v P σ t y w⟫ +
            ⟪σ t y, pathDeriv e (formOperator he u v P σ) t y h w⟫)) := by
    have h7 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
        (fun p : ℝ × Y => ⟪P p.1 p.2, w⟫) (t, y) :=
      (isSmoothFunctionFamily_bilin (innerSL ℝ) (f := P) (g := fun _ _ => w) hP
        contMDiff_const).mdifferentiableAt (by simp)
    have h8 := pathDeriv_mul (e := e) (c := fun s z => slope g (ρ * ‖σ s z‖))
      (f := fun s z => ⟪σ s z, formOperator he u v P σ s z w⟫) hS hZ1 h
    have h9 := pathDeriv_comp (e := e)
      (f := fun s z => slope g (ρ * ‖σ s z‖) * ⟪σ s z, formOperator he u v P σ s z w⟫)
      (g := ContinuousLinearMap.mul ℝ ℝ (ρ ^ 2)) (hS.mul hZ1)
      (ContinuousLinearMap.differentiableAt _) h
    rw [ContinuousLinearMap.fderiv, h8, h5] at h9
    have h10 := pathDeriv_add (e := e) (f := fun s z => ⟪P s z, w⟫)
      (g := fun s z => ρ ^ 2 * (slope g (ρ * ‖σ s z‖) * ⟪σ s z, formOperator he u v P σ s z w⟫)) h7
      ((ContinuousLinearMap.mul ℝ ℝ (ρ ^ 2)).differentiableAt.comp_mdifferentiableAt
        (hS.mul hZ1)) h
    rw [← h2, ← h3]
    simp only [inner_vortexForm_eq hg hn hn1 hv hv1 hσ hσv hρ]
    exact h10.trans (congrArg _ h9)
  have hx : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hM := hC.sq_mul_add_le hκ hx
  have hM1 := hC.mul_slope_le _ hx
  have hL3 := hK.norm_formOperator_le hn1 t y w
  have hD := hK.norm_deriv_le t y h
  have h7 := hL1 t y h
  have h8 : |⟪pathDeriv e P t y h, w⟫| ≤ K * ‖h‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hP1 t y h) (norm_nonneg w))
  have h9 : |pathDeriv e (fun s z => slope g (ρ * ‖σ s z‖)) t y h| ≤
      |κ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) + 2 * slope g (ρ * ‖σ t y‖)| *
        (‖pathDeriv e σ t y h‖ / ‖σ t y‖) := by
    rw [hS1, abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg ‖σ t y‖)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hs, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hs.le
  rw [h6]
  have hC1 := hC.one_le
  have hK1 := hK.one_le
  generalize κ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) +
    2 * slope g (ρ * ‖σ t y‖) = M at hM h9
  generalize slope g (ρ * ‖σ t y‖) = S at hM1 ⊢
  have hw1 := ((pathDeriv e (formOperator he u v P σ) t y h).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right h7 (norm_nonneg w))
  set s := ‖σ t y‖
  set D := ‖pathDeriv e σ t y h‖
  set W := ‖pathDeriv e σ t y w‖
  set L := formOperator he u v P σ t y w
  have hD0 : 0 ≤ D := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  obtain ⟨q, hq⟩ : ∃ q, q = ρ ^ 2 / (1 + ρ * s) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 (a : ℝ) : ρ ^ 2 * a = q * ((1 + ρ * s) ^ 2 * a) := by rw [hq]; field_simp
  have hq2 : q * s ≤ ρ := by
    rw [hq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hρ.le hx, mul_nonneg hρ.le (mul_nonneg hx hx)]
  have h10 : |pathDeriv e (fun s z => slope g (ρ * ‖σ s z‖)) t y h * ⟪σ t y, L⟫| ≤
      |M| * (D * ‖L‖) := by
    rw [abs_mul]
    refine (mul_le_mul h9 (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
    change |M| * (D / s) * (s * ‖L‖) = _
    field_simp
  have h11 : |S * (⟪pathDeriv e σ t y h, L⟫ +
      ⟪σ t y, pathDeriv e (formOperator he u v P σ) t y h w⟫)| ≤
        |S| * (D * ‖L‖ + s * (K * ‖h‖ * ‖w‖)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      (abs_real_inner_le_norm _ _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hw1 hs.le)))) (abs_nonneg S)
  rw [← hq]
  have hhw : 0 ≤ ‖h‖ * ‖w‖ := by positivity
  have hK0 : 0 ≤ K := by linarith
  have hC0 : 0 ≤ C := by linarith
  calc _ ≤ K * ‖h‖ * ‖w‖ + ρ ^ 2 * (|M| * (D * ‖L‖) + |S| * (D * ‖L‖ + s * (K * ‖h‖ * ‖w‖))) := by
        refine (abs_add_le _ _).trans (add_le_add h8 ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h10 h11)) (sq_nonneg ρ)
    _ = K * ‖h‖ * ‖w‖ + (q * ((1 + ρ * s) ^ 2 * |M| + (1 + ρ * s) ^ 2 * |S|) * (D * ‖L‖) +
          q * s * ((1 + ρ * s) ^ 2 * |S|) * (K * ‖h‖ * ‖w‖)) := by
        rw [hq1]
        ring
    _ ≤ K * ‖h‖ * ‖w‖ + (q * ((κ + 2) * C + C) * (D * (2 * W + 11 * K * s * ‖w‖)) +
          ρ * C * (K * ‖h‖ * ‖w‖)) := by gcongr
    _ = K * ‖h‖ * ‖w‖ + 2 * ((κ + 3) * C) * (q * (D * W)) +
          11 * ((κ + 3) * C) * K * (q * s) * D * ‖w‖ + ρ * C * (K * ‖h‖ * ‖w‖) := by ring
    _ ≤ K * ‖h‖ * ‖w‖ + 2 * ((κ + 3) * C) * (q * (D * W)) +
          11 * ((κ + 3) * C) * K * ρ * (K * ‖h‖) * ‖w‖ + ρ * C * (K * ‖h‖ * ‖w‖) := by gcongr
    _ ≤ _ := by
        have a0 : 1 ≤ C * K * ρ :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hK1) h1
        have a1 := mul_le_mul_of_nonneg_right a0 (mul_nonneg hK0 hhw)
        have a2 := mul_le_mul_of_nonneg_left hK1 (mul_nonneg (mul_nonneg (mul_nonneg hC0 hK0)
          hρ.le) hhw)
        have hQ : 0 ≤ q * (D * W) := by positivity
        have a3 := mul_le_mul_of_nonneg_right (one_le_pow₀ hK1 : 1 ≤ K ^ 2) (mul_nonneg hC0 hQ)
        have a4 : 0 ≤ C * K ^ 2 * ρ * (‖h‖ * ‖w‖) := by positivity
        have a5 := mul_nonneg hκ.le a4
        have a6 := mul_nonneg hκ.le (mul_nonneg hC0 hQ)
        have a7 := mul_le_mul_of_nonneg_left a3 hκ.le
        linarith [mul_nonneg hC0 hQ]

end Vortex

/-- The bounds for a larger constant. -/
theorem HasFieldBounds.mono {K K' : ℝ} (hK : HasFieldBounds he u v σ P B K) (h : K ≤ K') :
    HasFieldBounds he u v σ P B K' where
  one_le := hK.one_le.trans h
  norm_le t y := (hK.norm_le t y).trans h
  norm_form_le t y := (hK.norm_form_le t y).trans h
  norm_spinor_le t y := (hK.norm_spinor_le t y).trans h
  norm_deriv_le t y w := (hK.norm_deriv_le t y w).trans (by gcongr)
  norm_deriv_spinor_le t y w := (hK.norm_deriv_spinor_le t y w).trans (by gcongr)
  norm_betaPart_le t y w := (hK.norm_betaPart_le t y w).trans (by gcongr)
  norm_dirac_le y q := (hK.norm_dirac_le y q).trans (by gcongr)
  norm_pathCurvature_le t y := (hK.norm_pathCurvature_le t y).trans h

/-- **The derivatives of the connection of the vortex** are of size `ρ ^ 2` only near the curve and
in directions in which the section changes. -/
theorem IsNormalSection.exists_abs_inner_pathDeriv_vortexForm_le [CompactSpace Y] {Ω : Set (ℝ × Y)}
    (hσ : IsNormalSection he u v Ω σ P B) {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ M, 0 ≤ M ∧ ∀ ρ, 1 ≤ ρ → ∀ t y, (t, y) ∈ Ω → ∀ h w,
      |⟪pathDeriv e (vortexForm he u v g ρ P σ) t y h, w⟫| ≤ M * (ρ * ‖h‖ * ‖w‖ +
        ρ ^ 2 / (1 + ρ * ‖σ t y‖) ^ 2 * (‖pathDeriv e σ t y h‖ * ‖pathDeriv e σ t y w‖)) := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K₀, hK₀⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hP1 : HasBoundedDerivs e P :=
    ⟨hσ.contMDiff_form, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).2.1⟩
  have hσ1 : HasBoundedDerivs e σ :=
    ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  have hL := hasBoundedDerivs_formOperator hn ⟨hv, hvl⟩ hP1 hσ1
  obtain ⟨K₁, hK₁, h1⟩ := exists_norm_pathDeriv_le_of_forall hP1.exists_norm_le
  obtain ⟨K₂, hK₂, h2⟩ := exists_norm_pathDeriv_le_of_forall hL.exists_norm_le
  have hK := hK₀.mono (K' := K₀ + K₁ + K₂) (by linarith)
  have hK0 := hK₀.one_le
  have hC0 := hC.nonneg
  have h3 (ρ : ℝ) (hρ : 1 ≤ ρ) (t : ℝ) (y : Y) (h0 : σ t y ≠ 0) (h w : ℍ[ℝ]) :=
    abs_inner_pathDeriv_vortexForm_le hg hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hκ hρ hC hK
      (contMDiff_vortexForm_vortexSpinor (κ := κ) hg (zero_lt_one.trans_le hρ) hn hn1 hv hv1
        hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul).1 hσ.contMDiff_form
      (fun t y h => (h1 t y h).trans (by gcongr; linarith)) hL.contMDiff
      (fun t y h => (h2 t y h).trans (by gcongr; linarith)) h0 h w
  refine ⟨(κ + 2) * (30 * C * (K₀ + K₁ + K₂) ^ 2), by positivity, fun ρ hρ t y hp h w => ?_⟩
  by_cases h0 : σ t y = 0
  · obtain ⟨U, hU, hU0, -⟩ := hσ.exists_ultrafilter hn1 hv1 hp h0
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
    have hA := (contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1
      hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul).1
    have h4 (h : ℍ[ℝ]) := (contMDiff_pathDeriv he hσ.contMDiff h).continuous.norm
    have h5 : Continuous fun p : ℝ × Y => ρ ^ 2 / (1 + ρ * ‖σ p.1 p.2‖) ^ 2 :=
      continuous_const.div ((continuous_const.add (continuous_const.mul
        hσ.contMDiff.continuous.norm)).pow 2) fun p => by positivity
    have h6 : Continuous fun p : ℝ × Y =>
        |⟪pathDeriv e (vortexForm he u v g ρ P σ) p.1 p.2 h, w⟫| :=
      ((contMDiff_pathDeriv he hA h).continuous.inner continuous_const).abs
    exact le_of_tendsto_of_tendsto ((h6.tendsto (t, y)).mono_left hU)
      (((continuous_const.mul (continuous_const.add (h5.mul ((h4 h).mul (h4 w))))).tendsto
        (t, y)).mono_left hU) (hU0.mono fun q hq => h3 ρ hρ q.1 q.2 hq h w)
  · exact h3 ρ hρ t y h0 h w

end SeibergWitten.VortexSurface
