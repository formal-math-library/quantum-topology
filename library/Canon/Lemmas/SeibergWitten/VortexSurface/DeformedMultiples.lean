/-
Multiples and turned copies of a variation of a vortex, in the deformed equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowVortex

/-!
# Multiples and turned copies of variations

The deformed linearised Seiberg-Witten equations are made of the linearised equations for a
variation `U`, for its multiple `θ • U` by a function of the time, and for the turned copy of this
multiple. So products with values of the deformed equations are sums of products with values of the
linearised ones.

## Main results

* `SeibergWitten.VortexSurface.IsTestField.turnPair`: turned variations.
* `SeibergWitten.VortexSurface.integral_inner_deformedHessian_eq`: the products.
* `SeibergWitten.VortexSurface.exists_pathMean_pathHessian_turnPair_le`: the size of the multiple
  and of its turned copy.
* `SeibergWitten.VortexSurface.curveIntegral_inner_sub_eq`: the corresponding products on a curve.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Multiples of a function that depend on the time. -/
theorem norm_pathDeriv_time_smul_le {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {K C t : ℝ} {y : Y}
    (ht : θ t ∈ Icc 0 1) (hK : |deriv θ t| ≤ K) {X : Y → ℍ[ℝ]}
    (hX : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X) (hX1 : ‖X y‖ ≤ 1) (k : Fin 4)
    (hC : ‖pathDeriv e (fun _ => X) t y (unit k)‖ ≤ C) :
    ‖pathDeriv e (fun t y => θ t • X y) t y (unit k)‖ ≤ K + C := by
  have h1 := pathDeriv_bilin (e := e) (.lsmul ℝ ℝ) (f := fun t _ => θ t) (g := fun _ => X)
    ((hθ.contMDiff.comp contMDiff_fst).mdifferentiableAt (x := (t, y)) (by simp))
    ((hX.comp contMDiff_snd).mdifferentiableAt (by simp)) (unit k)
  have h2 : |pathDeriv e (fun t _ => θ t) t y (unit k)| ≤ K := by
    refine Fin.cases ?_ (fun i => ?_) k
    · rwa [pathDeriv_unit_zero]
    · rw [pathDeriv_unit_succ, frameDeriv_fun_const, abs_zero]
      exact (abs_nonneg _).trans hK
  simp only [ContinuousLinearMap.lsmul_apply] at h1
  rw [h1]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hX1).trans h2
  · rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hC

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The adjoint equations for a multiple of a variation that depends on the time. -/
theorem norm_pathHessian_time_smul_le {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {K t : ℝ} {y : Y}
    (ht : θ t ∈ Icc 0 1) (hK : |deriv θ t| ≤ K) (A φ : ℝ → Y → ℍ[ℝ]) {U : ℝ → Y → SpinorPair}
    (hU : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => U p.1 p.2)
      (t, y)) : ‖pathHessian he u (-1) A φ (fun t y => θ t • U t y) t y‖ ≤
        ‖pathHessian he u (-1) A φ U t y‖ + K * ‖U t y‖ := by
  have h1 : pathGradient e (fun t _ => θ t) t y = (deriv θ t : ℝ) := by
    rw [pathGradient_eq]
    ext <;> simp [frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [pathHessian_smul (f := fun t _ => θ t)
    ((hθ.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)) hU]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · rw [norm_pathSymbol (.inr rfl), h1, Quaternion.norm_coe]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu0 in
/-- The adjoint equations for a turned variation. -/
theorem norm_pathHessian_turnPair_le {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y}
    (hv1 : v t y ⬝ᵥ v t y = 1) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) :
    ‖pathHessian he u (-1) A φ (fun t y => turnPair (v t y) (direction he u y) (V t y)) t y‖ ≤
      2 * ‖antilinearTerm he u v (-1) A φ V t y‖ + ‖pathHessian he u (-1) A φ V t y‖ := by
  rw [← norm_turnPair hv1 (dotProduct_direction_self he u (hu0 y))]
  have h1 : turnPair (v t y) (direction he u y) (pathHessian he u (-1) A φ (fun t y =>
      turnPair (v t y) (direction he u y) (V t y)) t y) =
        (2 : ℝ) • antilinearTerm he u v (-1) A φ V t y - pathHessian he u (-1) A φ V t y := by
    rw [antilinearTerm]
    module
  rw [h1]
  refine norm_sub_le_of_le ?_ le_rfl
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]

include hu hu0

/-- Turned test fields. -/
theorem IsTestField.turnPair {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    {Ω : Set (ℝ × Y)} {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) :
    IsTestField Ω fun t y => VortexSurface.turnPair (v t y) (direction he u y) (V t y) := by
  have hn := contMDiff_direction he u hu hu0
  refine hV.of_eq_zero ?_ fun t y h => by simp [VortexSurface.turnPair, h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    ((isSmoothFunctionFamily_bilin (f := fun t y => (V t y).fst) (g := fun t y => imQ (v t y))
      (.mul ℝ ℍ[ℝ]) ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1)
        (imQCLM.contMDiff.comp hv)).prodMk_space
      (isSmoothFunctionFamily_bilin (f := fun t y => (V t y).snd)
        (g := fun _ y => imQ (direction he u y)) (.mul ℝ ℍ[ℝ])
          ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1)
            (imQCLM.contMDiff.comp (hn.comp contMDiff_snd))))

include hv

/-- Test fields that are turned by a static field. -/
theorem isTestField_turnPair {Ω : Set (ℝ × Y)} {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) :
    IsTestField Ω fun t y => turnPair (v y) (direction he u y) (V t y) :=
  hV.turnPair (v := fun _ => v) hu hu0 (hv.comp contMDiff_snd)

include hv1

/-- **Products with values of the deformed adjoint equations.** -/
theorem inner_deformedHessian_eq (A φ : ℝ → Y → ℍ[ℝ]) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (δ : ℝ)
    {U : ℝ → Y → SpinorPair} {p : ℝ × Y}
    (hU : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => U p.1 p.2) p)
    (M M' : SpinorPair) :
    let V : ℝ → Y → SpinorPair := fun t y => θ t • U t y
    let V' : ℝ → Y → SpinorPair := fun t y => turnPair (v y) (direction he u y) (V t y)
    ⟪deformedHessian he u (fun _ => v) (-1) A φ θ δ U p.1 p.2, M⟫ =
      ⟪pathHessian he u (-1) A φ U p.1 p.2, M⟫ -
        1 / 2 * ⟪pathHessian he u (-1) A φ V p.1 p.2, M⟫ +
        1 / 2 * ⟪pathHessian he u (-1) A φ V' p.1 p.2, M'⟫ +
        1 / 2 * ⟪pathHessian he u (-1) A φ V' p.1 p.2,
          turnPair (v p.2) (direction he u p.2) M - M'⟫ -
        δ * ⟪(V p.1 p.2).snd, M.snd⟫ := by
  intro V V'
  obtain ⟨Z, -, -, -, h⟩ := exists_antilinearTerm_eq (he := he) hu hu0 hv hv1
  have hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => V p.1 p.2) p :=
    ((hθ.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)).smul hU
  have h1 : θ p.1 • antilinearTerm he u (fun _ => v) (-1) A φ U p.1 p.2 =
      antilinearTerm he u (fun _ => v) (-1) A φ V p.1 p.2 := by
    rw [h _ _ _ U p hU, h _ _ _ V p hV, smul_add, ← map_smul, ← map_smul]
  have h2 : ⟪antilinearTerm he u (fun _ => v) (-1) A φ V p.1 p.2, M⟫ =
      1 / 2 * ⟪pathHessian he u (-1) A φ V p.1 p.2, M⟫ - 1 / 2 *
        ⟪pathHessian he u (-1) A φ V' p.1 p.2, turnPair (v p.2) (direction he u p.2) M⟫ := by
    rw [antilinearTerm, real_inner_smul_left, inner_add_left, inner_turnPair]
    ring
  have h3 : ⟪(WithLp.toLp 2 (0, δ • (U p.1 p.2).snd) : SpinorPair), M⟫ =
      δ * ⟪(U p.1 p.2).snd, M.snd⟫ := by
    rw [WithLp.prod_inner_apply]
    simp [real_inner_smul_left]
  have h4 : (V p.1 p.2).snd = θ p.1 • (U p.1 p.2).snd := rfl
  rw [deformedHessian, smul_add, inner_sub_left, inner_add_left, h1, h2, real_inner_smul_left, h3,
    h4, real_inner_smul_left, inner_sub_right]
  ring

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The integrals of products with values of the deformed adjoint equations. -/
theorem integral_inner_deformedHessian_eq {A φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (δ : ℝ) {U M M' : ℝ → Y → SpinorPair} (hU : IsTestField univ U)
    (hL : IsCompactPath (pathHessian he u (-1) A φ U)) (hM : IsCompactPath M)
    (hM' : IsCompactPath M')
    (hMM : IsCompactPath fun t y => turnPair (v y) (direction he u y) (M t y) - M' t y)
    {V V' : ℝ → Y → SpinorPair} (hV : ∀ t y, V t y = θ t • U t y)
    (hV' : ∀ t y, V' t y = turnPair (v y) (direction he u y) (V t y)) (hVc : IsCompactPath V)
    (hLV : IsCompactPath (pathHessian he u (-1) A φ V))
    (hLV' : IsCompactPath (pathHessian he u (-1) A φ V')) :
    ∫ p : ℝ × Y, ⟪deformedHessian he u (fun _ => v) (-1) A φ θ δ U p.1 p.2, M p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ U p.1 p.2, M p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) -
        1 / 2 * (∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ V p.1 p.2, M p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) +
        1 / 2 * (∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ V' p.1 p.2, M' p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) +
        1 / 2 * (∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ V' p.1 p.2,
          turnPair (v p.2) (direction he u p.2) (M p.1 p.2) - M' p.1 p.2⟫
            ∂(volume.prod (frameVolume e))) -
        δ * ∫ p : ℝ × Y, ⟪(V p.1 p.2).snd, (M p.1 p.2).snd⟫ ∂(volume.prod (frameVolume e)) := by
  obtain rfl : V = fun t y => θ t • U t y := funext fun t => funext (hV t)
  obtain rfl : V' = fun t y => turnPair (v y) (direction he u y) (θ t • U t y) :=
    funext fun t => funext (hV' t)
  have snd {F : ℝ → Y → SpinorPair} (hF : IsCompactPath F) : IsCompactPath fun t y => (F t y).snd :=
    hF.of_eq_zero ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hF.1) fun t y h => by
      simp only [h, WithLp.zero_snd]
  have i0 := hL.integrable_inner he hM
  have i1 := (hLV.integrable_inner he hM).const_mul (1 / 2)
  have i2 := (hLV'.integrable_inner he hM').const_mul (1 / 2)
  have i3 := (hLV'.integrable_inner he hMM).const_mul (1 / 2)
  have i4 := ((snd hVc).integrable_inner he (snd hM)).const_mul δ
  simp only [← integral_const_mul]
  rw [← integral_sub' i0 i1, ← integral_add' (i0.sub i1) i2,
    ← integral_add' ((i0.sub i1).add i2) i3, ← integral_sub' (((i0.sub i1).add i2).add i3) i4]
  exact integral_congr_ae (.of_forall fun p => inner_deformedHessian_eq hu hu0 hv hv1 A φ hθ δ
    (hU.1.mdifferentiableAt (by simp)) (M p.1 p.2) (M' p.1 p.2))

variable {d : ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)

include hσ

/-- **The adjoint equations for multiples** of a variation by functions of the time, and for their
turned copies. -/
theorem exists_pathMean_pathHessian_turnPair_le {κ : ℝ} {f : ℂ → ℝ} (hf : IsProfile κ f)
    (hκ : 0 < κ) (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (θ : ℝ → ℝ) (U : ℝ → Y → SpinorPair), 0 < ρ → ContDiff ℝ ∞ θ →
      (∀ t, θ t ∈ Icc 0 1) → (∀ t, |deriv θ t| ≤ K) → IsTestField univ U →
      let L := pathHessian he u (-1) (vortexForm he u (fun _ => v) f ρ P σ) (vortexSpinor κ f ρ σ B)
      let V : ℝ → Y → SpinorPair := fun t y => θ t • U t y
      let V' : ℝ → Y → SpinorPair := fun t y => turnPair (v y) (direction he u y) (V t y)
      pathMean e V + pathMean e (L V) ≤ C * (pathMean e U + pathMean e (L U)) ∧
        pathMean e V' + pathMean e (L V') ≤ C * (pathMean e U + pathMean e (L U)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl (l : List (Fin 4)) := exists_norm_pathDerivs_const_le (e := e) he hv l
  obtain ⟨C₁, δ, h1⟩ := hf.exists_radialBounds hκ
  obtain ⟨C₂, h2⟩ := hσ.exists_fieldBounds hn hn1 hv' hvl
  obtain ⟨C, hC, h3⟩ := exists_norm_pathHessian_sub_le (he := he) hu hu0 hv hv1
  obtain ⟨C₃, hC₃⟩ : ∃ x, x = C + √(κ / 2) * C₁ ^ 2 * C₂ := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    have := zero_le_one.trans h2.one_le
    rw [hC₃]
    positivity
  refine ⟨2 + |K| + 2 * C₃, by positivity, fun ρ θ U hρ hθ hθ1 hθK hU => ?_⟩
  intro L V V'
  have h4 (p : ℝ × Y) : ‖betaPart (v p.2) (direction he u p.2) (vortexSpinor κ f ρ σ B p.1 p.2)‖ ≤
      √(κ / 2) * C₁ ^ 2 * C₂ := by
    have hr : 0 ≤ ρ * ‖σ p.1 p.2‖ := by positivity
    rw [betaPart_vortexSpinor (v := fun _ => v) hn1 hσ.imQ_mul hσ.imQ_mul_spinor, norm_smul,
      mul_assoc (√(κ / 2)), Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (h1.one_sub_mul_exp_neg_nonneg hr))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h1.one_sub_mul_exp_neg_le_const hr)
      (Real.sqrt_nonneg _)) (h2.norm_spinor_le _ _) (norm_nonneg _) (by positivity)
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor hf hρ hn hn1 hv' (fun _ => hv1)
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul (κ := κ)
  have hL := hU.pathHessian (he := he) hu hu0 hA hφ (-1)
  have hUd (p : ℝ × Y) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => U p.1 p.2) p := hU.1.mdifferentiableAt (by simp)
  have hVd (p : ℝ × Y) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => V p.1 p.2) p :=
    ((hθ.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)).smul (hUd p)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hθK 0)
  have k1 (t : ℝ) (y : Y) : ‖V t y‖ ≤ ‖U t y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hθ1 t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 t).2
  have k2 (t : ℝ) (y : Y) : ‖L V t y‖ ≤ ‖L U t y‖ + K * ‖U t y‖ :=
    norm_pathHessian_time_smul_le hθ (hθ1 t) (hθK t) _ _ (hUd (t, y))
  have k3 (t : ℝ) (y : Y) : ‖L V' t y‖ ≤ ‖L U t y‖ + (K + 2 * C₃) * ‖U t y‖ := by
    refine (norm_pathHessian_turnPair_le hu0 (hv1 y) _ _ V).trans ?_
    have h5 := (h3 (-1) (vortexForm he u (fun _ => v) f ρ P σ) (vortexSpinor κ f ρ σ B)
      (fun _ => 1) 0 V t y ⟨zero_le_one, le_rfl⟩ (hVd (t, y))).1
    simp only [deformedHessian, one_smul, zero_smul, ← Prod.zero_eq_mk, WithLp.toLp_zero, add_zero,
      sub_sub_cancel, abs_zero] at h5
    have h6 := h5.trans (mul_le_mul_of_nonneg_right ((add_le_add_right (h4 (t, y)) C).trans_eq
      hC₃.symm) (norm_nonneg _))
    linarith [k2 t y, mul_le_mul_of_nonneg_left (k1 t y) hC₃0]
  have k4 (t : ℝ) (y : Y) : ‖V' t y‖ ≤ ‖U t y‖ :=
    (norm_turnPair (hv1 y) (hn1 y) _).trans_le (k1 t y)
  have m1 := hU.isCompactPath.pathMean_le_mul he zero_le_one fun t y =>
    (k1 t y).trans_eq (one_mul _).symm
  have m2 := hU.isCompactPath.pathMean_le_mul he zero_le_one fun t y =>
    (k4 t y).trans_eq (one_mul _).symm
  have m3 := hL.pathMean_le_add he hU zero_le_one hK fun t y =>
    (k2 t y).trans_eq (congrArg (· + _) (one_mul _).symm)
  have m4 := hL.pathMean_le_add he hU zero_le_one (add_nonneg hK (mul_nonneg zero_le_two hC₃0))
    fun t y => (k3 t y).trans_eq (congrArg (· + _) (one_mul _).symm)
  have m5 := pathMean_nonneg (e := e) U
  have m6 := pathMean_nonneg (e := e) (L U)
  have m7 : 0 ≤ (1 + K + 2 * C₃) * pathMean e (L U) := by positivity
  have m8 : 0 ≤ C₃ * pathMean e U := by positivity
  rw [abs_of_nonneg hK]
  constructor
  · linarith
  · linarith

/-- The products on the curve. -/
theorem curveIntegral_inner_sub_eq [T2Space Y] (hd : IsRetraction e σ d foot R)
    (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (δ : ℝ) {x w w' η : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x))
    (hw : Continuous fun p : ℝ × Y => w p.1 p.2) (hw' : Continuous fun p : ℝ × Y => w' p.1 p.2)
    (hη : Continuous fun p : ℝ × Y => η p.1 p.2) :
    curveIntegral e σ foot (fun t y => ⟪x t y, w t y - θ t •
        ((1 / 2 : ℝ) • (w t y + w' t y * imQ (direction he u y)) + δ • η t y)⟫) =
      curveIntegral e σ foot (fun t y => ⟪x t y, w t y⟫) -
        1 / 2 * curveIntegral e σ foot (fun t y => ⟪x t y * (θ t • 1), w t y⟫) +
        1 / 2 * curveIntegral e σ foot (fun t y =>
          ⟪x t y * (θ t • imQ (direction he u y)), w' t y⟫) -
        δ * curveIntegral e σ foot (fun t y => ⟪x t y * (θ t • 1), η t y⟫) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl (l : List (Fin 4)) := exists_norm_pathDerivs_const_le (e := e) he hv l
  have g0 := isCurveFunction_norm_sq hd hx hX
  have hx0 {t : ℝ} {y : Y} (h : ‖x t y‖ ^ 2 = 0) : x t y = 0 := by simpa using h
  have hN : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp (hn.continuous.comp continuous_snd)
  have hθ' : Continuous fun p : ℝ × Y => θ p.1 := hθ.comp continuous_fst
  have hxc := hx.1.continuous
  have g1 := g0.of_eq_zero g0 (h := fun t y => ⟪x t y, w t y⟫) (hxc.inner hw)
    fun t y h _ => by rw [hx0 h, inner_zero_left]
  have g2 := g0.of_eq_zero g0 (h := fun t y => ⟪x t y * (θ t • 1), w t y⟫)
    ((hxc.mul (hθ'.smul continuous_const)).inner hw)
      fun t y h _ => by rw [hx0 h, zero_mul, inner_zero_left]
  have g3 := g0.of_eq_zero g0 (h := fun t y => ⟪x t y * (θ t • imQ (direction he u y)), w' t y⟫)
    ((hxc.mul (hθ'.smul hN)).inner hw') fun t y h _ => by rw [hx0 h, zero_mul, inner_zero_left]
  have g4 := g0.of_eq_zero g0 (h := fun t y => ⟪x t y * (θ t • 1), η t y⟫)
    ((hxc.mul (hθ'.smul continuous_const)).inner hη)
      fun t y h _ => by rw [hx0 h, zero_mul, inner_zero_left]
  have hv1' (_ : ℝ) (y : Y) := hv1 y
  have j1 := curveIntegral_add hn hn1 hV hvl hv1' hσ hd hc g1 g2 1 (-(1 / 2)) fun t y _ => rfl
  have j2 := curveIntegral_add hn hn1 hV hvl hv1' hσ hd hc g3 g4 (1 / 2) (-δ) fun t y _ => rfl
  have g5 := g1.of_eq_zero g2 (h := fun t y => 1 * ⟪x t y, w t y⟫ +
    -(1 / 2) * ⟪x t y * (θ t • 1), w t y⟫) ((g1.1.const_mul 1).add (g2.1.const_mul (-(1 / 2))))
      fun t y h h' => by rw [h, h']; ring
  have g6 := g3.of_eq_zero g4 (h := fun t y =>
    1 / 2 * ⟪x t y * (θ t • imQ (direction he u y)), w' t y⟫ + -δ * ⟪x t y * (θ t • 1), η t y⟫)
      ((g3.1.const_mul (1 / 2)).add (g4.1.const_mul (-δ))) fun t y h h' => by rw [h, h']; ring
  have j3 := curveIntegral_add hn hn1 hV hvl hv1' hσ hd hc g5 g6 1 1
    (h := fun t y => ⟪x t y, w t y - θ t •
      ((1 / 2 : ℝ) • (w t y + w' t y * imQ (direction he u y)) + δ • η t y)⟫) fun t y _ => by
      simp only [mul_smul_comm, mul_one, real_inner_smul_left, inner_mul_imQ, inner_sub_right,
        real_inner_smul_right, inner_add_right]
      ring
  rw [j3, j1, j2]
  ring

end SeibergWitten.VortexSurface
