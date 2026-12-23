/-
The deformed linearised Seiberg-Witten equations near a vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMultiples

/-!
# The deformed equations along a holomorphic curve

Near a vortex along a holomorphic curve, the adjoint linearised Seiberg-Witten equations are those
of spinors on the curve. Here we see the same for the equations that have been deformed to complex
linear ones. These are made of the linearised equations for a variation, for its multiples by
functions of the time, and for the turned copies of these multiples: so the spinors on the curve are
multiplied and turned too.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_integral_deformedHessian_sub_le`: products of values of
  the deformed equations with modes.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The estimates of the products, put together. -/
private theorem mul_abs_sub_le {ρ c c' δ I₀ I₁ I₂ I₃ R T₀ T₁ T₂ T₃ a₀ a₁ a₂ a₃ r : ℝ} (hρ : 0 ≤ ρ)
    (hc' : c' ≠ 0) (h0 : ρ * |I₀ - c * T₀| ≤ a₀) (h1 : ρ * |I₁ - c * T₁| ≤ a₁)
    (h2 : ρ * |I₂ - c * T₂| ≤ a₂) (h3 : ρ * |I₃ - c' * T₃| ≤ a₃) (hr : ρ * |R| ≤ r) :
    ρ * |I₀ - 1 / 2 * I₁ + 1 / 2 * I₂ + 1 / 2 * R - c / c' * δ * I₃ -
        c * (T₀ - 1 / 2 * T₁ + 1 / 2 * T₂ - δ * T₃)| ≤
      a₀ + a₁ / 2 + a₂ / 2 + r / 2 + |c / c' * δ| * a₃ := by
  have h4 : I₀ - 1 / 2 * I₁ + 1 / 2 * I₂ + 1 / 2 * R - c / c' * δ * I₃ -
      c * (T₀ - 1 / 2 * T₁ + 1 / 2 * T₂ - δ * T₃) = (I₀ - c * T₀) - 1 / 2 * (I₁ - c * T₁) +
        1 / 2 * (I₂ - c * T₂) + 1 / 2 * R - c / c' * δ * (I₃ - c' * T₃) := by
    field_simp
    ring
  rw [h4]
  have h5 : |(I₀ - c * T₀) - 1 / 2 * (I₁ - c * T₁) + 1 / 2 * (I₂ - c * T₂) + 1 / 2 * R -
      c / c' * δ * (I₃ - c' * T₃)| ≤ |I₀ - c * T₀| + 1 / 2 * |I₁ - c * T₁| +
        1 / 2 * |I₂ - c * T₂| + 1 / 2 * |R| + |c / c' * δ| * |I₃ - c' * T₃| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_))
        (abs_mul _ _).le)
    all_goals rw [abs_mul, abs_of_nonneg one_half_pos.le]
  refine (mul_le_mul_of_nonneg_left h5 hρ).trans ?_
  have h6 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (c / c' * δ))
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu hu0 hv hv1

variable {κ : ℝ} {f : ℂ → ℝ} (hf : IsProfile κ f) (hκ : 0 < κ)
  {d : ℝ} {Ω Ω' : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hΩ' : Ω' ⊆ Ω) (hΩ'' : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q →
    p ∈ Ω' → q ∈ Ω')

include hf hκ hσ hd hc hΩ hΩ' hΩ''

/-- **The deformed adjoint equations along a holomorphic curve.** Up to small terms, a variation
comes from a spinor `x` on the curve, and products with values of the deformed equations for it are
those of `x` with values of the deformed linearised equation of the curve. -/
theorem exists_abs_integral_deformedHessian_sub_le (K : ℝ) : ∃ C ρ₀ : ℝ,
    ∀ (ρ : ℝ) (θ : ℝ → ℝ) (δ : ℝ) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → ContDiff ℝ ∞ θ →
      (∀ t, θ t ∈ Set.Icc 0 1) → (∀ t, |deriv θ t| ≤ K) → |δ| ≤ K → IsTestField Ω' U →
      let A := vortexForm he u (fun _ => v) f ρ P σ
      let φ := vortexSpinor κ f ρ σ B
      let N := pathMean e U + pathMean e (pathHessian he u (-1) A φ U)
      let c₁ := ∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2
      let c₂ := ∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 0 1‖ ^ 2
      ∃ x : ℝ → Y → ℍ[ℝ], IsTestField Set.univ x ∧ IsTestField Ω' (spread σ d foot x) ∧
        IsConormal he u (fun _ => v) σ x ∧
        ρ * pathMean e (fun t y => U t y - comode he u κ f ρ σ (spread σ d foot x) t y) ≤ C * N ∧
        ∀ η w w' : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η → IsTestField Ω (spread σ d foot η) →
          (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) → IsTestField Set.univ w →
          IsTestField Set.univ w' → (∀ t y, σ t y = 0 →
            w t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) t y ∧
            w' t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot fun s' z =>
              η s' z * imQ (direction he u z)) t y) →
          ρ * |∫ p : ℝ × Y, ⟪deformedHessian he u (fun _ => v) (-1) A φ θ (c₁ / c₂ * δ) U p.1 p.2,
                mode (fun _ => v) e κ f ρ σ (normalField he u (fun _ => v) σ d foot η) p.1 p.2⟫
                ∂(volume.prod (frameVolume e)) -
              c₁ * curveIntegral e σ foot (fun t y => ⟪x t y, w t y - θ t •
                ((1 / 2 : ℝ) • (w t y + w' t y * imQ (direction he u y)) + δ • η t y)⟫)| ≤
            C * N * √(curveIntegral e σ foot fun t y =>
              ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl (l : List (Fin 4)) := exists_norm_pathDerivs_const_le (e := e) he hv l
  have hv1' (_ : ℝ) (y : Y) := hv1 y
  obtain ⟨C₁, ρ₁, h1⟩ :=
    exists_abs_integral_mode_sub_le hu hu0 hv' hvl hv1' hσ hd hc hΩ hf hκ hΩ' hΩ''
  obtain ⟨C₂, hC₂, h2⟩ := exists_pathMean_pathHessian_turnPair_le hu hu0 hv hv1 hσ hf hκ K
  obtain ⟨C₃, hC₃, h3⟩ :=
    exists_pathMean_turnPair_mode_sub_le hn hn1 hv' hvl hv1' hσ hd hc hf hκ
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_pathDeriv_le he (imQCLM.contMDiff.comp hn)
  obtain ⟨C₅, ρ₅, hC₅, h5⟩ := exists_abs_integral_mul_mode_sub_le hu hu0 hv' hvl hv1' hσ hd hc hΩ hf
    hκ hΩ' hΩ'' (max (K + C₄) (max C₁ C₂))
  have hc1 : 0 ≤ ∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hc2 := integral_norm_modeValue_sq_pos hf hκ (a := 0) (b := 1) (.inr one_ne_zero)
  refine ⟨|C₁| + C₅ + C₂ * C₃ + (∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2) /
    (∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 0 1‖ ^ 2) * |K| * C₅, max 1 (max ρ₁ ρ₅),
    fun ρ θ δ U hρ hθ hθ1 hθK hδ hU => ?_⟩
  intro A φ N c₁ c₂
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₅⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨x, hx, hX, hxc, hE, hx'⟩ := h1 ρ U hρ₁ hU
  have hN : 0 ≤ N := add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  refine ⟨x, hx, hX, hxc, hE.trans (mul_le_mul_of_nonneg_right ?_ hN),
    fun η w w' hη hηΩ hηv hw hw' hww => ?_⟩
  · have h6 : 0 ≤ C₅ + C₂ * C₃ + c₁ / c₂ * |K| * C₅ := by positivity
    linarith [le_abs_self C₁]
  have hnQ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hn
  have hvQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.2) :=
    imQCLM.contMDiff.comp hv'
  have hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 :=
    hθ.contMDiff.comp contMDiff_fst
  set V : ℝ → Y → SpinorPair := fun t y => θ t • U t y with hVe
  set V' : ℝ → Y → SpinorPair := fun t y => turnPair (v y) (direction he u y) (V t y) with hVe'
  have hV : IsTestField Ω' V := hU.of_eq_zero (hθ'.smul hU.1) fun t y h => by
    rw [hVe]
    simp only [h, smul_zero]
  have hV' : IsTestField Ω' V' := isTestField_turnPair hu hu0 hv hV
  have hU' : IsTestField univ U := ⟨hU.1, hU.2.1, subset_univ _⟩
  have toΩ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W}
      (hF : IsTestField Ω' F) : IsTestField Ω F := ⟨hF.1, hF.2.1, hF.2.2.trans hΩ'⟩
  obtain ⟨m1, m2⟩ := h2 ρ θ U hρ0 hθ hθ1 hθK hU'
  have hKN {c : ℝ} (h : c ≤ max (K + C₄) (max C₁ C₂)) :
      c * N ≤ max (K + C₄) (max C₁ C₂) * N := mul_le_mul_of_nonneg_right h hN
  have hE' := hE.trans (hKN ((le_max_left C₁ C₂).trans (le_max_right _ _)))
  have m1' := m1.trans (hKN ((le_max_right C₁ C₂).trans (le_max_right _ _)))
  have m2' := m2.trans (hKN ((le_max_right C₁ C₂).trans (le_max_right _ _)))
  obtain ⟨hηn, hηnΩ⟩ := hη.spread_mul hσ hd hηΩ
    (M := fun _ y => imQ (direction he u y)) (hnQ.comp contMDiff_snd)
  have hn2 (y : Y) : ‖imQ (direction he u y)‖ = 1 := norm_imQ (hn1 y)
  have hUN : pathMean e U ≤ N := le_add_of_nonneg_right (pathMean_nonneg _)
  have j0 := hx' η w hη hηΩ hηv hw fun t y h => (hww t y h).1
  have j1 := h5 ρ N (fun t _ => θ t • 1) x U V hρ₅ (hθ'.smul contMDiff_const) (fun t y => by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (hθ1 t).1]; exact (hθ1 t).2)
    (fun t y k => (norm_pathDeriv_time_smul_le hθ (hθ1 t) (hθK t) (X := fun _ => 1) contMDiff_const
      norm_one.le k (by rw [pathDeriv_const]; simpa using hC₄)).trans (le_max_left _ _)) hU hV
        (fun t y => by rw [mul_smul_comm, mul_one]; rfl) hx hX hUN
        hE' m1' η w hη hηΩ hηv hw fun t y h => (hww t y h).1
  have j2 := (h5 ρ N (fun t y => θ t • imQ (direction he u y)) x U V' hρ₅
    (hθ'.smul (hnQ.comp contMDiff_snd)) (fun t y => by
      rw [norm_smul, hn2, mul_one, Real.norm_of_nonneg (hθ1 t).1]; exact (hθ1 t).2)
    (fun t y k => (norm_pathDeriv_time_smul_le hθ (hθ1 t) (hθK t)
      (X := fun y => imQ (direction he u y)) hnQ (hn2 y).le k (h4 k t y)).trans (le_max_left _ _))
      hU hV' (fun t y => by rw [mul_smul_comm, ← smul_mul_assoc]; rfl) hx hX hUN hE' m2'
        (fun t y => η t y * imQ (direction he u y)) w' hηn hηnΩ
          (fun t y => by rw [← mul_assoc, hηv]) hw' fun t y h => (hww t y h).2).1
  have j3 := h3 ρ η hρ1 hη hηΩ
  have hwΩ := isTestField_spread_of_curveOperator hu hu0 hv' hv1' hσ hd hc hΩ hηΩ hw
    fun t y h => (hww t y h).1
  have hwΩ' := isTestField_spread_of_curveOperator hu hu0 hv' hv1' hσ hd hc hΩ hηnΩ hw'
    fun t y h => (hww t y h).2
  have g1 := isCurveFunction_norm_sq hd hη hηΩ
  have g2 := isCurveFunction_norm_sq hd hw hwΩ
  have g3 := isCurveFunction_norm_sq hd hw' hwΩ'
  have g4 := g1.of_eq_zero g2 (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) (g1.1.add g2.1)
    fun t y h h' => by rw [h, h', add_zero]
  have g5 := g4.of_eq_zero g3 (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2)
    (g4.1.add g3.1) fun t y h h' => by rw [h, h', add_zero]
  have g6 := g1.of_eq_zero g3 (h := fun t y => ‖η t y * imQ (direction he u y)‖ ^ 2 + ‖w' t y‖ ^ 2)
    (by simp only [norm_mul, hn2, mul_one]; exact g1.1.add g3.1) fun t y h h' => by
      rw [norm_mul, hn2, mul_one, h, h', add_zero]
  have k0 := Real.sqrt_le_sqrt (curveIntegral_le hn hn1 hv' hvl hv1' hσ hd hc g1 g5 fun t y _ => by
    linarith [sq_nonneg ‖w t y‖, sq_nonneg ‖w' t y‖])
  have k1 := Real.sqrt_le_sqrt (curveIntegral_le hn hn1 hv' hvl hv1' hσ hd hc g4 g5 fun t y _ =>
    le_add_of_nonneg_right (sq_nonneg ‖w' t y‖))
  have k2 := Real.sqrt_le_sqrt (curveIntegral_le hn hn1 hv' hvl hv1' hσ hd hc g6 g5 fun t y _ => by
    rw [norm_mul, hn2, mul_one]; linarith [sq_nonneg ‖w t y‖])
  set S := √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor hf hρ0 hn hn1 hv' hv1' hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul (κ := κ)
  have hL {F : ℝ → Y → SpinorPair} (hF : IsTestField Ω' F) :
      IsCompactPath (pathHessian he u (-1) A φ F) :=
    (hF.pathHessian hu hu0 hA hφ (-1)).isCompactPath
  have hM {η' : ℝ → Y → ℍ[ℝ]} (h : IsTestField Ω (spread σ d foot η')) : IsTestField Ω
      (mode (fun _ => v) e κ f ρ σ (normalField he u (fun _ => v) σ d foot η')) :=
    isTestField_mode hf hρ0 hn hn1 hv' hv1' hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField hn hv' h)
  have hMM := ((isTestField_turnPair (he := he) hu hu0 hv (hM hηΩ)).sub (hM hηnΩ)).isCompactPath
  have e1 := integral_inner_deformedHessian_eq hu hu0 hv hv1 hθ (c₁ / c₂ * δ) hU' (hL hU)
    (hM hηΩ).isCompactPath (hM hηnΩ).isCompactPath hMM (fun _ _ => rfl) (fun _ _ => rfl)
      hV.isCompactPath (hL hV) (hL hV')
  have e2 := curveIntegral_inner_sub_eq hu hu0 hv hv1 hσ hd hc hθ.continuous δ hx (toΩ hX)
    hw.1.continuous hw'.1.continuous hη.1.continuous
  have hR := (hL hV').abs_integral_inner_le he hMM
  have hR' : ρ * |∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ V' p.1 p.2,
      turnPair (v p.2) (direction he u p.2)
        (mode (fun _ => v) e κ f ρ σ (normalField he u (fun _ => v) σ d foot η) p.1 p.2) -
      mode (fun _ => v) e κ f ρ σ (normalField he u (fun _ => v) σ d foot fun s' z =>
        η s' z * imQ (direction he u z)) p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      C₂ * C₃ * N * S := by
    have m3 : pathMean e (pathHessian he u (-1) A φ V') ≤ C₂ * N :=
      (le_add_of_nonneg_left (pathMean_nonneg V')).trans m2
    refine (mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul m3 (j3.trans
      (mul_le_mul_of_nonneg_left k0 (div_nonneg hC₃ hρ0.le))) (pathMean_nonneg _)
        (mul_nonneg hC₂ hN))) hρ0.le).trans_eq ?_
    field_simp
  rw [e1, e2]
  refine (mul_abs_sub_le hρ0.le hc2.ne' j0 j1.1 j2 j1.2 hR').trans ?_
  have hNS : 0 ≤ N * S := mul_nonneg hN hS
  have q0 : C₁ * N * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) ≤
      |C₁| * N * S := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C₁) hN) k1
        (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg C₁) hN)
  have q1 : C₅ * N * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) ≤
      C₅ * N * S := mul_le_mul_of_nonneg_left k1 (mul_nonneg hC₅ hN)
  have q2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hC₅ hN)
  have q3 : |c₁ / c₂ * δ| ≤ c₁ / c₂ * |K| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hc1 hc2.le)]
    exact mul_le_mul_of_nonneg_left (hδ.trans (le_abs_self K)) (div_nonneg hc1 hc2.le)
  have q4 := mul_le_mul q3 q1 (mul_nonneg (mul_nonneg hC₅ hN) (Real.sqrt_nonneg _))
    (mul_nonneg (div_nonneg hc1 hc2.le) (abs_nonneg K))
  have q5 : 0 ≤ C₂ * C₃ * N * S := by positivity
  linarith

end SeibergWitten.VortexSurface
