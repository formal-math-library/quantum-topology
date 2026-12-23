/-
The part of the linearised Seiberg-Witten equations that is not complex linear, near a holomorphic
curve with a complex linear equation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples

/-!
# Curves with a complex linear equation

The linearised Seiberg-Witten equations at thin vortices along a holomorphic curve are complex
linear up to terms of order zero. These terms are not small. But near the curve the equations are
those of the curve, up to small terms. So if the linearised equation of the curve is complex linear,
then the products of these terms with variations are small, in terms of the variations and of their
images under the linearised equations.

## Main results

* `SeibergWitten.VortexSurface.curveOperator_normalField_mul`: the linearised equation of the curve
  is complex linear where the spinor `B` vanishes.
* `SeibergWitten.VortexSurface.exists_norm_antilinearTerm_le`: the size of the terms that are not
  complex linear.
* `SeibergWitten.VortexSurface.inner_antilinearTerm`: they are symmetric.
* `SeibergWitten.VortexSurface.exists_abs_integral_antilinearTerm_le`: their products with
  variations.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The estimate of the products in terms of the errors. -/
private theorem mul_le_of_errors {ρ I a r I₁ I₂ L D K N N' m X W S d C₁ C₂ C₃ C₅ C₈ C₉ : ℝ}
    (hρ : 0 < ρ) (h : I ≤ a * r + I₁ + I₂ + L * D) (hN : 0 ≤ N) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hD : 0 ≤ D) (hC₃ : 0 ≤ C₃) (hC₅ : 0 ≤ C₅) (ha : a ≤ K * N)
    (hrm : ρ * r + m ≤ C₂ * N') (h₁ : ρ * I₁ ≤ C₁ * N * S) (h₂ : ρ * I₂ ≤ C₅ * N * S)
    (hL : L ≤ (1 + 2 * K) * N) (hDX : D ≤ C₃ / ρ * X) (hS0 : 0 ≤ S) (hS : S ≤ X + W)
    (hX : X ≤ C₉ * (d * m)) (hW : W ≤ C₈ * m) (hC₈ : 0 ≤ C₈) (hC₉ : 0 ≤ C₉) :
    ρ * I ≤ (K + (|C₁| + C₅) * (C₉ * d + C₈) + (1 + 2 * K) * (C₃ * (C₉ * d))) * C₂ * N * N' := by
  have hm' : m ≤ C₂ * N' := (le_add_of_nonneg_left (by positivity)).trans hrm
  have hr' : ρ * r ≤ C₂ * N' := (le_add_of_nonneg_right hm).trans hrm
  have h0 : 0 ≤ C₂ * N' := hm.trans hm'
  have hS' : S ≤ (C₉ * d + C₈) * (C₂ * N') := by
    have := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C₉ * d + C₈)
    linarith
  have e1 : ρ * (a * r) ≤ K * N * (C₂ * N') := by
    rw [mul_left_comm]
    exact mul_le_mul ha hr' (by positivity) (by positivity)
  have e2 : C₁ * N * S ≤ |C₁| * N * ((C₉ * d + C₈) * (C₂ * N')) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C₁) hN) hS' hS0 (by positivity)
  have e3 : C₅ * N * S ≤ C₅ * N * ((C₉ * d + C₈) * (C₂ * N')) :=
    mul_le_mul_of_nonneg_left hS' (by positivity)
  have e4 : ρ * D ≤ C₃ * (C₉ * d * (C₂ * N')) := by
    refine (mul_le_mul_of_nonneg_left hDX hρ.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hρ.ne']
    refine mul_le_mul_of_nonneg_left (hX.trans ?_) hC₃
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hm' (by positivity)
  have e5 : ρ * (L * D) ≤ (1 + 2 * K) * N * (C₃ * (C₉ * d * (C₂ * N'))) := by
    rw [mul_left_comm]
    exact mul_le_mul hL e4 (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h hρ.le]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The part `v w = w n` of products with derivatives of `n`. -/
private theorem alphaPart_mul_pathDeriv (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {m : Fin 3 → ℝ} {w : ℍ[ℝ]} {t : ℝ} {y : Y}
    (hw : imQ m * w = w * imQ (direction he u y)) (h : ℍ[ℝ]) :
    alphaPart m (direction he u y)
      (w * pathDeriv e (fun _ z => imQ (direction he u z)) t y h) = 0 := by
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (direction he u p.2)) (t, y) :=
    ((imQCLM.contMDiff.comp hn).comp contMDiff_snd).mdifferentiable (by simp) _
  have h1 := pathDeriv_quaternion_mul (e := e) (f := fun _ z => imQ (direction he u z))
    (g := fun _ z => imQ (direction he u z)) (p := (t, y)) hN hN h
  have h2 : (fun (_ : ℝ) z => imQ (direction he u z) * imQ (direction he u z)) =
      fun _ _ => (-1 : ℍ[ℝ]) := funext₂ fun _ z => imQ_mul_self_of_dotProduct_self (hn1 z)
  rw [h2, pathDeriv_const] at h1
  change 0 = _ * imQ (direction he u y) + imQ (direction he u y) * _ at h1
  rw [alphaPart, ← mul_assoc, hw, mul_assoc w, eq_neg_of_add_eq_zero_right h1.symm, mul_neg,
    neg_mul, mul_assoc, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one, mul_neg,
    neg_neg, sub_self, smul_zero]

/-- **The linearised equation of the curve** is complex linear if the spinor `B` vanishes. -/
theorem curveOperator_normalField_mul
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hd : IsRetraction e σ d foot R) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    {t : ℝ} {y : Y} (hηv : imQ (v t y) * η t y = η t y * imQ (direction he u y)) (h0 : σ t y = 0)
    (hB : B t y = 0) :
    curveOperator he u P B σ (normalField he u v σ d foot fun s z =>
      η s z * imQ (direction he u z)) t y =
        curveOperator he u P B σ (normalField he u v σ d foot η) t y * imQ (direction he u y) := by
  have hN : IsSmoothFunctionFamily fun (_ : ℝ) z => imQ (direction he u z) :=
    (imQCLM.contMDiff.comp hn).comp contMDiff_snd
  have hH : IsSmoothFunctionFamily (spread σ d foot η) := contMDiff_spread hσ hd hη
  have hH' : IsSmoothFunctionFamily
      (spread σ d foot fun s z => η s z * imQ (direction he u z)) :=
    contMDiff_spread (η := fun s z => η s z * imQ (direction he u z)) hσ hd
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hη hN)
  have hA := contMDiff_alphaMap (he := he) (u := u) hn hv
  have hHn := isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hH hN
  have hF : IsSmoothFunctionFamily (normalField he u v σ d foot η) := hA.clm_apply hH
  have hp : ‖σ t y‖ < d := by simpa [h0] using hd.pos
  have hf := hd.eq_self (t, y) h0
  -- the fields agree at the point, and so do their derivatives
  obtain ⟨K, hK⟩ : ∃ K : ℝ → Y → ℍ[ℝ], K = fun s z =>
    spread σ d foot (fun s z => η s z * imQ (direction he u z)) s z -
      spread σ d foot η s z * imQ (direction he u z) := ⟨_, rfl⟩
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => K p.1 p.2 :=
    hK ▸ hH'.sub hHn
  have h1 : (normalField he u v σ d foot fun s z => η s z * imQ (direction he u z)) = fun s z =>
      normalField he u v σ d foot η s z * imQ (direction he u z) +
        alphaMap (v s z) (direction he u z) (K s z) := by
    funext s z
    rw [hK, map_sub, alphaMap_apply, alphaMap_apply]
    simp only [normalField, alphaPart, smul_mul_assoc, sub_mul, mul_assoc, add_sub_cancel]
  have h2 : K t y = 0 := by
    simp only [hK, spread_of_eq_zero hd h0, sub_self]
  have h3 (k : ℍ[ℝ]) : alphaMap (v t y) (direction he u y) (pathDeriv e K t y k) = 0 := by
    have h4 := pathDeriv_comp_foot hσ hd (A := fun _ z => imQ (direction he u z)) hN
      (p := (t, y)) hp
    have h5 : (spread σ d foot fun s z => η s z * imQ (direction he u z)) = fun s z =>
        spread σ d foot η s z * imQ (direction he u (foot (s, z)).2) :=
      funext₂ fun s z => (smul_mul_assoc _ _ _).symm
    have h6 := pathDeriv_add (e := e) (f := K)
      (g := fun s z => spread σ d foot η s z * imQ (direction he u z))
      (hKs.mdifferentiable (by simp) (t, y)) (hHn.mdifferentiable (by simp) (t, y)) k
    have h7 : (fun s z => K s z + spread σ d foot η s z * imQ (direction he u z)) = fun s z =>
        spread σ d foot η s z * imQ (direction he u (foot (s, z)).2) := by
      rw [hK, h5]
      simp only [sub_add_cancel]
    rw [h7, pathDeriv_quaternion_mul (p := (t, y)) (hH.mdifferentiable (by simp) _)
        (h4.1.mdifferentiableAt (by simp)),
      pathDeriv_quaternion_mul (p := (t, y)) (hH.mdifferentiable (by simp) _)
        (hN.mdifferentiable (by simp) _), h4.2, hf] at h6
    rw [← sub_eq_of_eq_add h6, add_sub_add_left_eq_sub, map_sub, spread_of_eq_zero hd h0]
    exact sub_eq_zero_of_eq ((alphaPart_mul_pathDeriv hn hn1 hηv _).trans
      (alphaPart_mul_pathDeriv hn hn1 hηv _).symm)
  rw [curveOperator, curveOperator, hB, mul_zero, mul_zero, sub_zero, sub_zero, h1,
    pathDirac_add ((isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hF hN).mdifferentiable (by simp) _)
      ((hA.clm_apply hKs).mdifferentiable (by simp) _), pathDirac_mul_direction hn hn1 hF,
    add_eq_left, pathDirac_eq_add _ _ (t, y)]
  simp only [derivMap_apply, pathDeriv_clm_apply (p := (t, y))
    (A := fun s z => alphaMap (v s z) (direction he u z)) (hA.mdifferentiable (by simp) _)
    (hKs.mdifferentiable (by simp) _), h2, h3, map_zero, mul_zero, add_zero, Finset.sum_const_zero,
    pathDirac_zero]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv hvl hv1

variable [CompactSpace Y]

/-- The size of the terms that are not complex linear. -/
theorem exists_norm_antilinearTerm_le : ∃ C, 0 ≤ C ∧ ∀ (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y), |s| ≤ 1 →
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) (t, y) →
      ‖antilinearTerm he u v s A φ V t y‖ ≤
        (C + ‖betaPart (v t y) (direction he u y) (φ t y)‖) * ‖V t y‖ := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_formDefect_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ : ∃ C, ∀ t y k, ‖pathDeriv e (fun t y => imQ (v t y)) t y (unit k)‖ ≤ C := by
    choose C hC using fun k => hvl [k]
    obtain ⟨C', hC'⟩ := Finite.exists_le C
    refine ⟨‖imQCLM‖ * C', fun t y k => ?_⟩
    have h3 := pathDeriv_comp (e := e) (f := v) (g := imQCLM) (t := t) (y := y)
      (hv.mdifferentiableAt (by simp)) imQCLM.differentiableAt (unit k)
    rw [imQCLM.fderiv] at h3
    exact h3 ▸ (imQCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hC k t y).trans (hC' k)) (norm_nonneg _))
  refine ⟨C₁ * (1 + 4 * |C₂|), by positivity, fun s A φ V t y hs hV => ?_⟩
  have h3 : ‖formDefect he s (fun t y => imQ (v t y)) t y‖ ≤ C₁ * (1 + 4 * |C₂|) := by
    refine (h1 s (fun t y => imQ (v t y)) t y hs).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    rw [norm_imQ (hv1 t y), Fin.sum_univ_four]
    linarith [h2 t y 0, h2 t y 1, h2 t y 2, h2 t y 3, le_abs_self C₂]
  rw [antilinearTerm_eq hv hv1 hu hu0 s A φ hV, add_mul]
  refine norm_add_le_of_le ?_ ?_
  · change ‖WithLp.toLp 2 ((1 / 2 : ℝ) • (formDefect he s (fun t y => imQ (v t y)) t y (V t y).fst *
      imQ (v t y)), (0 : ℍ[ℝ]))‖ ≤ _
    rw [WithLp.norm_toLp_fst, norm_smul, norm_mul, norm_imQ (hv1 t y), mul_one]
    have h4 := (ContinuousLinearMap.le_of_opNorm_le _ h3 (V t y).fst).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ (V t y)) (by positivity))
    rw [Real.norm_of_nonneg one_half_pos.le]
    linarith [norm_nonneg (formDefect he s (fun t y => imQ (v t y)) t y (V t y).fst)]
  · rw [norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one]

omit [CompactSpace Y] hvl in
/-- The terms that are not complex linear are symmetric, up to the direction of time. -/
theorem inner_antilinearTerm (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) {V W : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => W p.1 p.2)
      (t, y)) :
    ⟪antilinearTerm he u v s A φ V t y, W t y⟫ =
      ⟪antilinearTerm he u v (-s) A φ W t y, V t y⟫ := by
  rw [antilinearTerm_eq hv hv1 hu hu0 s A φ hV, antilinearTerm_eq hv hv1 hu hu0 (-s) A φ hW,
    inner_add_left, inner_geometryTerm hv hv1, inner_massTerm, ← inner_add_right, real_inner_comm]

omit [CompactSpace Y] hvl hv1 in
/-- The terms that are not complex linear, for variations with compact support. -/
theorem isCompactPath_antilinearTerm {A φ : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hU : IsTestField univ U) (s : ℝ) : IsCompactPath (antilinearTerm he u v s A φ U) := by
  have h1 := (hU.pathHessian (he := he) hu hu0 hA hφ s).isCompactPath
  have h2 := (((hU.turnPair (he := he) hu hu0 hv).pathHessian (he := he) hu hu0 hA hφ s).turnPair
    (he := he) hu hu0 hv).isCompactPath
  exact (h1.add h2).of_eq_zero ((h1.1.add h2.1).const_smul (1 / 2 : ℝ)) fun t y h => by
    rw [antilinearTerm, h, smul_zero]

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] hvl hv1 in
/-- Products with the terms that are not complex linear, in terms of products with values of the
linearised equations. -/
private theorem abs_integral_antilinearTerm_le {A φ : ℝ → Y → ℍ[ℝ]} {U V M M' : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hU : IsTestField univ U) (hV : IsTestField univ V) (hM : IsTestField univ M)
    (hM' : IsTestField univ M') (s T : ℝ) :
    |∫ p : ℝ × Y, ⟪antilinearTerm he u v s A φ U p.1 p.2, V p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤
      pathMean e (antilinearTerm he u v s A φ U) * pathMean e (fun t y => V t y - M t y) +
        |(∫ p : ℝ × Y, ⟪pathHessian he u s A φ U p.1 p.2, M p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) - T| +
        |(∫ p : ℝ × Y, ⟪pathHessian he u s A φ (fun t y =>
          turnPair (v t y) (direction he u y) (U t y)) p.1 p.2, M' p.1 p.2⟫
            ∂(volume.prod (frameVolume e))) - T| +
        pathMean e (pathHessian he u s A φ fun t y => turnPair (v t y) (direction he u y) (U t y)) *
          pathMean e fun t y => turnPair (v t y) (direction he u y) (M t y) - M' t y := by
  have hU' := hU.turnPair (he := he) hu hu0 hv
  have hL := (hU.pathHessian (he := he) hu hu0 hA hφ s).isCompactPath
  have hL' := (hU'.pathHessian (he := he) hu hu0 hA hφ s).isCompactPath
  have hE := isCompactPath_antilinearTerm (he := he) hu hu0 hv hA hφ hU s
  have hVM := (hV.sub hM).isCompactPath
  have hMM := ((hM.turnPair (he := he) hu hu0 hv).sub hM').isCompactPath
  have k0 := hE.abs_integral_inner_le he hVM
  have k1 := hL'.abs_integral_inner_le he hMM
  have i0 := hE.integrable_inner he hVM
  have i1 := (hL.integrable_inner he hM.isCompactPath).const_mul (1 / 2)
  have i2 := (hL'.integrable_inner he hM'.isCompactPath).const_mul (1 / 2)
  have i3 := (hL'.integrable_inner he hMM).const_mul (1 / 2)
  have key := integral_sub' ((i0.add i1).sub i2) i3
  rw [integral_sub' (i0.add i1) i2, integral_add' i0 i1, integral_const_mul, integral_const_mul,
    integral_const_mul] at key
  refine (congrArg abs ((integral_congr_ae (.of_forall fun p => ?_)).trans key)).trans_le ?_
  · have h2 : ⟪antilinearTerm he u v s A φ U p.1 p.2, M p.1 p.2⟫ =
        1 / 2 * ⟪pathHessian he u s A φ U p.1 p.2, M p.1 p.2⟫ - 1 / 2 *
          ⟪pathHessian he u s A φ (fun t y => turnPair (v t y) (direction he u y) (U t y)) p.1 p.2,
            turnPair (v p.1 p.2) (direction he u p.2) (M p.1 p.2)⟫ := by
      rw [antilinearTerm, real_inner_smul_left, inner_add_left, inner_turnPair]
      ring
    simp only [Pi.add_apply, Pi.sub_apply, inner_sub_right, h2]
    ring
  · rw [abs_le] at k0 k1 ⊢
    have h3 := neg_abs_le ((∫ p : ℝ × Y, ⟪pathHessian he u s A φ U p.1 p.2, M p.1 p.2⟫
      ∂(volume.prod (frameVolume e))) - T)
    have h4 := le_abs_self ((∫ p : ℝ × Y, ⟪pathHessian he u s A φ U p.1 p.2, M p.1 p.2⟫
      ∂(volume.prod (frameVolume e))) - T)
    have h5 := neg_abs_le ((∫ p : ℝ × Y, ⟪pathHessian he u s A φ (fun t y =>
      turnPair (v t y) (direction he u y) (U t y)) p.1 p.2, M' p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) - T)
    have h6 := le_abs_self ((∫ p : ℝ × Y, ⟪pathHessian he u s A φ (fun t y =>
      turnPair (v t y) (direction he u y) (U t y)) p.1 p.2, M' p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) - T)
    constructor <;> linarith

variable {κ : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)}
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hg : IsProfile κ g) (hκ : 0 < κ)

include hσ hd hc hΩ hg hκ

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] hu hu0 hv1 hd hc hΩ in
/-- The anticommuting part of the spinor of a thin vortex is bounded. -/
theorem exists_norm_betaPart_vortexSpinor_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) : ∃ C, 0 ≤ C ∧ ∀ ρ t y, 0 ≤ ρ →
      ‖betaPart (v t y) (direction he u y) (vortexSpinor κ g ρ σ B t y)‖ ≤ C := by
  obtain ⟨C₁, δ, h1⟩ := hg.exists_radialBounds hκ
  obtain ⟨C₂, h2⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  refine ⟨√(κ / 2) * C₁ ^ 2 * C₂, mul_nonneg (by positivity) (zero_le_one.trans h2.one_le),
    fun ρ t y hρ => ?_⟩
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  rw [betaPart_vortexSpinor hn1 hσ.imQ_mul hσ.imQ_mul_spinor, norm_smul, mul_assoc (√(κ / 2)),
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h1.one_sub_mul_exp_neg_nonneg hr))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h1.one_sub_mul_exp_neg_le_const hr)
    (Real.sqrt_nonneg _)) (h2.norm_spinor_le _ _) (norm_nonneg _) (by positivity)

/-- **The terms that are not complex linear** have small products near a curve whose linearised
equation is complex linear. -/
theorem exists_abs_integral_antilinearTerm_le
    (hB : ∀ t y, (t, y) ∈ Ω → σ t y = 0 → B t y = 0) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ) (U V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → IsTestField Ω U → IsTestField Ω V →
      let A := vortexForm he u v g ρ P σ
      let φ := vortexSpinor κ g ρ σ B
      ρ * |∫ p : ℝ × Y, ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, V p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
        C * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) *
          (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, ρ₁, h1⟩ :=
    exists_abs_integral_mode_sub_le hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ subset_rfl hΩ
  obtain ⟨C₂, ρ₂, h2⟩ := exists_norm_sub_mode_le hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ
  obtain ⟨C₃, hC₃, h3⟩ := exists_pathMean_turnPair_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_pathDeriv_le he (imQCLM.contMDiff.comp hn)
  obtain ⟨C₆, hC₆, h6⟩ := exists_norm_antilinearTerm_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₈, hC₈, h8⟩ := exists_sqrt_curveIntegral_curveOperator_le hu hu0 hv hvl hv1 hσ hd hc hΩ
  obtain ⟨C₉, hC₉, h9⟩ := exists_sqrt_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₇, hC₇, h7⟩ := exists_norm_betaPart_vortexSpinor_le hv hvl hσ hg hκ hn hn1
  obtain ⟨K, hK⟩ : ∃ K, K = C₆ + C₇ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C₅, ρ₅, hC₅, h5⟩ := exists_abs_integral_mul_mode_sub_le hu hu0 hv hvl hv1 hσ hd hc hΩ hg
    hκ subset_rfl hΩ (max C₄ (max C₁ (1 + 2 * K)))
  refine ⟨(K + (|C₁| + C₅) * (C₉ * d + C₈) + (1 + 2 * K) * (C₃ * (C₉ * d))) * |C₂|,
    max 1 (max ρ₁ (max ρ₂ ρ₅)), by have := hd.pos; positivity, fun ρ U V hρ hU hV => ?_⟩
  intro A φ
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, r1, r2, r5⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  obtain ⟨x, hx, hX, hxc, hE, hx'⟩ := h1 ρ U r1 hU
  obtain ⟨η, hη, hηΩ, hηv, hVη⟩ := h2 ρ r2 V hV
  -- the fields
  obtain ⟨U', hU'e⟩ : ∃ U' : ℝ → Y → SpinorPair, U' = fun t y =>
    turnPair (v t y) (direction he u y) (U t y) := ⟨_, rfl⟩
  have hU' : IsTestField Ω U' := hU'e ▸ hU.turnPair hu hu0 hv
  have hL {F : ℝ → Y → SpinorPair} (hF : IsTestField Ω F) :
      IsTestField Ω (pathHessian he u (-1) A φ F) := hF.pathHessian hu hu0 hA hφ (-1)
  have hUe (t : ℝ) (y : Y) : ‖antilinearTerm he u v (-1) A φ U t y‖ ≤ K * ‖U t y‖ := by
    refine (h6 (-1) A φ U t y (by simp) (hU.1.mdifferentiableAt (by simp))).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hK]
    exact add_le_add_right (h7 ρ t y hρ0.le) _
  have hL' {F : ℝ → Y → SpinorPair} (hF : IsTestField Ω F) := (hL hF).isCompactPath
  have hN : IsSmoothFunctionFamily fun (_ : ℝ) y => imQ (direction he u y) :=
    (imQCLM.contMDiff.comp hn).comp contMDiff_snd
  have hn2 (y : Y) : ‖imQ (direction he u y)‖ = 1 := norm_imQ (hn1 y)
  have hn3 (y : Y) := imQ_mul_self_of_dotProduct_self (hn1 y)
  obtain ⟨hηn, hηnΩ⟩ := hη.spread_mul hσ hd hηΩ (M := fun _ y => imQ (direction he u y)) hN
  obtain ⟨w, hwe⟩ : ∃ w, w = curveOperator he u P B σ (normalField he u v σ d foot η) := ⟨_, rfl⟩
  have hw : IsTestField univ w := by
    have := isTestField_curveOperator (he := he) (u := u) hn hσ.contMDiff hσ.contMDiff_form
      hσ.contMDiff_spinor (isTestField_normalField (he := he) (u := u) hn hv hηΩ)
    exact hwe ▸ ⟨this.1, this.2.1, subset_univ _⟩
  have hwη (t : ℝ) (y : Y) (_ : σ t y = 0) :
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y := by rw [hwe]
  have hwΩ := isTestField_spread_of_curveOperator hu hu0 hv hv1 hσ hd hc hΩ hηΩ hw hwη
  have hw' := (hw.spread_mul hσ hd hwΩ (M := fun _ y => imQ (direction he u y)) hN).1
  have hw'η (t : ℝ) (y : Y) (h0 : σ t y = 0) : w t y * imQ (direction he u y) =
      curveOperator he u P B σ (normalField he u v σ d foot fun s z =>
        η s z * imQ (direction he u z)) t y := by
    rw [hwe]
    by_cases hp : (t, y) ∈ Ω
    · exact (curveOperator_normalField_mul hn hn1 hv hσ.contMDiff hd hη.1 (hηv t y) h0
        (hB t y hp h0)).symm
    · have h10 {ξ : ℝ → Y → ℍ[ℝ]} (hξ : IsTestField Ω (spread σ d foot ξ)) :
          curveOperator he u P B σ (normalField he u v σ d foot ξ) t y = 0 := by
        rw [curveOperator_congr (η' := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.1 fun h =>
          hp ((isTestField_normalField (he := he) (u := u) hn hv hξ).2.2 h)), curveOperator_zero]
      rw [h10 hηΩ, h10 hηnΩ, zero_mul]
  -- the sizes of the turned variation
  have hle {F : ℝ → Y → SpinorPair} {C : ℝ} (hF : ∀ t y, ‖F t y‖ ≤ C * ‖U t y‖) (hC : 0 ≤ C) :
      pathMean e F ≤ C * pathMean e U := hU.isCompactPath.pathMean_le_mul he hC hF
  have hU'1 : pathMean e U' ≤ 1 * pathMean e U := hle (fun t y => by
    rw [hU'e, one_mul]
    exact (norm_turnPair (hv1 t y) (hn1 y) _).le) zero_le_one
  have hLU' : pathMean e (pathHessian he u (-1) A φ U') ≤
      1 * pathMean e (pathHessian he u (-1) A φ U) + 2 * K * pathMean e U := by
    refine (hL hU).pathMean_le_add he hU zero_le_one (by positivity) fun t y => ?_
    rw [← norm_turnPair (hv1 t y) (hn1 y), one_mul]
    have h10 : turnPair (v t y) (direction he u y) (pathHessian he u (-1) A φ U' t y) =
        (2 : ℝ) • antilinearTerm he u v (-1) A φ U t y - pathHessian he u (-1) A φ U t y := by
      rw [antilinearTerm, hU'e]
      module
    rw [h10]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, add_comm]
    linarith [hUe t y]
  obtain ⟨N, hNe⟩ : ∃ N, N = pathMean e U + pathMean e (pathHessian he u (-1) A φ U) := ⟨_, rfl⟩
  have hU0 := pathMean_nonneg (e := e) U
  have hLU0 := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U)
  have hN0 : 0 ≤ N := hNe ▸ add_nonneg hU0 hLU0
  have hKN {c : ℝ} (h : c ≤ max C₄ (max C₁ (1 + 2 * K))) :
      c * N ≤ max C₄ (max C₁ (1 + 2 * K)) * N := mul_le_mul_of_nonneg_right h hN0
  have j0 := hx' η w hη hηΩ hηv hw hwη
  have j1 := (h5 ρ N (fun _ y => imQ (direction he u y)) x U U' r5 hN (fun t y => (hn2 y).le)
    (fun t y k => (h4 k t y).trans (le_max_left _ _)) hU hU' (fun t y => by rw [hU'e]; rfl) hx hX
    (hNe ▸ le_add_of_nonneg_right hLU0) ((hE.trans_eq (by rw [hNe])).trans
      (hKN ((le_max_left C₁ _).trans (le_max_right _ _))))
    (le_trans (by rw [hNe]; nlinarith) (hKN ((le_max_right C₁ _).trans (le_max_right _ _))))
      (fun t y => η t y * imQ (direction he u y)) (fun t y => w t y * imQ (direction he u y)) hηn
        hηnΩ (fun t y => by rw [← mul_assoc, hηv]) hw' hw'η).1
  simp only [norm_mul, hn2, mul_one, inner_mul_imQ_mul_imQ (hn1 _)] at j1
  -- the modes
  have hM {ξ : ℝ → Y → ℍ[ℝ]} (hξ : IsTestField Ω (spread σ d foot ξ)) : IsTestField Ω
      (mode v e κ g ρ σ (normalField he u v σ d foot ξ)) :=
    isTestField_mode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul (isTestField_normalField hn hv hξ)
  have hΩu {F : ℝ → Y → SpinorPair} (hF : IsTestField Ω F) : IsTestField univ F :=
    ⟨hF.1, hF.2.1, subset_univ _⟩
  have g1 := isCurveFunction_norm_sq hd hη hηΩ
  have g2 := isCurveFunction_norm_sq hd hw hwΩ
  have hS := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc g1 g2 1 1
    (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) fun t y _ => by rw [one_mul, one_mul]
  have key := abs_integral_antilinearTerm_le (he := he) hu hu0 hv hA hφ (hΩu hU) (hΩu hV)
    (hΩu (hM hηΩ)) (hΩu (hM hηnΩ)) (-1) ((∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
      curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫)
  rw [← hU'e] at key
  rw [← hNe] at j0 ⊢
  refine mul_le_of_errors hρ0 key hN0 hK0 hd.pos.le (curveMeanOne_nonneg hd.pos foot η)
    (pathMean_nonneg _) (pathMean_nonneg _) hC₃ hC₅ ?_ (hVη.trans ?_) j0 j1 ?_
    (h3 ρ η hρ1 hη hηΩ) (Real.sqrt_nonneg _) ?_ ((h9 η hη hηΩ).trans (mul_le_mul_of_nonneg_left
      (pathMean_spread_le hd.pos foot η) hC₉)) (h8 η w hη hηΩ hw hwη) hC₈ hC₉
  · exact (hle hUe hK0).trans (mul_le_mul_of_nonneg_left (hNe ▸ le_add_of_nonneg_right hLU0) hK0)
  · rw [add_comm (pathMean e V)]
    exact mul_le_mul_of_nonneg_right (le_abs_self C₂)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
  · rw [hNe]
    nlinarith
  · have g3 := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hη hηΩ
    have g4 := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hwΩ
    rw [hS, one_mul, one_mul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [Real.sq_sqrt g3, Real.sq_sqrt g4, mul_nonneg (Real.sqrt_nonneg (curveIntegral e σ foot
      fun t y => ‖η t y‖ ^ 2)) (Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2))]

end SeibergWitten.VortexSurface
