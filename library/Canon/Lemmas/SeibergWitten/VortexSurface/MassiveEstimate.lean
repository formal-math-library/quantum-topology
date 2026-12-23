/-
The linearised Seiberg-Witten equations on the product where the spinor is large.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField
import Canon.Lemmas.SeibergWitten.VortexSurface.Symbol

/-!
# The linearised equations where the spinor is large

The linearised Seiberg-Witten equations on the product control the first derivatives of a variation.
Where the spinor is large and nearly parallel it works like a mass.

## Main results

* `SeibergWitten.VortexSurface.exists_integral_massive_le`: the estimate where the spinor is large.
* `SeibergWitten.VortexSurface.exists_pathMeanOne_le`: the estimate of the first derivatives.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The product of the linearised equations and the mass term contains no derivatives of the
variation, up to a divergence. -/
theorem two_mul_inner_pathHessian (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {A φ : ℝ → Y → ℍ[ℝ]}
    {V : ℝ → Y → SpinorPair}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (s t : ℝ) (y : Y) :
    2 * ⟪pathHessian he u s A φ V t y, massTerm (φ t y * imQ (direction he u y)) (V t y)⟫ =
      2 * (‖φ t y‖ ^ 2 * ‖V t y‖ ^ 2) +
        2 * ⟪sliceTerm u 0 he y (V t y), massTerm (φ t y * imQ (direction he u y)) (V t y)⟫ +
        ∑ k, (pathDeriv e (fun t y => ⟪pathSymbol s (unit k) (V t y),
            massTerm (φ t y * imQ (direction he u y)) (V t y)⟫) t y (unit k) -
          ⟪pathSymbol s (unit k) (V t y), massTerm (spinorDeriv he u A φ t y (unit k) *
            imQ (direction he u y) + φ t y * pathDeriv e (fun _ y => imQ (direction he u y)) t y
              (unit k)) (V t y)⟫) := by
  set N : ℝ → Y → ℍ[ℝ] := fun _ y => imQ (direction he u y) with hN
  have hNs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => N p.1 p.2 :=
    (imQCLM.contMDiff.comp hn).comp contMDiff_snd
  have hN2 (y : Y) : N t y * N t y = -1 := imQ_mul_self_of_unit (hn1 y)
  have hχ := isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hφ hNs
  have hM := isSmoothFunctionFamily_bilin massTerm hχ hV
  have h1 (k : Fin 4) : pathDeriv e (fun t y => ⟪pathSymbol s (unit k) (V t y),
      massTerm (φ t y * N t y) (V t y)⟫) t y (unit k) =
        2 * ⟪pathSymbol s (unit k) (pathDeriv e V t y (unit k)), massTerm (φ t y * N t y) (V t y)⟫ +
        ⟪pathSymbol s (unit k) (V t y), massTerm (spinorDeriv he u A φ t y (unit k) * N t y +
          φ t y * pathDeriv e N t y (unit k)) (V t y)⟫ -
        1 / 2 * (⟪A t y, unit k⟫ * ⟪pathSymbol s (unit k) (V t y), massTerm (φ t y) (V t y)⟫) := by
    have hS : IsSmoothFunctionFamily fun t y => symbolBilin s (unit k) (V t y) :=
      IsSmoothFunctionFamily.clm_comp hV _
    have h2 := pathDeriv_bilin (e := e) (t := t) (y := y) (innerSL ℝ (E := SpinorPair))
      (f := fun t y => symbolBilin s (unit k) (V t y))
      (g := fun t y => massTerm (φ t y * N t y) (V t y))
      (hS.mdifferentiableAt (by simp)) (hM.mdifferentiableAt (by simp)) (unit k)
    have h3 := pathDeriv_bilin (e := e) (t := t) (y := y) massTerm
      (f := fun t y => φ t y * N t y)
      (hχ.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)) (unit k)
    have h4 := pathDeriv_bilin (e := e) (t := t) (y := y) (.mul ℝ ℍ[ℝ])
      (hφ.mdifferentiableAt (by simp)) (hNs.mdifferentiableAt (by simp)) (unit k)
    have h5 := pathDeriv_comp (e := e) (t := t) (y := y) (g := symbolBilin s (unit k))
      (hV.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) (unit k)
    rw [ContinuousLinearMap.fderiv] at h5
    have h6 : spinorDeriv he u A φ t y (unit k) * N t y = pathDeriv e φ t y (unit k) * N t y +
        (1 / 2 * ⟪A t y, unit k⟫) • φ t y := by
      rw [VortexSurface.spinorDeriv, sub_mul, smul_mul_assoc, mul_assoc, hN2, mul_neg_one, smul_neg,
        sub_neg_eq_add]
    refine h2.trans ?_
    rw [h3, show pathDeriv e (fun t y => φ t y * N t y) t y (unit k) = _ from h4, h5, h6]
    show ⟪(_ : SpinorPair), _⟫ + ⟪(_ : SpinorPair), _⟫ = _
    simp only [symbolBilin_apply, ContinuousLinearMap.mul_apply', map_add, map_smul, add_apply,
      smul_apply, inner_add_right, real_inner_smul_right]
    rw [inner_pathSymbol_massTerm s (unit k) (φ t y * N t y) (V t y)]
    ring
  have h2 : ∑ k, ⟪A t y, unit k⟫ * ⟪pathSymbol s (unit k) (V t y), massTerm (φ t y) (V t y)⟫ =
      ⟪pathSymbol s (A t y) (V t y), massTerm (φ t y) (V t y)⟫ := by
    conv_rhs => rw [← sum_inner_smul_unit (A t y), ← symbolBilin_apply]
    simp only [map_sum, map_smul, sum_apply, smul_apply, sum_inner, real_inner_smul_left,
      symbolBilin_apply]
  have h3 := two_mul_inner_fieldTerm s (hn1 y) (A t y) (φ t y) (V t y)
  rw [Finset.sum_congr rfl fun k _ => congrArg (· - _) (h1 k), pathHessian, inner_add_left,
    inner_add_left, mul_add, mul_add, h3, sum_inner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]
  ring

/-- The covariant derivative of a smooth spinor is smooth. -/
theorem contMDiff_spinorDeriv (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {A φ : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) (h : ℍ[ℝ]) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => spinorDeriv he u A φ p.1 p.2 h := by
  have h1 : IsSmoothFunctionFamily fun t y => ((1 / 2 : ℝ) • innerSL ℝ h) (A t y) :=
    IsSmoothFunctionFamily.clm_comp (u := A) hA _
  refine (contMDiff_pathDeriv he hφ h).sub ((h1.smul (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hφ
    (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)))).congr fun p => ?_)
  simp [real_inner_comm h]
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The product of the symbol and the mass term is a test field. -/
theorem isTestField_inner_massTerm {χ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {Ω : Set (ℝ × Y)}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hV : IsTestField Ω V) (s : ℝ) (c : ℍ[ℝ]) :
    IsTestField Ω fun t y => ⟪pathSymbol s c (V t y), massTerm (χ t y) (V t y)⟫ :=
  hV.bilin ((innerSL ℝ (E := SpinorPair)).comp (symbolBilin s c))
    (isSmoothFunctionFamily_bilin massTerm hχ hV.1)

/-- The estimate where the spinor is large, at a point and up to a divergence. -/
theorem sum_pathDeriv_add_le_norm_pathHessian_sq
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {A φ : ℝ → Y → ℍ[ℝ]}
    {V : ℝ → Y → SpinorPair} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    {t : ℝ} {y : Y} {B₀ B₁ : ℝ} (hB₀ : ‖sliceTerm u 0 he y‖ ≤ B₀)
    (hB₁ : ∀ k, ‖pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit k)‖ ≤ B₁) :
    ∑ k, pathDeriv e (fun t y => ⟪pathSymbol s (unit k) (V t y),
        massTerm (φ t y * imQ (direction he u y)) (V t y)⟫) t y (unit k) +
      (‖φ t y‖ ^ 2 - (∑ k, ‖spinorDeriv he u A φ t y (unit k)‖) - (2 * B₀ + 4 * B₁) * ‖φ t y‖) *
        ‖V t y‖ ^ 2 ≤ ‖pathHessian he u s A φ V t y‖ ^ 2 := by
  have h3 := two_mul_inner_pathHessian (A := A) hn hn1 hφ hV s t y
  have h4 := norm_sub_sq_real (pathHessian he u s A φ V t y)
    (massTerm (φ t y * imQ (direction he u y)) (V t y))
  have h5 := sq_nonneg ‖pathHessian he u s A φ V t y -
    massTerm (φ t y * imQ (direction he u y)) (V t y)‖
  have h6 : ‖massTerm (φ t y * imQ (direction he u y)) (V t y)‖ = ‖φ t y‖ * ‖V t y‖ := by
    rw [norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one]
  have h7 : |⟪sliceTerm u 0 he y (V t y),
      massTerm (φ t y * imQ (direction he u y)) (V t y)⟫| ≤ B₀ * ‖φ t y‖ * ‖V t y‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h8 := ((sliceTerm u 0 he y).le_opNorm (V t y)).trans
      (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _))
    rw [h6]
    refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans (le_of_eq ?_)
    ring
  have h8 (k : Fin 4) : |⟪pathSymbol s (unit k) (V t y), massTerm (spinorDeriv he u A φ t y
      (unit k) * imQ (direction he u y) + φ t y * pathDeriv e (fun _ y => imQ (direction he u y)) t
        y (unit k)) (V t y)⟫| ≤
          (‖spinorDeriv he u A φ t y (unit k)‖ + B₁ * ‖φ t y‖) * ‖V t y‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_pathSymbol hs, norm_massTerm, norm_unit, one_mul, ← mul_assoc, mul_comm ‖V t y‖,
      mul_assoc, ← sq]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_imQ (hn1 y), mul_one, mul_comm B₁]
    gcongr
    exact hB₁ k
  have h9 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (abs_le.1 (h8 k)).2
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h9
  rw [Finset.sum_sub_distrib] at h3
  rw [h6] at h4
  push_cast at h9
  have h10 := (abs_le.1 h7).1
  nlinarith

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The linearised equations of a test field. -/
theorem IsTestField.pathHessian {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {Ω : Set (ℝ × Y)}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : IsTestField Ω V) (s : ℝ) : IsTestField Ω (pathHessian he u s A φ V) := by
  have h1 : tsupport (fun p : ℝ × Y => VortexSurface.pathHessian he u s A φ V p.1 p.2) ⊆
      tsupport fun p : ℝ × Y => V p.1 p.2 := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
    by_contra h2
    have h3 := notMem_tsupport_iff_eventuallyEq.1 h2
    have h4 : V p.1 p.2 = 0 := h3.self_of_nhds
    refine hp ?_
    show VortexSurface.pathHessian he u s A φ V p.1 p.2 = 0
    rw [VortexSurface.pathHessian, h4, pathDeriv_congr (g := fun _ _ => 0) h3]
    simp [← symbolBilin_apply, VortexSurface.pathDeriv, frameDeriv_fun_const, fieldTerm]
  exact ⟨contMDiff_pathHessian hu hu0 hA hφ hV.1 s, hV.2.1.mono' ((subset_tsupport _).trans h1),
    h1.trans hV.2.2⟩

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
/-- **The estimate where the spinor is large** and nearly parallel. The constant is a sum of bounds
for the frame and for the direction. -/
theorem integral_massive_le {B₀ B₁ C₁ : ℝ} (hB₀ : ∀ y, ‖sliceTerm u 0 he y‖ ≤ B₀)
    (hB₁ : ∀ k t y, ‖pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit k)‖ ≤ B₁)
    (hC₁ : 0 ≤ C₁) (h2 : ∀ (f : ℝ → Y → ℝ) (k : Fin 4), IsTestField Set.univ f →
      |∫ p : ℝ × Y, pathDeriv e f p.1 p.2 (unit k) ∂(volume.prod (frameVolume e))| ≤
        C₁ * ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)))
    {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {s : ℝ}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : IsTestField Set.univ V) (hs : s = 1 ∨ s = -1) :
    ∫ p : ℝ × Y, (‖φ p.1 p.2‖ ^ 2 - (∑ k, ‖spinorDeriv he u A φ p.1 p.2 (unit k)‖) -
        (2 * B₀ + 4 * B₁ + 4 * C₁) * ‖φ p.1 p.2‖) * ‖V p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e)) ≤ pathMean e (pathHessian he u s A φ V) ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu0 y)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hn
  set g : Fin 4 → ℝ → Y → ℝ := fun k t y => ⟪pathSymbol s (unit k) (V t y),
    massTerm (φ t y * imQ (direction he u y)) (V t y)⟫
  have hgs (k : Fin 4) : IsTestField Set.univ (g k) := isTestField_inner_massTerm
    (χ := fun _ y => _ * imQ (direction he u y)) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) hφ
      (LargeField.isSmoothFunctionFamily_const hN)) hV s _
  have hgle (k : Fin 4) (t : ℝ) (y : Y) : |g k t y| ≤ ‖φ t y‖ * ‖V t y‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_pathSymbol hs, norm_massTerm, norm_mul, norm_imQ (hn1 y), norm_unit]
    ring
  set Q : ℝ × Y → ℝ := fun p => ‖φ p.1 p.2‖ ^ 2 -
    (∑ k, ‖spinorDeriv he u A φ p.1 p.2 (unit k)‖) - (2 * B₀ + 4 * B₁) * ‖φ p.1 p.2‖ with hQ
  have hφc := hφ.continuous.norm
  have i1 := hV.integrable_mul_norm_sq he hφc
  have i2 : Integrable (fun p => Q p * ‖V p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    hV.integrable_mul_norm_sq he (((hφc.pow 2).sub (continuous_finsetSum _ fun k _ =>
      (contMDiff_spinorDeriv hn hA hφ (unit k)).continuous.norm)).sub (continuous_const.mul hφc))
  have i4 (k : Fin 4) := ((hgs k).pathDeriv he (unit k)).integrable he
  have h3 := integral_mono ((integrable_finsetSum Finset.univ fun k _ => i4 k).add i2)
    ((IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s).integrable_norm_sq he)
    fun p => sum_pathDeriv_add_le_norm_pathHessian_sq (A := A) hn hn1 hs hφ hV.1 (t := p.1)
      (hB₀ p.2) fun k => hB₁ k p.1 p.2
  have h4 (k : Fin 4) : -(C₁ * ∫ p : ℝ × Y, ‖φ p.1 p.2‖ * ‖V p.1 p.2‖ ^ 2
      ∂(volume.prod (frameVolume e))) ≤
        ∫ p : ℝ × Y, pathDeriv e (g k) p.1 p.2 (unit k) ∂(volume.prod (frameVolume e)) := by
    refine (neg_le_neg ?_).trans (abs_le.1 (h2 (g k) k (hgs k))).1
    exact mul_le_mul_of_nonneg_left (integral_mono ((hgs k).integrable he).abs i1
      fun p => hgle k p.1 p.2) hC₁
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h4 k
  rw [← integral_finsetSum _ fun k _ => i4 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h5
  have h6 := (integral_sub i2 (i1.const_mul (4 * C₁))).trans
    (congrArg _ (integral_const_mul _ _))
  have h7 := integral_add (integrable_finsetSum Finset.univ fun k _ => i4 k) i2
  rw [pathMean_sq]
  refine le_trans ?_ (h7.ge.trans h3)
  push_cast at h5
  refine le_trans (le_of_eq ?_) (show (∫ p : ℝ × Y, Q p * ‖V p.1 p.2‖ ^ 2
    ∂(volume.prod (frameVolume e))) - 4 * C₁ * (∫ p : ℝ × Y, ‖φ p.1 p.2‖ * ‖V p.1 p.2‖ ^ 2
      ∂(volume.prod (frameVolume e))) ≤ _ by linarith)
  rw [← h6]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hQ]
  ring

/-- **The estimate where the spinor is large** and nearly parallel. -/
theorem exists_integral_massive_le : ∃ C : ℝ, ∀ (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
    (s : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsTestField Set.univ V → s = 1 ∨ s = -1 →
      ∫ p : ℝ × Y, (‖φ p.1 p.2‖ ^ 2 - (∑ k, ‖spinorDeriv he u A φ p.1 p.2 (unit k)‖) -
          C * ‖φ p.1 p.2‖) * ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
        pathMean e (pathHessian he u s A φ V) ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨B₁, -, hB₁⟩ := exists_norm_pathDeriv_le he (imQCLM.contMDiff.comp hn)
  obtain ⟨C₁, hC₁, h2⟩ := exists_abs_integral_pathDeriv_le he
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B₀, hB₀⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  exact ⟨2 * B₀ + 4 * B₁ + 4 * C₁, fun A φ V s hA hφ hV hs =>
    integral_massive_le hu hu0 (fun y => hB₀ ⟨y, rfl⟩) hB₁ hC₁ h2 hA hφ hV hs⟩

/-- **The estimate of the first derivatives.** -/
theorem exists_pathMeanOne_le : ∃ C : ℝ, ∀ (M s : ℝ) (Ω : Set (ℝ × Y)) (A φ : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair), 1 ≤ M → s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ‖A t y‖ ≤ M ∧ ‖φ t y‖ ≤ M) → IsTestField Ω V →
      pathMeanOne e V ≤ C * (pathMean e (pathHessian he u s A φ V) + M * pathMean e V) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu0 y)
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B, hB⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  obtain ⟨C, hC, h1⟩ := exists_abs_pathMean_symbol_sub_le he
  refine ⟨1 + 2 * (|B| + 2) + 4 * C, fun M s Ω A φ V hM hs hA hφ hΩ hV => ?_⟩
  have hV' : IsTestField Set.univ V := ⟨hV.1, hV.2.1, Set.subset_univ _⟩
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s
  set X := ∑ k, pathMean e (fun t y => pathDeriv e V t y (unit k))
  have h2 := h1 V s hV' hs
  have h3 : pathMean e (fun t y => ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k))) ≤
      pathMean e (VortexSurface.pathHessian he u s A φ V) + (|B| + 2 * M) * pathMean e V := by
    rw [← one_mul (pathMean e (VortexSurface.pathHessian he u s A φ V))]
    refine hL.pathMean_le_add he hV zero_le_one (by positivity) fun t y => ?_
    have h3 : ‖fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)‖ ≤ 2 * M * ‖V t y‖ := by
      refine (norm_fieldTerm_le hs (hn1 y) _ _ _).trans ?_
      rcases eq_or_ne (V t y) 0 with h0 | h0
      · simp [h0]
      · obtain ⟨h4, h5⟩ := hΩ t y (hV.2.2 (subset_tsupport _ h0))
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 := ((sliceTerm u 0 he y).le_opNorm (V t y)).trans
      (mul_le_mul_of_nonneg_right ((hB ⟨y, rfl⟩).trans (le_abs_self _)) (norm_nonneg _))
    have h5 : ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k)) =
        VortexSurface.pathHessian he u s A φ V t y - (sliceTerm u 0 he y (V t y) +
          fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)) := by
      rw [VortexSurface.pathHessian]
      abel
    rw [h5]
    linarith [norm_sub_le (VortexSurface.pathHessian he u s A φ V t y) (sliceTerm u 0 he y (V t y) +
      fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)), norm_add_le
        (sliceTerm u 0 he y (V t y)) (fieldTerm s (direction he u y) (A t y) (φ t y) (V t y))]
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k => pathMean e (fun t y => pathDeriv e V t y (unit k)))
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have hv := pathMean_nonneg (e := e) V
  have hl := pathMean_nonneg (e := e) (VortexSurface.pathHessian he u s A φ V)
  have hX : 0 ≤ X := Finset.sum_nonneg fun k _ => pathMean_nonneg _
  set P := pathMean e (VortexSurface.pathHessian he u s A φ V) + M * pathMean e V with hP
  have hvP : pathMean e V ≤ P := by nlinarith
  have h5 : pathMean e (fun t y => ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k))) ≤
      (|B| + 2) * P := by
    refine h3.trans ?_
    nlinarith [abs_nonneg B, mul_nonneg (abs_nonneg B) hv, mul_nonneg (abs_nonneg B) hl,
      mul_nonneg (mul_nonneg (abs_nonneg B) hv) (sub_nonneg.2 hM)]
  have h6 := pow_le_pow_left₀ (pathMean_nonneg _) h5 2
  have h7 : X ≤ (2 * (|B| + 2) + 4 * C) * P := by
    have hP0 : 0 ≤ P := hv.trans hvP
    have hb : 0 ≤ 2 * ((|B| + 2) * P) := by positivity
    have hc : 0 ≤ 4 * C * P := by positivity
    by_contra h
    rw [not_le] at h
    have h8 : X * X ≤ (2 * ((|B| + 2) * P)) * (2 * ((|B| + 2) * P)) + 4 * C * P * X := by
      have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvP hX) hC
      have h10 := (abs_le.1 h2).1
      change -(C * (pathMean e V * X)) ≤ _ at h10
      change X ^ 2 ≤ _ at h4
      push_cast at h4
      linarith [sq X, sq (2 * ((|B| + 2) * P)), mul_pow 2 ((|B| + 2) * P) 2]
    have h10 : 2 * ((|B| + 2) * P) ≤ X := by linarith
    have h11 := mul_lt_mul_of_pos_right h (by linarith : 0 < X)
    linarith [mul_le_mul_of_nonneg_left h10 hb]
  rw [pathMeanOne]
  linarith

end SeibergWitten.VortexSurface
