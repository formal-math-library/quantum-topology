/-
The symbol of the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Dirac
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean

/-!
# The symbol of the linearised equations

The symbol of the linearised Seiberg-Witten equations on the product is a Clifford multiplication.
So its value on the derivatives of a variation has the same norm in mean square as the derivatives,
up to terms of lower order.

## Main results

* `SeibergWitten.VortexSurface.inner_pathSymbol`: the rule of Clifford.
* `SeibergWitten.VortexSurface.exists_abs_pathMean_symbol_sub_le`: the symbol on derivatives.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The symbol of the linearised equations is bilinear. -/
def symbolBilin (s : ℝ) : ℍ[ℝ] →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (pathSymbol s)
      (fun c c' V => by
        refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> ext <;> simp [pathSymbol] <;> ring)
      (fun r c V => by
        refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> ext <;> simp [pathSymbol] <;> ring)
      (fun c V W => by
        rw [pathSymbol, WithLp.add_fst, WithLp.add_snd, mul_add, mul_add]
        rfl)
      (fun r c V => by
        rw [pathSymbol, WithLp.smul_fst, WithLp.smul_snd, mul_smul_comm, mul_smul_comm]
        rfl)))

theorem symbolBilin_apply (s : ℝ) (c : ℍ[ℝ]) (V : SpinorPair) :
    symbolBilin s c V = pathSymbol s c V :=
  rfl

/-- The rule of Clifford for the symbol. -/
theorem inner_pathSymbol {s : ℝ} (hs : s = 1 ∨ s = -1) (c d : ℍ[ℝ]) (V W : SpinorPair) :
    ⟪pathSymbol s c V, pathSymbol s d W⟫ + ⟪pathSymbol s d V, pathSymbol s c W⟫ =
      2 * ⟪c, d⟫ * ⟪V, W⟫ := by
  obtain ⟨p, q⟩ := V
  obtain ⟨p', q'⟩ := W
  rcases hs with rfl | rfl
  · simp [pathSymbol, WithLp.prod_inner_apply, Quaternion.inner_def]
    ring
  · simp [pathSymbol, WithLp.prod_inner_apply, Quaternion.inner_def]
    ring

/-- The length of the values of the symbol. -/
theorem norm_pathSymbol {s : ℝ} (hs : s = 1 ∨ s = -1) (c : ℍ[ℝ]) (V : SpinorPair) :
    ‖pathSymbol s c V‖ = ‖c‖ * ‖V‖ := by
  have h := inner_pathSymbol hs c c V V
  simp only [real_inner_self_eq_norm_sq] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  linarith [mul_pow ‖c‖ ‖V‖ 2]

/-- The length of the values of the mass term. -/
theorem norm_massTerm (χ : ℍ[ℝ]) (V : SpinorPair) : ‖massTerm χ V‖ = ‖χ‖ * ‖V‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, norm_massTerm_sq]

/-- The product of the symbol and the mass term is symmetric. -/
theorem inner_pathSymbol_massTerm (s : ℝ) (c χ : ℍ[ℝ]) (V W : SpinorPair) :
    ⟪pathSymbol s c V, massTerm χ W⟫ = ⟪pathSymbol s c W, massTerm χ V⟫ := by
  obtain ⟨p, q⟩ := V
  obtain ⟨p', q'⟩ := W
  simp [pathSymbol, massTerm_apply, WithLp.prod_inner_apply, Quaternion.inner_def]
  ring

/-- The product of the mass term and the term with the one-form. -/
theorem two_mul_inner_fieldTerm (s : ℝ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (a φ : ℍ[ℝ])
    (V : SpinorPair) : 2 * ⟪fieldTerm s n a φ V, massTerm (φ * imQ n) V⟫ =
      2 * (‖φ‖ ^ 2 * ‖V‖ ^ 2) - 1 / 2 * ⟪pathSymbol s a V, massTerm φ V⟫ := by
  have h1 : imQ n * star (imQ n) = 1 := by
    have h : star (imQ n) = -imQ n := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h, mul_neg, imQ_mul_self_of_unit hn, neg_neg]
  have h2 (x y : ℍ[ℝ]) : ⟪x * imQ n, y * imQ n⟫ = ⟪x, y⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, mul_assoc, ← mul_assoc (imQ n), h1,
      one_mul]
  have h3 : ‖φ * imQ n‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h2, real_inner_self_eq_norm_sq]
  have h4 : ⟪WithLp.toLp 2 ((0 : ℍ[ℝ]), (1 / 2 : ℝ) • ((a.im - (s * a.re : ℝ)) * V.snd * imQ n)),
      massTerm (φ * imQ n) V⟫ = 1 / 2 * ⟪(a.im - (s * a.re : ℝ)) * V.snd, V.fst * φ⟫ := by
    rw [massTerm_apply, WithLp.prod_inner_apply, inner_zero_left, zero_add, real_inner_smul_left,
      ← mul_assoc V.fst, h2]
  rw [fieldTerm, inner_add_left, real_inner_self_eq_norm_sq, norm_massTerm_sq, h3, mul_add, h4]
  obtain ⟨p, q⟩ := V
  simp [pathSymbol, massTerm_apply, WithLp.prod_inner_apply, Quaternion.inner_def]
  ring

/-- The size of the terms that are linear in the field. -/
theorem norm_fieldTerm_le {s : ℝ} (hs : s = 1 ∨ s = -1) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (a φ : ℍ[ℝ]) (V : SpinorPair) : ‖fieldTerm s n a φ V‖ ≤ (‖φ‖ + ‖a‖) * ‖V‖ := by
  have h1 : ‖a.im - (s * a.re : ℝ)‖ = ‖a‖ := by
    rcases hs with rfl | rfl
    · rw [← norm_star a, ← norm_neg (star a)]
      congr 1
      ext <;> simp
    · congr 1
      ext <;> simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_massTerm, norm_mul, norm_imQ hn, mul_one, add_mul, WithLp.norm_toLp_snd, norm_smul,
    norm_mul, norm_mul, norm_imQ hn, h1, Real.norm_of_nonneg (by norm_num)]
  have h2 := WithLp.norm_snd_le _ V
  nlinarith [norm_nonneg a, norm_nonneg V, norm_nonneg V.snd, mul_le_mul_of_nonneg_left h2
    (norm_nonneg a), mul_nonneg (norm_nonneg a) (norm_nonneg V)]

/-- The units are orthonormal. -/
theorem inner_unit (j k : Fin 4) : ⟪unit j, unit k⟫ = if j = k then (1 : ℝ) else 0 := by
  have h : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  rw [h, Quaternion.inner_def]
  fin_cases j <;> fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The units have length one. -/
theorem norm_unit (k : Fin 4) : ‖unit k‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((real_inner_self_eq_norm_sq _).symm.trans ((inner_unit k k).trans (if_pos rfl)))

/-- The components of a quaternion. -/
theorem sum_inner_smul_unit (q : ℍ[ℝ]) : ∑ k, ⟪q, unit k⟫ • unit k = q := by
  have h : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  simp only [Fin.sum_univ_four, h]
  ext <;> simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The product of the values of the symbol at two units. It is skew. -/
def symbolProduct (s : ℝ) (j k : Fin 4) : SpinorPair →L[ℝ] SpinorPair →L[ℝ] ℝ :=
  (innerSL ℝ (E := SpinorPair)).bilinearComp (symbolBilin s (unit j)) (symbolBilin s (unit k)) -
    ⟪unit j, unit k⟫ • innerSL ℝ

theorem symbolProduct_apply (s : ℝ) (j k : Fin 4) (V W : SpinorPair) : symbolProduct s j k V W =
    ⟪pathSymbol s (unit j) V, pathSymbol s (unit k) W⟫ - ⟪unit j, unit k⟫ * ⟪V, W⟫ :=
  rfl

theorem symbolProduct_swap {s : ℝ} (hs : s = 1 ∨ s = -1) (j k : Fin 4) (V W : SpinorPair) :
    symbolProduct s j k V W = -symbolProduct s j k W V := by
  have h := inner_pathSymbol hs (unit j) (unit k) V W
  rw [symbolProduct_apply, symbolProduct_apply, real_inner_comm V W,
    real_inner_comm (pathSymbol s (unit k) V)]
  linarith

theorem abs_symbolProduct_le {s : ℝ} (hs : s = 1 ∨ s = -1) (j k : Fin 4) (V W : SpinorPair) :
    |symbolProduct s j k V W| ≤ 2 * ‖V‖ * ‖W‖ := by
  have h2 := abs_real_inner_le_norm (pathSymbol s (unit j) V) (pathSymbol s (unit k) W)
  have h3 := abs_real_inner_le_norm (unit j) (unit k)
  have h4 := abs_real_inner_le_norm V W
  rw [norm_pathSymbol hs, norm_pathSymbol hs, norm_unit, norm_unit, one_mul, one_mul] at h2
  rw [norm_unit, norm_unit, one_mul] at h3
  rw [symbolProduct_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg ⟪V, W⟫, abs_nonneg ⟪unit j, unit k⟫]

theorem norm_sum_pathSymbol_sq (s : ℝ) (V : Fin 4 → SpinorPair) :
    ‖∑ k, pathSymbol s (unit k) (V k)‖ ^ 2 =
      ∑ k, ‖V k‖ ^ 2 + ∑ j, ∑ k, symbolProduct s j k (V j) (V k) := by
  have h1 (j k : Fin 4) : ⟪unit j, unit k⟫ * ⟪V j, V k⟫ = if j = k then ‖V k‖ ^ 2 else 0 := by
    rw [inner_unit]
    split_ifs with h
    · rw [h, one_mul, real_inner_self_eq_norm_sq]
    · rw [zero_mul]
  simp only [symbolProduct_apply, Finset.sum_sub_distrib, h1]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- The square of a value of the symbol. -/
theorem pathMean_sum_pathSymbol_sq {Ω : Set (ℝ × Y)} {X : Fin 4 → ℝ → Y → SpinorPair}
    (hX : ∀ k, IsTestField Ω (X k)) (s : ℝ) :
    pathMean e (fun t y => ∑ k, pathSymbol s (unit k) (X k t y)) ^ 2 =
      ∑ k, pathMean e (X k) ^ 2 + ∑ j, ∑ k, ∫ p : ℝ × Y,
        symbolProduct s j k (X j p.1 p.2) (X k p.1 p.2) ∂(volume.prod (frameVolume e)) := by
  have i1 (j k : Fin 4) : Integrable (fun p : ℝ × Y =>
      symbolProduct s j k (X j p.1 p.2) (X k p.1 p.2)) (volume.prod (frameVolume e)) :=
    ((hX j).bilin (symbolProduct s j k) (hX k).1).integrable he
  have i2 (k : Fin 4) := (hX k).integrable_norm_sq he
  have h1 := integral_finsetSum Finset.univ fun k _ => i2 k
  have h2 (j : Fin 4) := integral_finsetSum Finset.univ fun k _ => i1 j k
  have h3 := integral_finsetSum Finset.univ fun j _ =>
    integrable_finsetSum Finset.univ fun k _ => i1 j k
  have h4 := integral_add (integrable_finsetSum Finset.univ fun k _ => i2 k)
    (integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => i1 j k)
  rw [h1, h3] at h4
  simp only [h2, ← pathMean_sq] at h4
  rw [pathMean_sq, ← h4]
  exact integral_congr_ae (ae_of_all _ fun p => norm_sum_pathSymbol_sq s fun k => X k p.1 p.2)

/-- **The derivatives of a test field in terms of the symbol**, up to terms of lower order. -/
theorem exists_abs_pathMean_symbol_sub_le [T2Space Y] : ∃ C, 0 ≤ C ∧
    ∀ (V : ℝ → Y → SpinorPair) (s : ℝ), IsTestField Set.univ V → s = 1 ∨ s = -1 →
      |pathMean e (fun t y => ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k))) ^ 2 -
        ∑ k, pathMean e (fun t y => pathDeriv e V t y (unit k)) ^ 2| ≤
          C * (pathMean e V * ∑ k, pathMean e (fun t y => pathDeriv e V t y (unit k))) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_skew_le he SpinorPair
  refine ⟨16 * (C * 2), by positivity, fun V s hV hs => ?_⟩
  have h2 (j k : Fin 4) := (h1 _ 2 V j k (symbolProduct_swap hs j k) (by norm_num)
    (abs_symbolProduct_le hs j k) hV).trans
      (mul_le_mul_of_nonneg_left (hV.integral_norm_mul_sum_le he) (by positivity))
  rw [pathMean_sum_pathSymbol_sq he (fun k => hV.pathDeriv he (unit k)) s,
    add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h2 j k)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

end SeibergWitten.VortexSurface
