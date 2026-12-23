/-
Bounded solutions of scalar equations with mass on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BallMaximum
import Canon.Lemmas.SeibergWitten.VortexSurface.GrowingSolution

/-!
# Bounded solutions of scalar equations with mass

On the product of the line with a closed framed three-manifold let the spinor `φ` have mass, which
may change slowly. Then the equation `div (∇x + a) - |φ|² x = g` has approximate solutions `x` which
are bounded, together with `∇x + a`, if `a` and `g` are bounded and the self-dual part of the
derivative of `a` is.

## Main results

* `SeibergWitten.VortexSurface.exists_function_of_hasScaleMass`: the solution.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open InstantonFloer (cylinderFrame)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The self-dual part of the derivative of a gradient is of order one. -/
private theorem exists_norm_im_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ c, 0 ≤ c ∧ ∀ x : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) → ∀ t y,
        ‖(∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e x t y)) t y (unit k)).im‖ ≤
          c * ‖pathGradient e x t y‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_pathDerivs_sub_le he ℝ
  refine ⟨32 * C, by positivity, fun x hx t y => ?_⟩
  have h1 (k : Fin 4) := pathDeriv_sum_clm (e := e)
    (fun l => ContinuousLinearMap.toSpanSingleton ℝ (star (unit l)))
      (f := fun l t y => pathDeriv e x t y (unit l)) (fun l => contMDiff_pathDeriv he hx (unit l))
        t y (unit k)
  have h2 (t : ℝ) (y : Y) : star (pathGradient e x t y) =
      ∑ l, ContinuousLinearMap.toSpanSingleton ℝ (star (unit l)) (pathDeriv e x t y (unit l)) := by
    simp [pathGradient, star_sum]
  have h3 (l : Fin 4) : ‖pathDeriv e x t y (unit l)‖ ≤ ‖pathGradient e x t y‖ :=
    abs_pathDeriv_le_norm_pathGradient x t y l
  have h4 (j k : Fin 4) : |pathDerivs e x [j, k] t y - pathDerivs e x [k, j] t y| ≤
      C * (4 * ‖pathGradient e x t y‖) :=
    (h x j k hx t y).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ => h3 l).trans_eq
      (by simp)) hC)
  simp only [h2, h1]
  set D : Fin 4 → Fin 4 → ℝ := fun k l => pathDerivs e x [k, l] t y
  have h5 : (∑ k, unit k * ∑ l, ContinuousLinearMap.toSpanSingleton ℝ (star (unit l))
      (pathDeriv e (fun t y => pathDeriv e x t y (unit l)) t y (unit k))).im =
        (D 1 0 - D 0 1 - (D 2 3 - D 3 2)) • unit 1 + (D 2 0 - D 0 2 - (D 3 1 - D 1 3)) • unit 2 +
          (D 3 0 - D 0 3 - (D 1 2 - D 2 1)) • unit 3 := by
    change (∑ k, unit k * ∑ l, D k l • star (unit l)).im = _
    have h6 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
    simp only [Fin.sum_univ_four, h6]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  rw [h5]
  have h6 (a b : ℝ) (k : Fin 4) : ‖(a - b) • unit k‖ ≤ |a| + |b| := by
    rw [norm_smul, norm_unit, mul_one]
    exact abs_sub a b
  refine (norm_add₃_le).trans ((add_le_add (add_le_add (h6 _ _ _) (h6 _ _ _)) (h6 _ _ _)).trans ?_)
  have := mul_nonneg hC (norm_nonneg (pathGradient e x t y))
  linarith [h4 1 0, h4 2 3, h4 2 0, h4 3 1, h4 3 0, h4 1 2]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives along the frame of the cylinder. -/
private theorem pathDeriv_eq_cylinderFrame {f : ℝ → Y → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => f z.1 z.2)) (t : ℝ) (y : Y)
    (k : Fin 4) : pathDeriv e f t y (unit k) =
      frameDeriv (cylinderFrame e) k (fun z : ℝ × Y => f z.1 z.2) (t, y) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [pathDeriv_unit_zero, FurtherProofs.PropertyP.frameDeriv_cylinderFrame_zero
      (hf.mdifferentiableAt (by simp))]
  · rw [pathDeriv_unit_succ, FurtherProofs.PropertyP.frameDeriv_cylinderFrame_succ
      (hf.mdifferentiableAt (by simp))]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Bounded solutions of scalar equations with mass.** -/
theorem exists_function_of_hasScaleMass
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K : ℝ) :
    ∃ C Λ₀ : ℝ, 0 < C ∧ ∀ (B : ℝ) (φ a : ℝ → Y → ℍ[ℝ]) (Λ g : ℝ → Y → ℝ), IsSlowScale e K Λ₀ Λ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => φ z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => a z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => g z.1 z.2) →
      HasScaleMass K Λ φ e → (∀ t y, ‖φ t y‖ ≤ K * Λ t y ∧ ‖a t y‖ ≤ B * Λ t y ∧
        |g t y| ≤ B * Λ t y ^ 2 ∧
        ‖(∑ k, unit k * pathDeriv e (fun t y => star (a t y)) t y (unit k)).im‖ ≤
          B * Λ t y ^ 2) →
      ∃ x : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) ∧
        ∀ t y, |x t y| ≤ C * B ∧ ‖pathGradient e x t y + a t y‖ ≤ C * B * Λ t y ∧
          |(∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e x t y + a t y)) t y
            (unit k)).re - ‖φ t y‖ ^ 2 * x t y - g t y| ≤ C * B * Λ t y := by
  obtain ⟨c₁, h₁⟩ := exists_growingSolution he
  obtain ⟨c₂, hc₂, h₂⟩ := exists_norm_im_le he
  obtain ⟨C, Λ₀, hC, H⟩ := exists_norm_sq_le_of_hasScaleMass he K (4 * |c₁| + c₂)
  set M := 2 + 8 * |c₁| + c₂
  have hM : 2 ≤ M := by
    simp only [M]
    linarith [abs_nonneg c₁]
  refine ⟨(1 + 5 * |c₁|) * (C + 1) * M + 8 * |c₁|, max Λ₀ 1, by positivity,
    fun B φ a Λ g hΛ hφ ha hg hm h => ?_⟩
  have hΛ1 (t : ℝ) (y : Y) : 1 ≤ Λ t y := (le_max_right _ _).trans (hΛ.le t y)
  have hΛ0 (t : ℝ) (y : Y) : 0 < Λ t y := one_pos.trans_le (hΛ1 t y)
  have hB0 (t : ℝ) (y : Y) : 0 ≤ B :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h t y).2.1) (hΛ0 t y)
  obtain ⟨L, hL⟩ := hΛ.exists_le
  have := isFiniteMeasure_frameVolume he
  -- the growing solution
  let a' (i : Fin 4) (z : ℝ × Y) : ℝ := innerSL ℝ (unit i) (a z.1 z.2)
  have ha1 (t : ℝ) (y : Y) : ‖a t y‖ ≤ B * L ^ 2 := by
    refine (h t y).2.1.trans (mul_le_mul_of_nonneg_left ?_ (hB0 t y))
    nlinarith [hΛ1 t y, hL t y]
  have ha2 (i : Fin 4) (z : ℝ × Y) : |a' i z| ≤ ‖a z.1 z.2‖ :=
    (abs_real_inner_le_norm (unit i) (a z.1 z.2)).trans_eq (by rw [norm_unit, one_mul])
  obtain ⟨x', hx', hi, hx1⟩ := h₁ (max ((|K| * L) ^ 2) (B * L ^ 2)) (fun z => ‖φ z.1 z.2‖ ^ 2)
    (fun z => g z.1 z.2) a' ((contDiff_norm_sq ℝ).contMDiff.comp hφ) hg
      (fun i => (innerSL ℝ (unit i)).contMDiff.comp ha) fun z => ⟨sq_nonneg _,
        (pow_le_pow_left₀ (norm_nonneg _) ((h z.1 z.2).1.trans (mul_le_mul (le_abs_self K)
          (hL _ _) (hΛ0 _ _).le (abs_nonneg K))) 2).trans (le_max_left _ _),
        ((h z.1 z.2).2.2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hΛ0 _ _).le
          (hL _ _) 2) (hB0 z.1 z.2))).trans (le_max_right _ _),
        fun i => ((ha2 i z).trans (ha1 _ _)).trans (le_max_right _ _)⟩
  let x (t : ℝ) (y : Y) : ℝ := x' (t, y)
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) := hx'
  have hxd (k : Fin 4) (z : ℝ × Y) : frameDeriv (cylinderFrame e) k x' z =
      pathDeriv e x z.1 z.2 (unit k) := (pathDeriv_eq_cylinderFrame hx z.1 z.2 k).symm
  let b (t : ℝ) (y : Y) : ℍ[ℝ] := pathGradient e x t y + a t y
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => b z.1 z.2) :=
    (contMDiff_pathGradient he hx).add ha
  have hbk (k : Fin 4) (z : ℝ × Y) : innerSL ℝ (unit k) (b z.1 z.2) =
      frameDeriv (cylinderFrame e) k x' z + a' k z := by
    refine (map_add _ _ _).trans (congrArg (· + a' k z) ?_)
    rw [hxd, innerSL_apply_apply, pathGradient, inner_sum]
    simp only [real_inner_smul_right, inner_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hdiv (t : ℝ) (y : Y) :
      (∑ k, unit k * pathDeriv e (fun t y => star (b t y)) t y (unit k)).re =
        ∑ k, frameDeriv (cylinderFrame e) k
          (fun z => frameDeriv (cylinderFrame e) k x' z + a' k z) (t, y) := by
    have h3 (h : ℍ[ℝ]) :
        pathDeriv e (fun t y => star (b t y)) t y h = star (pathDeriv e b t y h) := by
      have h4 := pathDeriv_comp (e := e) (hb.mdifferentiableAt (x := (t, y)) (by simp))
        starQuaternionCLM.differentiableAt h
      rw [ContinuousLinearMap.fderiv] at h4
      exact h4
    have h5 (q : Fin 4 → ℍ[ℝ]) : (∑ k, unit k * star (q k)).re = ∑ k, innerSL ℝ (unit k) (q k) := by
      simp only [Fin.sum_univ_four, Quaternion.re_add, innerSL_apply_apply, Quaternion.inner_def]
    simp only [h3, h5]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 := pathDeriv_comp (e := e) (hb.mdifferentiableAt (x := (t, y)) (by simp))
      (innerSL ℝ (unit k)).differentiableAt (unit k)
    rw [ContinuousLinearMap.fderiv] at h4
    rw [← h4, pathDeriv_eq_cylinderFrame ((innerSL ℝ (unit k)).contMDiff.comp hb)]
    exact congrArg (fun f => frameDeriv (cylinderFrame e) k f (t, y)) (funext (hbk k))
  have hxn (k : Fin 4) (t : ℝ) (y : Y) :
      |frameDeriv (cylinderFrame e) k x' (t, y)| ≤ ‖pathGradient e x t y‖ := by
    rw [hxd]
    exact abs_pathDeriv_le_norm_pathGradient x t y k
  have hbn (t : ℝ) (y : Y) : ‖pathGradient e x t y‖ ≤ ‖b t y‖ + ‖a t y‖ := by
    have h3 := norm_sub_le (b t y) (a t y)
    simpa only [b, add_sub_cancel_right] using h3
  have herr (t : ℝ) (y : Y) :
      |(∑ k, unit k * pathDeriv e (fun t y => star (b t y)) t y (unit k)).re -
        ‖φ t y‖ ^ 2 * x t y - g t y| ≤ |c₁| * (|x t y| + 4 * ‖b t y‖ + 8 * ‖a t y‖) := by
    rw [hdiv]
    refine (hx1 (t, y)).trans ?_
    have h3 : |x' (t, y)| + ∑ i, (|frameDeriv (cylinderFrame e) i x' (t, y)| + |a' i (t, y)|) ≤
        |x t y| + 4 * ‖b t y‖ + 8 * ‖a t y‖ := by
      refine (add_le_add_right (Finset.sum_le_sum fun i _ => add_le_add
        ((hxn i t y).trans (hbn t y)) (ha2 i (t, y))) _).trans_eq ?_
      simp [x]
      ring
    calc _ ≤ |c₁| * (|x' (t, y)| + ∑ i, (|frameDeriv (cylinderFrame e) i x' (t, y)| +
          |a' i (t, y)|)) := mul_le_mul_of_nonneg_right (le_abs_self c₁) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have key := H (M * B) φ (fun t y => star (b t y)) Λ x (hΛ.mono (le_max_left _ _)) hφ
    (contMDiff_star_quaternion hb) hx hm (fun t y => ⟨(h t y).1, ?_, ?_⟩) ?_
  · refine ⟨x, hx, fun t y => ?_⟩
    have hB := hB0 t y
    have hΛ := hΛ0 t y
    have h3 := key t y
    rw [norm_star] at h3
    have h4 : C * (M * B * Λ t y) ^ 2 ≤ ((C + 1) * (M * B * Λ t y)) ^ 2 := by
      rw [mul_pow (C + 1)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    have h5 : ‖b t y‖ ≤ (C + 1) * (M * B * Λ t y) :=
      le_of_sq_le_sq (by linarith [sq_nonneg (Λ t y * x t y)]) (by positivity)
    have h6 : |Λ t y * x t y| ≤ (C + 1) * (M * B * Λ t y) :=
      abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖b t y‖]) (by positivity)
    rw [abs_mul, abs_of_pos hΛ] at h6
    have h7 : |x t y| ≤ (C + 1) * M * B := le_of_mul_le_mul_left (h6.trans_eq (by ring)) hΛ
    have h8 : 0 ≤ |c₁| * ((C + 1) * M * B) := by positivity
    have h9 : 0 ≤ |c₁| * B := by positivity
    have h10 : |x t y| ≤ (C + 1) * M * B * Λ t y :=
      h7.trans (le_mul_of_one_le_right (by positivity) (hΛ1 t y))
    refine ⟨by linarith, ?_, ?_⟩
    · linarith [mul_nonneg h8 hΛ.le, mul_nonneg h9 hΛ.le]
    refine (herr t y).trans ?_
    have h13 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h10
      (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 4)))
        (mul_le_mul_of_nonneg_left (h t y).2.1 (by norm_num : (0 : ℝ) ≤ 8))) (abs_nonneg c₁)
    have h14 : 0 ≤ (C + 1) * M * B * Λ t y := by positivity
    linarith
  · have hB := mul_nonneg (hB0 t y) (hΛ0 t y).le
    rw [← star_sub, norm_star]
    simp only [b, add_sub_cancel_left]
    have := (h t y).2.1
    nlinarith
  · have h3 (h : ℍ[ℝ]) : pathDeriv e (fun t y => star (b t y)) t y h =
        pathDeriv e (fun t y => star (pathGradient e x t y)) t y h +
          pathDeriv e (fun t y => star (a t y)) t y h := by
      simp only [b, star_add]
      exact pathDeriv_add ((contMDiff_star_quaternion
        (contMDiff_pathGradient he hx)).mdifferentiableAt (by simp))
          ((contMDiff_star_quaternion ha).mdifferentiableAt (by simp)) h
    have h4 : ‖(∑ k, unit k * pathDeriv e (fun t y => star (b t y)) t y (unit k)).im‖ ≤
        c₂ * ‖pathGradient e x t y‖ + B * Λ t y ^ 2 := by
      simp only [h3, mul_add, Finset.sum_add_distrib, Quaternion.im_add]
      exact (norm_add_le _ _).trans (add_le_add (h₂ x hx t y) (h t y).2.2.2)
    have h5 (q : ℍ[ℝ]) (r : ℝ) : ‖q - (r : ℍ[ℝ])‖ ≤ |q.re - r| + ‖q.im‖ := by
      have h6 : q - (r : ℍ[ℝ]) = ((q.re - r : ℝ) : ℍ[ℝ]) + q.im := by
        ext <;> simp
      rw [h6]
      exact (norm_add_le _ _).trans_eq (by rw [Quaternion.norm_coe, Real.norm_eq_abs])
    refine (h5 _ _).trans ?_
    have h6 := herr t y
    have h7 := abs_add_le ((∑ k, unit k * pathDeriv e (fun t y => star (b t y)) t y (unit k)).re -
      ‖φ t y‖ ^ 2 * x t y - g t y) (g t y)
    rw [sub_add_cancel] at h7
    have h8 := mul_le_mul_of_nonneg_left (hbn t y) hc₂
    have h9 : ‖a t y‖ ≤ B * Λ t y ^ 2 := (h t y).2.1.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (hΛ1 t y) two_ne_zero) (hB0 t y))
    rw [norm_star]
    have h10 := mul_le_mul_of_nonneg_left h9 hc₂
    have h11 := mul_le_mul_of_nonneg_left h9 (abs_nonneg c₁)
    have h12 : 0 ≤ |c₁| * |x t y| := by positivity
    have h13 : 0 ≤ c₂ * |x t y| := by positivity
    have h14 := (h t y).2.2.1
    simp only [M]
    linarith
  · have i1 : Integrable (fun z : ℝ × Y => (1 + z.1 ^ 2)⁻¹ * (1 : ℝ))
        (volume.prod (frameVolume e)) :=
      integrable_inv_one_add_sq.mul_prod (integrable_const 1)
    generalize B * L ^ 2 = D at ha1
    refine ((hi.const_mul 2).add (i1.const_mul (2 * D ^ 2))).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((contMDiff_star_quaternion hb).continuous.norm.pow 2).add (hx.continuous.pow 2)).div
        (by fun_prop) (fun z => by positivity) |>.aestronglyMeasurable
    · have h3 : ∑ i, frameDeriv (cylinderFrame e) i x' z ^ 2 = ‖pathGradient e x z.1 z.2‖ ^ 2 := by
        simp only [hxd, norm_pathGradient_sq]
      have h4 : ‖b z.1 z.2‖ ^ 2 ≤ 2 * ‖pathGradient e x z.1 z.2‖ ^ 2 + 2 * D ^ 2 := by
        have h5 : ‖b z.1 z.2‖ ≤ ‖pathGradient e x z.1 z.2‖ + D :=
          (norm_add_le _ _).trans (add_le_add_right (ha1 _ _) _)
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        linarith [sq_nonneg (‖pathGradient e x z.1 z.2‖ - D)]
      have h5 : 1 ≤ 1 + z.1 ^ 2 := by linarith [sq_nonneg z.1]
      have h6 : 2 * D ^ 2 / (1 + z.1 ^ 2) ^ 2 ≤ 2 * D ^ 2 * ((1 + z.1 ^ 2)⁻¹ * 1) := by
        rw [mul_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_self_pow₀ h5 two_ne_zero)
      rw [Real.norm_of_nonneg (by positivity), norm_star]
      change _ ≤ 2 * ((∑ i, frameDeriv (cylinderFrame e) i x' z ^ 2 + x z.1 z.2 ^ 2) /
        (1 + z.1 ^ 2) ^ 2) + 2 * D ^ 2 * ((1 + z.1 ^ 2)⁻¹ * 1)
      rw [h3]
      refine le_trans ?_ (add_le_add_right h6 _)
      rw [mul_div_assoc', ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [sq_nonneg (x z.1 z.2)]

end SeibergWitten.VortexSurface
