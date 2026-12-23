/-
The linearised Seiberg-Witten equations control slow fields along planes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFast
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowRegion

/-!
# Derivatives along planes

The slow value of the linearised Seiberg-Witten equations on a slow variation contains only
derivatives along the planes, and it is a Dirac operator for them. If the commutators of the
derivatives along the planes are small, then it controls these derivatives in mean square.

## Main definition

* `SeibergWitten.VortexSurface.IsNearlyIntegrable`: planes that are integrable where a weight is
  zero.

## Main result

* `SeibergWitten.VortexSurface.IsNearlyIntegrable.exists_pathMean_planeDeriv_le`: the estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-! ### Algebra -/

/-- The projection `betaPart` does not increase the norm. -/
theorem norm_betaPart_le {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (q : ℍ[ℝ]) :
    ‖betaPart a b q‖ ≤ ‖q‖ := by
  rw [betaPart, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := norm_add_le q (imQ a * q * imQ b)
  rw [norm_mul, norm_mul, norm_imQ ha, norm_imQ hb, one_mul, mul_one] at h
  linarith

/-- The projection `betaPart` is symmetric. -/
theorem inner_betaPart (a b : Fin 3 → ℝ) (p q : ℍ[ℝ]) :
    ⟪betaPart a b p, q⟫ = ⟪p, betaPart a b q⟫ := by
  simp [betaPart, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The slow part of a value is not larger than the value. -/
theorem norm_slowValue_le {v m n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1)
    (V : SpinorPair) : ‖slowValue v m n V‖ ≤ ‖V‖ := by
  have h := norm_slowHalf_le hv.le hm.le hn.le (-1) V
  rwa [slowHalf, if_neg (by norm_num)] at h

/-- The slow value of the symbol on a slow variation. -/
theorem slowValue_pathSymbol {v m n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1)
    (hn : n ⬝ᵥ n = 1) (h : ℍ[ℝ]) (V : SpinorPair) :
    slowValue v m n (pathSymbol 1 h (slowPart v m n V)) =
      pathSymbol 1 (betaPart v m h) (slowPart v m n V) := by
  obtain ⟨a, b⟩ := V
  have h1 (c : ℍ[ℝ]) : c.im + ((1 : ℝ) * c.re : ℝ) = c ∧ ((1 : ℝ) * c.re : ℝ) - c.im = star c := by
    constructor <;> ext <;> simp
  have hv' (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul]
  have hm' (x : ℍ[ℝ]) : imQ m * (imQ m * x) = -x := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hm, neg_one_mul]
  have hv2 : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hv
  have hn2 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  have hs (c : Fin 3 → ℝ) : star (imQ c) = -imQ c := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change betaPart v v ((h.im + ((1 : ℝ) * h.re : ℝ)) * alphaPart m v a) =
      ((betaPart v m h).im + ((1 : ℝ) * (betaPart v m h).re : ℝ)) * alphaPart m v a
    rw [(h1 _).1, (h1 _).1]
    simp only [alphaPart, betaPart, mul_sub, add_mul, sub_mul, smul_sub, smul_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc, hm', hv2, mul_neg, mul_one]
    module
  · change betaPart m n ((((1 : ℝ) * h.re : ℝ) - h.im) * alphaPart v n b) =
      (((1 : ℝ) * (betaPart v m h).re : ℝ) - (betaPart v m h).im) * alphaPart v n b
    rw [(h1 _).2, (h1 _).2]
    simp only [alphaPart, betaPart, mul_sub, add_mul, sub_mul, smul_sub, smul_add, mul_smul_comm,
      smul_mul_assoc, mul_assoc, hv', hn2, mul_neg, mul_one, neg_mul, star_add, star_mul,
      Quaternion.star_smul, hs]
    module

/-- A pair is nearly slow if the products with the units nearly agree. -/
theorem norm_sub_slowPart {v m n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (V : SpinorPair) :
    ‖V - slowPart v m n V‖ = 1 / 2 * ‖defectMap (sides 1 m v n) V‖ := by
  have h (a : Fin 3 → ℝ) {b : Fin 3 → ℝ} (hb : b ⬝ᵥ b = 1) (q : ℍ[ℝ]) :
      ‖q - alphaPart a b q‖ = 1 / 2 * ‖imQ a * q - q * imQ b‖ := by
    have h1 : q - alphaPart a b q = (1 / 2 : ℝ) • ((imQ a * q - q * imQ b) * imQ b) := by
      rw [alphaPart, sub_mul, mul_assoc q, imQ_mul_self_of_dotProduct_self hb]
      simp only [mul_neg, mul_one]
      module
    rw [h1, norm_smul, norm_mul, norm_imQ hb, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, sides_one, mul_add,
    ← mul_pow, ← mul_pow]
  exact congrArg₂ (· ^ 2 + · ^ 2) (h m hv V.fst) (h v hn V.snd)

/-- The slow value of the symbol on variations that are nearly slow. -/
theorem norm_sum_pathSymbol_betaPart_le {v m n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1)
    (hn : n ⬝ᵥ n = 1) {D : Fin 4 → SpinorPair} (Z : SpinorPair) {c : ℝ}
    (hD : ∀ k, ‖D k - slowPart v m n (D k)‖ ≤ c) :
    ‖∑ k, pathSymbol 1 (betaPart v m (unit k)) (D k)‖ ≤
      ‖slowValue v m n (∑ k, pathSymbol 1 (unit k) (D k) + Z)‖ + (8 * c + ‖Z‖) := by
  obtain ⟨P, hP⟩ : ∃ P : SpinorPair →ₗ[ℝ] SpinorPair, ∀ V, P V = slowValue v m n V :=
    ⟨(isLinearMap_slowValue (v := v) (m := m) (n := n)).mk', fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → SpinorPair, R = fun k =>
    pathSymbol 1 (betaPart v m (unit k)) (D k - slowPart v m n (D k)) -
      P (pathSymbol 1 (unit k) (D k - slowPart v m n (D k))) := ⟨_, rfl⟩
  have h1 (k : Fin 4) : pathSymbol 1 (betaPart v m (unit k)) (D k) =
      P (pathSymbol 1 (unit k) (D k)) + R k := by
    have h2 := slowValue_pathSymbol hv hm hn (unit k) (D k)
    rw [hR]
    simp only [← symbolBilin_apply, map_sub] at h2 ⊢
    rw [hP (symbolBilin 1 (unit k) (slowPart v m n (D k))), h2]
    abel
  have h2 (k : Fin 4) : ‖R k‖ ≤ 2 * c := by
    have h3 := norm_slowValue_le hv hm hn (pathSymbol 1 (unit k) (D k - slowPart v m n (D k)))
    have h4 := mul_le_mul_of_nonneg_right (norm_betaPart_le hv hm (unit k))
      (norm_nonneg (D k - slowPart v m n (D k)))
    rw [norm_pathSymbol (Or.inl rfl), norm_unit, one_mul] at h3
    rw [norm_unit, one_mul] at h4
    rw [hR]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pathSymbol (Or.inl rfl), hP]
    linarith [hD k]
  have h3 := norm_slowValue_le hv hm hn Z
  have h4 : ∑ k, pathSymbol 1 (betaPart v m (unit k)) (D k) =
      slowValue v m n (∑ k, pathSymbol 1 (unit k) (D k) + Z) + (∑ k, R k - slowValue v m n Z) := by
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, ← hP, ← hP, map_add, map_sum]
    abel
  have h5 : ‖∑ k, R k‖ ≤ 8 * c := (norm_sum_le_of_le _ fun k _ => h2 k).trans_eq (by simp; ring)
  rw [h4]
  linarith [norm_add_le (slowValue v m n (∑ k, pathSymbol 1 (unit k) (D k) + Z))
    (∑ k, R k - slowValue v m n Z), norm_sub_le (∑ k, R k) (slowValue v m n Z)]

/-- A quadratic inequality. -/
theorem le_mul_of_sq_le {x T α β : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : x ^ 2 ≤ α * T ^ 2 + β * (T * x)) : x ≤ (1 + α + β) * T := by
  by_contra h1
  rw [not_le] at h1
  have h2 : 0 < x := (by positivity : 0 ≤ (1 + α + β) * T).trans_lt h1
  have h3 : T ≤ x := by nlinarith [mul_nonneg hα hT, mul_nonneg hβ hT]
  have h4 := mul_lt_mul_of_pos_right h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hα hT), mul_nonneg hT hx]

section Manifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Test fields vanish outside their domain. -/
theorem IsTestField.apply_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set (ℝ × Y)} {f : ℝ → Y → W} (hf : IsTestField Ω f) {t : ℝ} {y : Y} (h : (t, y) ∉ Ω) :
    f t y = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) fun h5 => h (hf.2.2 h5)

/-- The symbol on the derivatives along the planes. -/
theorem sum_pathSymbol_planeDeriv (v m : ℝ → Y → Fin 3 → ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ)
    (y : Y) : ∑ k, pathSymbol 1 (unit k) (planeDeriv e v m V k t y) =
      ∑ k, pathSymbol 1 (betaPart (v t y) (m t y) (unit k)) (pathDeriv e V t y (unit k)) := by
  have h1 (k : Fin 4) : pathSymbol 1 (unit k) (planeDeriv e v m V k t y) =
      ∑ l, ⟪betaPart (v t y) (m t y) (unit l), unit k⟫ •
        pathSymbol 1 (unit k) (pathDeriv e V t y (unit l)) := by
    rw [planeDeriv, pathDeriv_eq_sum, ← symbolBilin_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_betaPart, symbolBilin_apply]
  have h2 (l : Fin 4) : pathSymbol 1 (betaPart (v t y) (m t y) (unit l))
      (pathDeriv e V t y (unit l)) = ∑ k, ⟪betaPart (v t y) (m t y) (unit l), unit k⟫ •
        pathSymbol 1 (unit k) (pathDeriv e V t y (unit l)) := by
    conv_lhs => rw [← sum_inner_smul_unit (betaPart (v t y) (m t y) (unit l)), ← symbolBilin_apply]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, symbolBilin_apply]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm]

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- Integrals of derivatives along bounded fields of vectors. -/
theorem exists_abs_integral_pathDeriv_field_le [T2Space Y] : ∃ C, 0 ≤ C ∧ ∀ (K : ℝ)
    (Ω : Set (ℝ × Y)) (b : ℝ → Y → ℍ[ℝ]) (f : ℝ → Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => b p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ‖b t y‖ ≤ K ∧ ∀ k, ‖pathDeriv e b t y (unit k)‖ ≤ K) →
      IsTestField Ω f → |∫ p : ℝ × Y, pathDeriv e f p.1 p.2 (b p.1 p.2)
        ∂(volume.prod (frameVolume e))| ≤
          C * K * ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_pathDeriv_le he
  refine ⟨4 * (C + 1), by positivity, fun K Ω b f hb hΩ hf => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → ℝ → Y → ℝ, g = fun l t y => f t y * innerSL ℝ (unit l) (b t y) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℝ → Y → ℝ, d = fun l t y =>
    f t y * innerSL ℝ (unit l) (pathDeriv e b t y (unit l)) := ⟨_, rfl⟩
  have hc {c : ℝ → Y → ℍ[ℝ]}
      (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => c p.1 p.2))
      (hcK : ∀ t y, (t, y) ∈ Ω → ‖c t y‖ ≤ K) (l : Fin 4) :
      IsTestField Set.univ (fun t y => f t y * innerSL ℝ (unit l) (c t y)) ∧
        ∀ t y, |f t y * innerSL ℝ (unit l) (c t y)| ≤ K * |f t y| := by
    have h2 := hf.bilin (.mul ℝ ℝ) (g := fun t y => innerSL ℝ (unit l) (c t y))
      (IsSmoothFunctionFamily.clm_comp (u := c) hc _)
    refine ⟨⟨h2.1, h2.2.1, Set.subset_univ _⟩, fun t y => ?_⟩
    rw [abs_mul, mul_comm]
    by_cases h : (t, y) ∈ Ω
    · have h4 := abs_real_inner_le_norm (unit l) (c t y)
      rw [norm_unit, one_mul] at h4
      exact mul_le_mul_of_nonneg_right (h4.trans (hcK t y h)) (abs_nonneg _)
    · rw [hf.apply_eq_zero h, abs_zero, mul_zero, mul_zero]
  have hg' (l : Fin 4) : IsTestField Set.univ (g l) ∧ ∀ t y, |g l t y| ≤ K * |f t y| := by
    rw [hg]
    exact hc hb (fun t y h => (hΩ t y h).1) l
  have hd' (l : Fin 4) : IsTestField Set.univ (d l) ∧ ∀ t y, |d l t y| ≤ K * |f t y| := by
    rw [hd]
    exact hc (contMDiff_pathDeriv he hb (unit l)) (fun t y h => (hΩ t y h).2 l) l
  have h2 (t : ℝ) (y : Y) : pathDeriv e f t y (b t y) =
      ∑ l, (pathDeriv e (g l) t y (unit l) - d l t y) := by
    rw [pathDeriv_eq_sum, hg, hd]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 := pathDeriv_bilin (e := e) (t := t) (y := y) (.mul ℝ ℝ)
      (g := fun t y => innerSL ℝ (unit l) (b t y)) (hf.1.mdifferentiableAt (by simp))
      (ContMDiff.mdifferentiableAt (IsSmoothFunctionFamily.clm_comp (u := b) hb _) (by simp))
      (unit l)
    have h4 := pathDeriv_comp (e := e) (t := t) (y := y) (g := innerSL ℝ (unit l))
      (hb.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) (unit l)
    rw [ContinuousLinearMap.fderiv] at h4
    rw [h4] at h3
    simp only [ContinuousLinearMap.mul_apply'] at h3
    rw [h3, innerSL_apply_apply, smul_eq_mul]
    ring
  have i1 := (hf.integrable he).abs
  have i2 (l : Fin 4) := ((hg' l).1.pathDeriv he (unit l)).integrable he
  have i3 (l : Fin 4) := (hd' l).1.integrable he
  have h3 (l : Fin 4) := (integral_mono ((hg' l).1.integrable he).abs (i1.const_mul K)
    fun p => (hg' l).2 p.1 p.2).trans_eq (integral_const_mul _ _)
  have h4 (l : Fin 4) := (abs_integral_le_integral_abs.trans (integral_mono (i3 l).abs
    (i1.const_mul K) fun p => (hd' l).2 p.1 p.2)).trans_eq (integral_const_mul _ _)
  have h5 (l : Fin 4) := (abs_sub _ _).trans (add_le_add ((h1 (g l) l (hg' l).1).trans
    (mul_le_mul_of_nonneg_left (h3 l) hC)) (h4 l))
  simp only [h2]
  rw [integral_finsetSum _ fun l _ => (i2 l).sub' (i3 l)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ =>
    (congrArg abs (integral_sub (i2 l) (i3 l))).trans_le (h5 l)).trans (le_of_eq ?_))
  simp
  ring

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] he in
/-- The projection of a vector to the planes. -/
theorem contMDiff_betaPart {v m : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (q : ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => betaPart (v p.1 p.2) (m p.1 p.2) q) ∧ ∀ (t : ℝ) (y : Y) (h : ℍ[ℝ]),
        v t y ⬝ᵥ v t y = 1 → m t y ⬝ᵥ m t y = 1 →
        ‖pathDeriv e (fun t y => betaPart (v t y) (m t y) q) t y h‖ ≤
          (‖pathDeriv e v t y h‖ + ‖pathDeriv e m t y h‖) * ‖q‖ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ],
      ∀ a b, B a b = (1 / 2 : ℝ) • (imQ a * q * imQ b) :=
    ⟨((1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip q).comp imQCLM) imQCLM, fun _ _ => rfl⟩
  have h1 : (fun t y => betaPart (v t y) (m t y) q) =
      fun t y => (1 / 2 : ℝ) • q + B (v t y) (m t y) := by
    funext t y
    rw [betaPart, hB, smul_add]
  have h2 := isSmoothFunctionFamily_bilin B hv hm
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × Y => betaPart (v p.1 p.2) (m p.1 p.2) q) := by
    refine (contMDiff_const.add h2).congr fun p => congrFun₂ h1 p.1 p.2
  refine ⟨h3, fun t y h hv1 hm1 => ?_⟩
  have h4 (a : Fin 3 → ℝ) : ‖imQ a‖ ≤ 2 * ‖a‖ := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm a k
  have h5 : pathDeriv e (fun _ _ => (1 / 2 : ℝ) • q) t y h = 0 := by
    simp [pathDeriv, frameDeriv_fun_const]
  rw [h1, pathDeriv_add (f := fun _ _ => (1 / 2 : ℝ) • q) (g := fun t y => B (v t y) (m t y))
    (contMDiff_const.mdifferentiableAt (n := ∞) (by simp))
    (ContMDiff.mdifferentiableAt h2 (by simp)), h5, zero_add,
    pathDeriv_bilin B (hv.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp)), hB, hB]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hv1, norm_imQ hm1,
    Real.norm_of_nonneg (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right (h4 (pathDeriv e v t y h)) (norm_nonneg q),
    mul_le_mul_of_nonneg_right (h4 (pathDeriv e m t y h)) (norm_nonneg q)]

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Derivatives of smooth functions along planes are smooth. -/
theorem contMDiff_planeDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v m : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → W}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) (k : Fin 4) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => planeDeriv e v m f k p.1 p.2 := by
  refine ContMDiff.congr (f := fun p : ℝ × Y => ∑ l, innerSL ℝ (unit l)
    (betaPart (v p.1 p.2) (m p.1 p.2) (unit k)) • pathDeriv e f p.1 p.2 (unit l)) ?_ fun p => ?_
  · exact contMDiff_finsetSum fun l _ => ContMDiff.smul (IsSmoothFunctionFamily.clm_comp
      (u := fun t y => betaPart (v t y) (m t y) (unit k)) (contMDiff_betaPart (e := e) hv hm _).1 _)
        (contMDiff_pathDeriv he hf _)
  · rw [planeDeriv, pathDeriv_eq_sum]
    rfl

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Derivatives of test fields along planes are test fields. -/
theorem IsTestField.planeDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v m : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → W} {Ω : Set (ℝ × Y)} (hf : IsTestField Ω f)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (k : Fin 4) : IsTestField Ω (planeDeriv e v m f k) := by
  have h1 : tsupport (fun p : ℝ × Y => VortexSurface.planeDeriv e v m f k p.1 p.2) ⊆
      tsupport fun p : ℝ × Y => f p.1 p.2 := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport _)
    by_contra h2
    refine hp ((congrFun (pathDeriv_congr (g := fun _ _ => 0)
      (notMem_tsupport_iff_eventuallyEq.1 h2)) _).trans ?_)
    simp [VortexSurface.pathDeriv, frameDeriv_fun_const]
  exact ⟨contMDiff_planeDeriv he hv hm hf.1 k, hf.2.1.mono' ((subset_tsupport _).trans h1),
    h1.trans hf.2.2⟩

end Manifold

section Planes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Where the weight `w` is zero, the commutators of the derivatives along the planes are such
derivatives. -/
def IsNearlyIntegrable (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ)
    (Ω : Set (ℝ × Y)) (K : ℝ) (w : ℝ → Y → ℝ) : Prop :=
  ∀ f : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
    ∀ t y, (t, y) ∈ Ω → ∀ j k, |planeDeriv e v m (planeDeriv e v m f k) j t y -
      planeDeriv e v m (planeDeriv e v m f j) k t y| ≤
        K * ∑ l, (|planeDeriv e v m f l t y| + |w t y * pathDeriv e f t y (unit l)|)

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- The commutators of the derivatives of variations. -/
theorem IsNearlyIntegrable.norm_sub_le {v m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {K : ℝ}
    {w : ℝ → Y → ℝ} (h : IsNearlyIntegrable e v m Ω K w) (hK : 0 ≤ K)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {V : ℝ → Y → W}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => V p.1 p.2) {t : ℝ} {y : Y}
    (hp : (t, y) ∈ Ω) (j k : Fin 4) : ‖planeDeriv e v m (planeDeriv e v m V k) j t y -
      planeDeriv e v m (planeDeriv e v m V j) k t y‖ ≤
        K * ∑ l, (‖planeDeriv e v m V l t y‖ + ‖w t y • pathDeriv e V t y (unit l)‖) := by
  set Z := planeDeriv e v m (planeDeriv e v m V k) j t y -
    planeDeriv e v m (planeDeriv e v m V j) k t y with hZ
  rcases eq_or_ne Z 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  obtain ⟨x, hx, hxZ⟩ : ∃ x : W, ‖x‖ = 1 ∧ ⟪x, Z⟫ = ‖Z‖ := by
    have h1 : ‖Z‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨‖Z‖⁻¹ • Z, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ h1]
  have h1 {F : ℝ → Y → W} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      fun p : ℝ × Y => F p.1 p.2) (t : ℝ) (y : Y) (a : ℍ[ℝ]) :
      pathDeriv e (fun t y => innerSL ℝ x (F t y)) t y a = innerSL ℝ x (pathDeriv e F t y a) := by
    have h2 := pathDeriv_comp (e := e) (t := t) (y := y) (g := innerSL ℝ x)
      (hF.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) a
    rwa [ContinuousLinearMap.fderiv] at h2
  have h2 {F : ℝ → Y → W} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      fun p : ℝ × Y => F p.1 p.2) (k : Fin 4) :
      planeDeriv e v m (fun t y => innerSL ℝ x (F t y)) k =
        fun t y => innerSL ℝ x (planeDeriv e v m F k t y) := funext₂ fun t y => h1 hF t y _
  have h3 := h (fun t y => innerSL ℝ x (V t y)) (IsSmoothFunctionFamily.clm_comp (u := V) hV _)
    t y hp j k
  rw [h2 hV, h2 hV, h2 (contMDiff_planeDeriv he hv hm hV k),
    h2 (contMDiff_planeDeriv he hv hm hV j)] at h3
  simp only [← map_sub, ← hZ] at h3
  rw [innerSL_apply_apply, hxZ, abs_norm] at h3
  have h4 (z : W) : |innerSL ℝ x z| ≤ ‖z‖ := by
    have h5 := abs_real_inner_le_norm x z
    rwa [hx, one_mul] at h5
  refine h3.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hK)
  rw [h2 hV, h1 hV, ← smul_eq_mul, ← map_smul]
  exact add_le_add (h4 _) (h4 _)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)

include hv

/-- The commutators of the derivatives of test fields, in mean square. -/
theorem IsNearlyIntegrable.pathMean_sub_le {m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {K : ℝ}
    {w : ℝ → Y → ℝ} (h : IsNearlyIntegrable e v m Ω K w) (hK : 0 ≤ K)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {V : ℝ → Y → W}
    (hV : IsTestField Ω V) (j k : Fin 4) :
    pathMean e (fun t y => planeDeriv e v m (planeDeriv e v m V k) j t y -
      planeDeriv e v m (planeDeriv e v m V j) k t y) ≤
        K * ∑ l, (pathMean e (planeDeriv e v m V l) +
          pathMean e fun t y => w t y • pathDeriv e V t y (unit l)) := by
  have hX (l : Fin 4) := hV.planeDeriv he hv hm l
  have hG (l : Fin 4) : IsTestField Ω fun t y => w t y • pathDeriv e V t y (unit l) :=
    (hV.pathDeriv he (unit l)).bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  have i1 (l : Fin 4) : IsCompactPath fun t y => ‖planeDeriv e v m V l t y‖ +
      ‖w t y • pathDeriv e V t y (unit l)‖ :=
    ⟨(hX l).1.continuous.norm.add (hG l).1.continuous.norm, (hX l).2.1.norm.add (hG l).2.1.norm⟩
  refine (IsCompactPath.pathMean_le_mul he (IsCompactPath.sum Finset.univ fun l _ => i1 l)
    hK fun t y => ?_).trans (mul_le_mul_of_nonneg_left
      ((IsCompactPath.pathMean_sum_le he Finset.univ fun l _ => i1 l).trans
        (Finset.sum_le_sum fun l _ => ?_)) hK)
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases hp : (t, y) ∈ Ω
    · exact h.norm_sub_le he hK hv hm hV.1 hp j k
    · rw [((hX k).planeDeriv he hv hm j).apply_eq_zero hp,
        ((hX j).planeDeriv he hv hm k).apply_eq_zero hp, sub_zero, norm_zero]
      positivity
  · have h2 := IsCompactPath.pathMean_add_le he (f := fun t y => ‖planeDeriv e v m V l t y‖)
      (g := fun t y => ‖w t y • pathDeriv e V t y (unit l)‖)
      ⟨(hX l).1.continuous.norm, (hX l).2.1.norm⟩ ⟨(hG l).1.continuous.norm, (hG l).2.1.norm⟩
    simpa only [pathMean, norm_norm] using h2

variable [T2Space Y] (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hvl hv1

/-- Integrals of derivatives along planes. -/
theorem exists_abs_integral_planeDeriv_le : ∃ C, 0 ≤ C ∧ ∀ (K : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℝ) (k : Fin 4), 1 ≤ K →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → m t y ⬝ᵥ m t y = 1 ∧ ∀ i, ‖pathDeriv e m t y (unit i)‖ ≤ K) →
      IsTestField Ω f → |∫ p : ℝ × Y, planeDeriv e v m f k p.1 p.2
        ∂(volume.prod (frameVolume e))| ≤
          C * K * ∫ p : ℝ × Y, |f p.1 p.2| ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_integral_pathDeriv_field_le he
  choose B₁ h2 using hvl
  refine ⟨C₁ * (2 + ∑ k : Fin 4, |B₁ [k]|), by positivity, fun K Ω m f k hK hm hΩ hf => ?_⟩
  have h4 := contMDiff_betaPart (e := e) hv hm (unit k)
  rw [mul_assoc C₁]
  refine h1 _ Ω (fun t y => betaPart (v t y) (m t y) (unit k)) f h4.1 (fun t y hp => ⟨?_,
    fun l => ?_⟩) hf
  · refine ((norm_betaPart_le (hv1 t y) (hΩ t y hp).1 _).trans_eq (norm_unit k)).trans ?_
    nlinarith [show 0 ≤ ∑ k : Fin 4, |B₁ [k]| by positivity]
  · refine (h4.2 t y _ (hv1 t y) (hΩ t y hp).1).trans ?_
    rw [norm_unit, mul_one, add_mul, add_comm]
    refine add_le_add (((hΩ t y hp).2 l).trans (by linarith)) (((h2 [l] t y).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun l => |B₁ [l]|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)))).trans
          (le_mul_of_one_le_right (by positivity) hK))

/-- A skew form on two derivatives along planes has an integral of lower order. -/
theorem IsNearlyIntegrable.exists_abs_integral_le : ∃ C, 0 ≤ C ∧ ∀ (K : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (w : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair) (j k : Fin 4), 1 ≤ K →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → m t y ⬝ᵥ m t y = 1 ∧ ∀ i, ‖pathDeriv e m t y (unit i)‖ ≤ K) →
      IsNearlyIntegrable e v m Ω K w → IsTestField Ω V →
      |∫ p : ℝ × Y, symbolProduct 1 j k (planeDeriv e v m V j p.1 p.2)
          (planeDeriv e v m V k p.1 p.2) ∂(volume.prod (frameVolume e))| ≤
        C * K * (pathMean e V * ∑ l, (pathMean e (planeDeriv e v m V l) +
          pathMean e fun t y => w t y • pathDeriv e V t y (unit l))) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_integral_planeDeriv_le he hv hvl hv1
  refine ⟨2 * C₁ + 1, by positivity, fun K Ω m w V j k hK hm hw hΩ hi hV => ?_⟩
  have hB : ∀ x y, symbolProduct 1 j k x y = -symbolProduct 1 j k y x :=
    symbolProduct_swap (Or.inl rfl) j k
  have hBb : ∀ x y, |symbolProduct 1 j k x y| ≤ 2 * ‖x‖ * ‖y‖ :=
    abs_symbolProduct_le (Or.inl rfl) j k
  generalize symbolProduct 1 j k = B at hB hBb ⊢
  set P := ∑ l, (pathMean e (planeDeriv e v m V l) +
    pathMean e fun t y => w t y • pathDeriv e V t y (unit l)) with hP
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → ℝ → Y → SpinorPair, X = planeDeriv e v m V := ⟨_, rfl⟩
  have hXt (k : Fin 4) : IsTestField Ω (X k) := by
    rw [hX]
    exact hV.planeDeriv he hv hm k
  have hx (k : Fin 4) : pathMean e (X k) ≤ P := by
    rw [hX]
    refine (le_add_of_nonneg_right (pathMean_nonneg _)).trans (Finset.single_le_sum
      (f := fun l => pathMean e (planeDeriv e v m V l) +
        pathMean e fun t y => w t y • pathDeriv e V t y (unit l)) (fun l _ => ?_)
          (Finset.mem_univ k))
    exact add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → ℝ → Y → ℝ, F = fun k t y => B (V t y) (X k t y) := ⟨_, rfl⟩
  have hFt (k : Fin 4) : IsTestField Ω (F k) := by
    rw [hF]
    exact hV.bilin B (hXt k).1
  have hF1 (k : Fin 4) : ∫ p : ℝ × Y, |F k p.1 p.2| ∂(volume.prod (frameVolume e)) ≤
      2 * (pathMean e V * P) := by
    refine (integral_mono ((hFt k).integrable he).abs
      ((hV.integrable_norm_mul_norm he (hXt k).1.continuous).const_mul 2) fun p => ?_).trans ?_
    · rw [hF]
      exact (hBb _ _).trans_eq (mul_assoc _ _ _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hV.integral_norm_mul_norm_le he (hXt k)).trans
        (mul_le_mul_of_nonneg_left (hx k) (pathMean_nonneg _))) zero_le_two
  have h3 (j k : Fin 4) := (h1 K Ω m (F k) j hK hm hΩ (hFt k)).trans
    (mul_le_mul_of_nonneg_left (hF1 k) (by positivity))
  obtain ⟨D, hD⟩ : ∃ D : ℝ → Y → SpinorPair, D = fun t y =>
    planeDeriv e v m (X k) j t y - planeDeriv e v m (X j) k t y := ⟨_, rfl⟩
  have h4 : pathMean e D ≤ K * P := by
    rw [hD, hX]
    exact hi.pathMean_sub_le he hv (by positivity) hm hw hV j k
  have hDt : IsTestField Ω D := by
    have i1 := (hXt k).planeDeriv he hv hm j
    have i2 := (hXt j).planeDeriv he hv hm k
    rw [hD]
    exact ⟨i1.1.sub i2.1, i1.2.1.sub i2.2.1,
      (tsupport_sub _ _).trans (Set.union_subset i1.2.2 i2.2.2)⟩
  have hR := hV.bilin B hDt.1
  have h5 : |∫ p : ℝ × Y, B (V p.1 p.2) (D p.1 p.2) ∂(volume.prod (frameVolume e))| ≤
      2 * (pathMean e V * (K * P)) := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (hR.integrable he).abs
      ((hV.integrable_norm_mul_norm he hDt.1.continuous).const_mul 2) fun p =>
        (hBb _ _).trans_eq (mul_assoc _ _ _)).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hV.integral_norm_mul_norm_le he hDt).trans
        (mul_le_mul_of_nonneg_left h4 (pathMean_nonneg _))) zero_le_two
  have h6 (t : ℝ) (y : Y) : 2 * B (X j t y) (X k t y) = planeDeriv e v m (F k) j t y -
      planeDeriv e v m (F j) k t y - B (V t y) (D t y) := by
    have i1 (j k : Fin 4) : planeDeriv e v m (F k) j t y =
        B (X j t y) (X k t y) + B (V t y) (planeDeriv e v m (X k) j t y) := by
      rw [hF]
      refine (pathDeriv_bilin B (hV.1.mdifferentiableAt (by simp))
        ((hXt k).1.mdifferentiableAt (by simp)) _).trans ?_
      rw [hX]
      rfl
    rw [i1, i1, hB (X k t y), hD, map_sub]
    ring
  have i1 := ((hFt k).planeDeriv he hv hm j).integrable he
  have i2 := ((hFt j).planeDeriv he hv hm k).integrable he
  have h7 : 2 * ∫ p : ℝ × Y, B (X j p.1 p.2) (X k p.1 p.2) ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, planeDeriv e v m (F k) j p.1 p.2 ∂(volume.prod (frameVolume e))) -
        (∫ p : ℝ × Y, planeDeriv e v m (F j) k p.1 p.2 ∂(volume.prod (frameVolume e))) -
          ∫ p : ℝ × Y, B (V p.1 p.2) (D p.1 p.2) ∂(volume.prod (frameVolume e)) := by
    rw [← integral_sub i1 i2, ← integral_sub (i1.sub' i2) (hR.integrable he), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => h6 p.1 p.2)
  have h8 := h3 j k
  have h9 := h3 k j
  rw [← hX]
  rw [abs_le] at h5 h8 h9 ⊢
  constructor <;> linarith

variable {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- The slow value of the linearised equations on a slow variation is the symbol on the derivatives
along the planes, up to terms without derivatives. -/
theorem IsSlowAlong.exists_norm_sum_pathSymbol_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsTestField Ω V →
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) → ∀ t y,
      ‖∑ k, pathSymbol 1 (unit k) (planeDeriv e v m V k t y)‖ ≤
        ‖slowValue (v t y) (m t y) (direction he u y)
          (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)‖ + C * K * ‖V t y‖ := by
  obtain ⟨C, hC, h1⟩ := IsSlowAlong.exists_norm_defectMap_le (he := he) hu hu0 hv hvl hv1
  have hn := contMDiff_direction he u hu hu0
  have hZ : Continuous (sliceTerm u 0 he) := (contMDiff_sliceTerm_of_direction hn (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩).continuous
  obtain ⟨B, hB⟩ := (isCompact_range (hZ.norm (E := SpinorPair →L[ℝ] SpinorPair))).bddAbove
  refine ⟨4 * C + |B|, by positivity, fun K ρ Ω m A φ V hK hρ hm hsl hV hs t y => ?_⟩
  by_cases hp : (t, y) ∈ Ω
  swap
  · have h2 (k : Fin 4) : planeDeriv e v m V k t y = 0 :=
      (hV.planeDeriv he hv hm k).apply_eq_zero hp
    rw [Finset.sum_eq_zero fun k _ => by rw [h2, ← symbolBilin_apply, map_zero], norm_zero]
    positivity
  have hn1 := dotProduct_direction_self he u (hu0 y)
  have hm1 := hsl.dotProduct_plane t y hp
  have h2 (k : Fin 4) := (h1 K ρ 1 Ω m A φ V hK hρ (Or.inl rfl) hm hsl hV
    (fun t y => (if_pos zero_lt_one).trans (hs t y)) t y hp k).1
  rw [sum_pathSymbol_planeDeriv]
  generalize hZV : sliceTerm u 0 he y (V t y) = Z
  have hZ1 : ‖Z‖ ≤ |B| * ‖V t y‖ := by
    rw [← hZV]
    exact ((sliceTerm u 0 he y).le_opNorm (V t y)).trans
      (mul_le_mul_of_nonneg_right ((hB ⟨y, rfl⟩).trans (le_abs_self _)) (norm_nonneg _))
  have h3 : pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y =
      ∑ k, pathSymbol 1 (unit k) (pathDeriv e V t y (unit k)) + Z := by
    rw [pathHessian, hZV]
    simp [fieldTerm]
  rw [h3]
  refine (norm_sum_pathSymbol_betaPart_le (hv1 t y) hm1 hn1 Z (c := 1 / 2 * (C * K * ‖V t y‖))
    fun k => ?_).trans (add_le_add_right ?_ _)
  · rw [norm_sub_slowPart (hv1 t y) hn1]
    exact mul_le_mul_of_nonneg_left (h2 k) (by norm_num)
  · nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg (abs_nonneg B) (norm_nonneg (V t y)))]

/-- **The linearised equations control the derivatives of slow variations along planes.** -/
theorem IsNearlyIntegrable.exists_pathMean_planeDeriv_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ : ℝ)
    (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ)
    (V : ℝ → Y → SpinorPair), 1 ≤ K → 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → IsNearlyIntegrable e v m Ω K w → IsTestField Ω V →
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) → ∀ k,
      pathMean e (planeDeriv e v m V k) ≤
        C * K * (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
            (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
          (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) + pathMean e V) := by
  obtain ⟨C₁, hC₁, h1⟩ := IsSlowAlong.exists_norm_sum_pathSymbol_le he hv hvl hv1 hu hu0
  obtain ⟨C₂, hC₂, h2⟩ := IsNearlyIntegrable.exists_abs_integral_le he hv hvl hv1
  refine ⟨1 + 4 * (1 + C₁) ^ 2 + 64 * C₂ + 64 * C₂, by positivity,
    fun K ρ Ω m A φ w V hK hρ hm hw hsl hi hV hs k => ?_⟩
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hL := (IsTestField.pathHessian (he := he) (A := fun _ _ => 0) (φ := fun _ _ => 0) hu hu0
    contMDiff_const contMDiff_const hV 1).isCompactPath
  have hP : IsCompactPath fun t y => slowValue (v t y) (m t y) (direction he u y)
      (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y) :=
    hL.of_eq_zero (continuous_slowValue hv.continuous hm.continuous (hn.comp continuous_snd) hL.1)
      fun t y h => by rw [h]; exact (isLinearMap_slowValue ..).map_zero
  have h3 := (IsCompactPath.norm_le_add he hP hV.isCompactPath zero_le_one
    (by positivity : 0 ≤ C₁ * K) fun t y => (h1 K ρ Ω m A φ V hK hρ hm hsl hV hs t y).trans_eq
      (by rw [one_mul])).1
  have h4 := pathMean_sum_pathSymbol_sq he (fun k => hV.planeDeriv he hv hm k) 1
  have h5 (j k : Fin 4) := neg_le_of_abs_le (h2 K Ω m w V j k hK hm hw (fun t y hp =>
    ⟨hsl.dotProduct_plane t y hp, fun i => (hsl.norm_plane_le t y i i hp).1⟩) hi hV)
  have h6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h5 j k
  have h7 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k => pathMean e (planeDeriv e v m V k))
  have h8 := Finset.single_le_sum (f := fun k => pathMean e (planeDeriv e v m V k))
    (fun _ _ => pathMean_nonneg _) (Finset.mem_univ k)
  have hx0 : 0 ≤ ∑ k, pathMean e (planeDeriv e v m V k) :=
    Finset.sum_nonneg fun _ _ => pathMean_nonneg _
  have hw0 : 0 ≤ ∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i) :=
    Finset.sum_nonneg fun _ _ => pathMean_nonneg _
  have ha0 := pathMean_nonneg (e := e) V
  have hs0 := pathMean_nonneg (e := e) fun t y => slowValue (v t y) (m t y) (direction he u y)
    (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)
  have hS0 := pathMean_nonneg (e := e) fun t y =>
    ∑ k, pathSymbol 1 (unit k) (planeDeriv e v m V k t y)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6 h7
  rw [Finset.sum_add_distrib] at h6
  refine h8.trans ?_
  generalize pathMean e V = a at *
  generalize ∑ k, pathMean e (planeDeriv e v m V k) = x at *
  generalize (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) = W at *
  generalize (pathMean e fun t y => slowValue (v t y) (m t y) (direction he u y)
    (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) = s at *
  generalize (pathMean e fun t y =>
    ∑ k, pathSymbol 1 (unit k) (planeDeriv e v m V k t y)) = S at *
  have hT : s + W + a ≤ K * (s + W + a) := le_mul_of_one_le_left (by positivity) hK
  have hT0 : 0 ≤ K * (s + W + a) := by positivity
  have hKa : K * a ≤ K * (s + W + a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : S ≤ (1 + C₁) * (K * (s + W + a)) := by
    linarith [mul_le_mul_of_nonneg_left hKa hC₁]
  have h10 := pow_le_pow_left₀ hS0 h9 2
  have h11 : K * (a * (x + W)) ≤ K * (s + W + a) * x + (K * (s + W + a)) ^ 2 := by
    have h12 := mul_le_mul_of_nonneg_right hKa hx0
    have h13 := mul_le_mul hKa (show W ≤ K * (s + W + a) by linarith) hw0 hT0
    linarith
  have h12 := mul_le_mul_of_nonneg_left h11 hC₂
  push_cast at h6 h7
  refine (le_mul_of_sq_le hx0 hT0 (α := 4 * (1 + C₁) ^ 2 + 64 * C₂) (β := 64 * C₂) (by positivity)
    (by positivity) ?_).trans_eq (by ring)
  linarith

end Planes

end SeibergWitten.VortexSurface
