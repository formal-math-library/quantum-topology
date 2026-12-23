/-
Norms of test fields near the ray of vortices of a zero of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatParts
import Canon.Lemmas.SeibergWitten.ZeroLine.RayPairs

/-!
# Norms of test fields near the ray of vortices

On a piece near the ray of vortices the linearised Seiberg-Witten equations bound the square mean of
the fast part of a small variation, multiplied by the size of the fields, and that of the variation,
multiplied by the distance from the line of zeros as well. They bound the norms with exponent four,
too; for the slow part the bound grows with the size of the piece.

## Main result

* `SeibergWitten.ZeroLine.IsNearSlices.exists_norms_le_of_ray`: the estimates.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The product of a pair with the distance from the line of zeros, and its derivatives. -/
private theorem exists_distance_smul {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
    (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
    (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2) :
    ∃ T : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => T p.1 p.2) ∧ HasCompactSupport (fun p : ℂ × ℂ => T p.1 p.2) ∧
      ∀ b z, ‖T b z‖ ^ 2 = ‖z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ∧
        ‖fderiv ℝ (fun b => T b z) b‖ ^ 2 ≤ ‖z‖ ^ 2 *
          (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2) ∧
        ‖fderiv ℝ (T b) z‖ ^ 2 ≤ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
          2 * ‖z‖ ^ 2 * (‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
      S = fun b z => WithLp.toLp 2 (x b z, y b z) := ⟨_, rfl⟩
  have hSs : ContDiff ℝ ∞ fun p : ℂ × ℂ => S p.1 p.2 := by
    rw [hS]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.comp (hx.prodMk hy)
  have hn (b z : ℂ) : ‖S b z‖ ^ 2 = ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2 := by
    rw [hS]
    exact WithLp.prod_norm_sq_eq_of_L2 _
  -- derivatives of pairs
  have hd {F G : ℂ → EuclideanSpace ℂ (Fin 2)} {b : ℂ} (hF : DifferentiableAt ℝ F b)
      (hG : DifferentiableAt ℝ G b) :
      ‖fderiv ℝ (fun b => (WithLp.toLp 2 (F b, G b) :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))) b‖ ^ 2 ≤
          ‖fderiv ℝ F b‖ ^ 2 + ‖fderiv ℝ G b‖ ^ 2 := by
    have h1 : HasFDerivAt (fun b => (WithLp.toLp 2 (F b, G b) :
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))) _ b :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp b
        (hF.hasFDerivAt.prodMk hG.hasFDerivAt)
    rw [h1.fderiv, ← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _)]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), add_mul, ← mul_pow, ← mul_pow]
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans_le (add_le_add ?_ ?_)
    · exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ F b).le_opNorm v) 2
    · exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ G b).le_opNorm v) 2
  have hdb {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℂ → ℂ → V}
      (hF : ContDiff ℝ ∞ fun p : ℂ × ℂ => F p.1 p.2) (b z : ℂ) :
      DifferentiableAt ℝ (fun b => F b z) b ∧ DifferentiableAt ℝ (F b) z :=
    ⟨(hF.differentiable (by simp) (b, z)).comp b (f := fun b => (b, z))
      (differentiableAt_id.prodMk (differentiableAt_const z)),
      (hF.differentiable (by simp) (b, z)).comp z (f := fun z => (b, z))
        ((differentiableAt_const b).prodMk differentiableAt_id)⟩
  refine ⟨fun b z => z • S b z, contDiff_snd.smul hSs, ?_, fun b z => ⟨?_, ?_, ?_⟩⟩
  · have h1 := hxc.norm.add hyc.norm
    refine h1.mono fun p hp hp' => hp ?_
    have h2 : ‖x p.1 p.2‖ + ‖y p.1 p.2‖ = 0 := hp'
    have h3 := norm_nonneg (x p.1 p.2)
    have h4 := norm_nonneg (y p.1 p.2)
    have h5 := hn p.1 p.2
    rw [show ‖x p.1 p.2‖ = 0 by linarith, show ‖y p.1 p.2‖ = 0 by linarith] at h5
    have h6 : S p.1 p.2 = 0 := by simpa using h5
    change p.2 • S p.1 p.2 = 0
    rw [h6, smul_zero]
  · rw [norm_smul, mul_pow, hn]
  · have h1 : fderiv ℝ (fun b => z • S b z) b = z • fderiv ℝ (fun b => S b z) b :=
      fderiv_const_smul (hdb hSs b z).1 z
    rw [h1, norm_smul, mul_pow, hS]
    exact mul_le_mul_of_nonneg_left (hd (hdb hx b z).1 (hdb hy b z).1) (sq_nonneg _)
  · have h1 : HasFDerivAt (fun z => z • S b z) _ z :=
      (hasFDerivAt_id z).smul (hdb hSs b z).2.hasFDerivAt
    have h2 : ‖fderiv ℝ (fun z => z • S b z) z‖ ≤ ‖z‖ * ‖fderiv ℝ (S b) z‖ + ‖S b z‖ := by
      rw [h1.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖z • fderiv ℝ (S b) z v + v • S b z‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul, mul_assoc, mul_comm ‖v‖]
      exact add_le_add (mul_le_mul_of_nonneg_left ((fderiv ℝ (S b) z).le_opNorm v) (norm_nonneg _))
        le_rfl
    have h3 : ‖fderiv ℝ (S b) z‖ ^ 2 ≤ ‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2 := by
      rw [hS]
      exact hd (hdb hx b z).2 (hdb hy b z).2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖z‖)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [← hn]
    linarith [sq_nonneg (‖z‖ * ‖fderiv ℝ (S b) z‖ - ‖S b z‖)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The norm with exponent four of a field that is small near the line of zeros. -/
private theorem exists_pathFour_distance_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → ∀ {v m : Fin 3 → ℝ}
      {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}, IsFlatRegion e v m D f → InjOn f D →
      ∀ {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {E G : ℂ → ℂ → ℝ} {F : ℝ → Y → SpinorPair}
        {a k r : ℝ},
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) →
        Integrable (fun p : ℂ × ℂ => E p.1 p.2) → Integrable (fun p : ℂ × ℂ => G p.1 p.2) →
        (∀ b z, ‖fderiv ℝ (fun b => x b z) b‖ ^ 2 ≤ E b z ∧
          ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 ≤ E b z ∧ ‖z‖ ^ 2 * ‖fderiv ℝ (x b) z‖ ^ 2 ≤ G b z ∧
          ‖z‖ ^ 2 * ‖fderiv ℝ (y b) z‖ ^ 2 ≤ G b z) →
        (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 → ‖z‖ ≤ k) → 0 ≤ a → 0 ≤ k → 0 ≤ r →
        ∫ b, ∫ z, E b z ≤ r ^ 2 → ∫ b, ∫ z, G b z ≤ (k * r) ^ 2 →
        ∫ b, ∫ z, (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) ≤ (k * r) ^ 2 →
        Continuous (fun p : ℝ × Y => F p.1 p.2) → (∀ t y, y ∉ f '' D → F t y = 0) →
        (∀ b z : ℂ, (b.im, z) ∈ D →
          ‖F b.re (f (b.im, z))‖ ≤ a * ‖z‖ * (‖x b z‖ + ‖y b z‖)) →
        pathFour e F ≤ C * ((1 + k) * (a * k * r)) := by
  obtain ⟨C, h⟩ := IsFlatRegion.exists_pathFour_sq_le (Y := Y)
    (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
  refine ⟨4 * (|C| + 1), by positivity, fun {e} he {v m D f} hf hi {x y E G F a k r} hx hy hxc hyc
    hE hG hEG hxk ha hk hr iE iG ix hF hF0 hFx => ?_⟩
  obtain ⟨T, hT, hTc, hT1⟩ := exists_distance_smul hx hy hxc hyc
  have h1 := h he hf hi F (fun b z => (2 * a) • T b z) hF (hT.const_smul (2 * a))
    (hTc.comp_left (smul_zero (2 * a))) hF0 fun b z hb => ?_
  · have hxi : Integrable fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2 := integrable_norm_sq hx.continuous hxc
    have hyi : Integrable fun p : ℂ × ℂ => ‖y p.1 p.2‖ ^ 2 := integrable_norm_sq hy.continuous hyc
    have hxy := hxi.add hyi
    have hd {V : ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} (b : ℂ) :
        ‖fderiv ℝ (fun b => (2 * a) • V b) b‖ ^ 2 = 4 * a ^ 2 * ‖fderiv ℝ V b‖ ^ 2 := by
      have l1 : fderiv ℝ (fun b => (2 * a) • V b) b = (2 * a) • fderiv ℝ V b :=
        congrFun (fderiv_const_smul_field (2 * a)) b
      rw [l1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hk2 (b z : ℂ) (h : x b z ≠ 0 ∨ y b z ≠ 0) : ‖z‖ ^ 2 ≤ k ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hxk b z h) 2
    have i1 : √(∫ b, ∫ z, ‖fderiv ℝ (fun b => (2 * a) • T b z) b‖ ^ 2) ≤ 3 * (a * k * r) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_integral_mono
        (g := fun b z => 8 * (a * k) ^ 2 * E b z) (hE.const_mul _) (fun _ _ => sq_nonneg _)
        fun b z => ?_).trans ?_⟩
      · rw [hd (V := fun b => T b z)]
        have l1 := mul_le_mul_of_nonneg_left (hT1 b z).2.1 (by positivity : 0 ≤ 4 * a ^ 2)
        obtain ⟨l2, l3, -⟩ := hEG b z
        have l4 := (sq_nonneg _).trans l2
        refine l1.trans ?_
        by_cases l5 : ‖z‖ ≤ k
        · have l6 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) l5 2) (add_le_add l2 l3)
            (by positivity) (sq_nonneg k)
          have l7 := mul_le_mul_of_nonneg_left l6 (by positivity : 0 ≤ 4 * a ^ 2)
          linarith
        · have l6 (b : ℂ) : x b z = 0 ∧ y b z = 0 := by
            by_contra l7
            exact l5 (hxk b z (not_and_or.1 l7))
          simp only [l6, fderiv_fun_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero,
            mul_zero]
          positivity
      · simp only [integral_const_mul]
        have l1 := mul_le_mul_of_nonneg_left iE (by positivity : 0 ≤ 8 * (a * k) ^ 2)
        have l2 : 0 ≤ (a * k * r) ^ 2 := by positivity
        linarith
    have i2 : √(∫ b, ∫ z, ‖(2 * a) • T b z‖ ^ 2) ≤ 2 * k * (a * k * r) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_integral_mono
        (g := fun b z => 4 * (a * k) ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) (hxy.const_mul _)
        (fun _ _ => sq_nonneg _) fun b z => ?_).trans ?_⟩
      · rw [norm_smul, mul_pow, (hT1 b z).1, Real.norm_eq_abs, sq_abs]
        by_cases l5 : ‖z‖ ≤ k
        · have l6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) l5 2)
            (by positivity : 0 ≤ 4 * a ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2))
          linarith
        · have l6 : x b z = 0 ∧ y b z = 0 := by
            by_contra l7
            exact l5 (hxk b z (not_and_or.1 l7))
          simp [l6]
      · simp only [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left ix (by positivity)).trans_eq (by ring)
    have i3 : √(∫ b, ∫ z, ‖fderiv ℝ (fun z => (2 * a) • T b z) z‖ ^ 2) ≤ 5 * (a * k * r) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_integral_mono
        (g := fun b z => 8 * a ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) + 16 * a ^ 2 * G b z)
        ((hxy.const_mul _).add (hG.const_mul _)) (fun _ _ => sq_nonneg _) fun b z => ?_).trans ?_⟩
      · rw [hd]
        have l1 := mul_le_mul_of_nonneg_left (hT1 b z).2.2 (by positivity : 0 ≤ 4 * a ^ 2)
        have l2 := mul_le_mul_of_nonneg_left (add_le_add (hEG b z).2.2.1 (hEG b z).2.2.2)
          (by positivity : 0 ≤ 8 * a ^ 2)
        linarith
      · refine (integral_integral_add (hxy.const_mul (8 * a ^ 2))
          (hG.const_mul (16 * a ^ 2))).trans_le ?_
        simp only [integral_const_mul]
        have l1 := mul_le_mul_of_nonneg_left ix (by positivity : 0 ≤ 8 * a ^ 2)
        have l2 := mul_le_mul_of_nonneg_left iG (by positivity : 0 ≤ 16 * a ^ 2)
        have l3 : 0 ≤ (a * k * r) ^ 2 := by positivity
        refine (add_le_add l1 l2).trans ?_
        linarith
    refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
    obtain ⟨q, hq⟩ : ∃ q, q = a * k * r := ⟨_, rfl⟩
    have hq0 : 0 ≤ q := hq ▸ by positivity
    rw [← hq] at i1 i2 i3 ⊢
    have l1 := mul_le_mul (mul_le_mul (le_abs_self C) (add_le_add i1 i2) (by positivity)
      (abs_nonneg C)) i3 (Real.sqrt_nonneg _) (by positivity)
    have l2 : 5 * (3 + 2 * k) ≤ 16 * (1 + k) ^ 2 := by nlinarith
    have l3 : |C| ≤ (|C| + 1) ^ 2 := by nlinarith [abs_nonneg C]
    have l4 := mul_le_mul_of_nonneg_right (mul_le_mul l3 l2 (by positivity) (by positivity))
      (sq_nonneg q)
    linarith
  · have l1 : ‖z‖ * (‖x b z‖ + ‖y b z‖) ≤ 2 * ‖T b z‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have l2 := mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg (‖x b z‖ - ‖y b z‖))
      have l3 : 0 ≤ ‖z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) := by positivity
      rw [mul_pow 2, (hT1 b z).1]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (hFx b z hb).trans ?_
    linarith [mul_le_mul_of_nonneg_left l1 ha]

/-- **Norms of test fields near the ray of vortices.** -/
theorem IsNearSlices.exists_norms_le_of_ray {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ∀ {s l R : ℝ} {W Q : ℝ → Y → SpinorPair} {P : Fin 4 → ℝ → Y → SpinorPair},
      s = 1 ∨ s = -1 → 0 < l → l ≤ 1 → 1 ≤ ‖μ‖ * l ^ 3 → IsRayField v n D f μ c ε K s l W Q P →
      pathMean e W ≤ l * R → pathMean e (fun t y => pathHessian he u s A φ W t y + Q t y) ≤ R →
      (∀ i, pathMean e (P i) ≤ R) →
      (∀ {F : ℝ → Y → SpinorPair} {a : ℝ}, IsCompactPath F → 0 ≤ a →
        (∀ t, ∀ y ∉ f '' D, F t y = 0) →
        (∀ t, ∀ p ∈ D, ‖F t (f p)‖ ≤ a * √(fieldSize (c p.1) μ p.2) *
          ‖W t (f p) - slowHalf s v (-v) n (W t (f p))‖) → pathMean e F ≤ C * (a * R)) ∧
      (∀ {F : ℝ → Y → SpinorPair} {a : ℝ}, IsCompactPath F → 0 ≤ a →
        (∀ t, ∀ y ∉ f '' D, F t y = 0) →
        (∀ t, ∀ p ∈ D, ‖F t (f p)‖ ≤ a * (‖p.2‖ * √(fieldSize (c p.1) μ p.2)) * ‖W t (f p)‖) →
          pathMean e F ≤ C * (a * (l * R))) ∧
      (s = 1 → pathFour e W ≤ C * (‖μ‖ * l ^ 3) ^ (1 / 4 : ℝ) * R ∧
        pathFour e (fun t y => W t y - slowPart v (-v) n (W t y)) ≤ C * R ∧
        ∀ {F : ℝ → Y → SpinorPair} {a : ℝ}, IsCompactPath F → 0 ≤ a →
          (∀ t, ∀ y ∉ f '' D, F t y = 0) →
          (∀ t, ∀ p ∈ D, ‖F t (f p)‖ ≤ a * ‖p.2‖ * ‖W t (f p)‖) →
            pathFour e F ≤ C * (a * R)) := by
  obtain ⟨ε, hε, h1⟩ := IsNearSlices.exists_pair_le_of_ray (Y := Y) hκ
  obtain ⟨C₃, hC₃, h3⟩ := IsFlatRegion.exists_pathFour_parts_le (Y := Y)
  obtain ⟨C₄, hC₄, h4⟩ := exists_pathFour_distance_le (Y := Y)
  refine ⟨ε, hε, fun K => ?_⟩
  obtain ⟨C₁, hC₁, h2⟩ := h1 K
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * C₁ + 3 := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by linarith
  refine ⟨S + 2 * (C₃ + 1) * S + C₄ * ((1 + (|K| + 1)) * ((|K| + 1) * S)), by positivity,
    fun {e he u v m n w D f μ c g A φ} hN hn hA hφ s l R W Q P hs hl hl1 hμl hW hR1 hR2 hR3 => ?_⟩
  obtain ⟨x, y, E, G, hx, hy, hxc, hyc, h0, hD, hE, hG, hE1, hG1, iE, iG, iz⟩ :=
    h2 hN hn hA hφ hs hl hμl hW hR1 hR2 hR3
  have hf := hN.isFlatRegion
  have hR : 0 ≤ R := (pathMean_nonneg _).trans hR2
  have hW0 (t : ℝ) (y : Y) (hy : y ∉ f '' D) : W t y = 0 := hW.isTestField.apply_eq_zero hy
  obtain ⟨B, hB⟩ : ∃ B, B = S + 2 * (C₃ + 1) * S + C₄ * ((1 + (|K| + 1)) * ((|K| + 1) * S)) :=
    ⟨_, rfl⟩
  have hSB : S ≤ B := by
    rw [hB, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := by linarith
  have hSS : S ≤ S ^ 2 := le_self_pow₀ hS1 two_ne_zero
  rw [← hB]
  have key {F : ℝ → Y → SpinorPair} {H : ℂ → ℂ → ℝ} {r : ℝ} (hF : IsCompactPath F)
      (hF0 : ∀ t, ∀ y ∉ f '' D, F t y = 0) (hH : Integrable fun p : ℂ × ℂ => H p.1 p.2)
      (hH0 : ∀ b z, 0 ≤ H b z)
      (hFH : ∀ b z : ℂ, (b.im, z) ∈ D → ‖F (s * b.re) (f (b.im, z))‖ ^ 2 ≤ H b z) (hr : 0 ≤ r)
      (iH : ∫ b, ∫ z, H b z ≤ S * r ^ 2) : pathMean e F ≤ B * r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hf.pathMean_sq_eq he hN.injOn hF.1 hF.2 hF0 hs, mul_pow]
    refine (integral_integral_mono hH (fun b z => indicator_nonneg (fun _ _ => sq_nonneg _) _)
      fun b z => ?_).trans (iH.trans (mul_le_mul_of_nonneg_right (hSS.trans
        (pow_le_pow_left₀ (by linarith) hSB 2)) (sq_nonneg r)))
    by_cases hb : (b.im, z) ∈ D
    · rw [indicator_of_mem hb]
      exact hFH b z hb
    · rw [indicator_of_notMem hb]
      exact hH0 b z
  have hfs (b z : ℂ) : 0 ≤ fieldSize (c b.im) μ z := by
    unfold fieldSize
    positivity
  refine ⟨fun {F a} hF ha hF0 hFW => ?_, fun {F a} hF ha hF0 hFW => ?_, fun hs1 => ?_⟩
  · refine key (H := fun b z => a ^ 2 * E b z) hF hF0 (hE.const_mul _)
      (fun b z => mul_nonneg (sq_nonneg a) ((sq_nonneg _).trans (hE1 b z).1)) (fun b z hb => ?_)
      (by positivity) ?_
    · have k1 := pow_le_pow_left₀ (norm_nonneg _) (hFW (s * b.re) _ hb) 2
      rw [(hD b z hb).2, mul_pow, mul_pow, Real.sq_sqrt (hfs b z), mul_assoc] at k1
      exact k1.trans (mul_le_mul_of_nonneg_left (hE1 b z).2.2.2 (sq_nonneg a))
    · simp only [integral_const_mul]
      have k1 := mul_le_mul_of_nonneg_left iE (sq_nonneg a)
      have k2 : 0 ≤ (C₁ + 3) * (a * R) ^ 2 := by positivity
      rw [hS]
      linarith
  · refine key (H := fun b z => 2 * a ^ 2 * G b z) hF hF0 (hG.const_mul _)
      (fun b z => mul_nonneg (by positivity) ((by positivity : 0 ≤ ‖z‖ ^ 2 *
        ‖fderiv ℝ (x b) z‖ ^ 2).trans (hG1 b z).2.1)) (fun b z hb => ?_) (by positivity) ?_
    · have k1 := pow_le_pow_left₀ (norm_nonneg _) (hFW (s * b.re) _ hb) 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hfs b z)] at k1
      have k2 : ‖W (s * b.re) (f (b.im, z))‖ ^ 2 ≤ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) := by
        have l5 := norm_le_norm_add_norm_sub' (W (s * b.re) (f (b.im, z)))
          (slowHalf s v (-v) n (W (s * b.re) (f (b.im, z))))
        rw [(hD b z hb).1, (hD b z hb).2] at l5
        refine (pow_le_pow_left₀ (norm_nonneg _) l5 2).trans ?_
        linarith [sq_nonneg (‖x b z‖ - ‖y b z‖)]
      have k3 := mul_le_mul_of_nonneg_left k2
        (mul_nonneg (sq_nonneg a) (mul_nonneg (sq_nonneg ‖z‖) (hfs b z)))
      have k4 := mul_le_mul_of_nonneg_left (hG1 b z).1 (by positivity : 0 ≤ 2 * a ^ 2)
      linarith
    · simp only [integral_const_mul]
      have k1 := mul_le_mul_of_nonneg_left iG (by positivity : 0 ≤ 2 * a ^ 2)
      have k2 : 0 ≤ (a * (l * R)) ^ 2 := by positivity
      rw [hS]
      linarith
  · obtain rfl := hs1
    simp only [slowHalf, if_pos one_pos, one_mul] at hD
    obtain ⟨k1, k2⟩ := h3 he hf hN.injOn hN.isFlatFrame.spinorDirection W x y
      hW.isTestField.isCompactPath hW0 hx hy hxc hyc h0 hD
    have hE2 {r : ℝ} (hr : r ≤ ∫ b, ∫ z, E b z) : √r ≤ S * R := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hr.trans (iE.trans ?_)⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
    have i1 := hE2 (integral_integral_mono hE (fun _ _ => sq_nonneg _) fun b z => (hE1 b z).1)
    have i2 := hE2 (integral_integral_mono hE (fun _ _ => sq_nonneg _) fun b z => (hE1 b z).2.1)
    have i3 := hE2 (integral_integral_mono hE (fun _ _ => sq_nonneg _) fun b z => (hE1 b z).2.2.1)
    have i4 : pathMean e W ≤ S * R := hR1.trans (mul_le_mul_of_nonneg_right (hl1.trans hS1) hR)
    obtain ⟨N, hN'⟩ : ∃ N, N = (‖μ‖ * l ^ 3) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hN1 : 1 ≤ N := hN' ▸ Real.one_le_rpow hμl (by norm_num)
    have hN4 : N ^ 4 = ‖μ‖ * l ^ 3 := by
      rw [hN', ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← hN4] at iz
    have i5 : √(∫ b, ∫ z, ‖fderiv ℝ (x b) z‖ ^ 2) ≤ N ^ 2 * (S * R) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, iz.trans ?_⟩
      have l1 := mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ S ^ 2)
        (by positivity : 0 ≤ N ^ 4 * R ^ 2)
      linarith
    have h5 {P r r' M : ℝ} (hP : P ^ 2 ≤ C₃ * (r + pathMean e W) * r') (hr : r ≤ S * R)
        (hr' : r' ≤ M ^ 2 * (S * R)) (hr0 : 0 ≤ r') (hM : 0 ≤ M) : P ≤ (C₃ + 1) * S * M * R := by
      refine le_of_sq_le_sq (hP.trans ?_) (by positivity)
      have l1 := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hr i4) hC₃) hr' hr0
        (by positivity)
      have l2 : 0 ≤ (C₃ ^ 2 + 1) * (S * M * R) ^ 2 := by positivity
      linarith
    have i6 := h5 k1 i1 i5 (Real.sqrt_nonneg _) (by linarith)
    have i7 := h5 (M := 1) k2 i2 (by rwa [one_pow, one_mul]) (Real.sqrt_nonneg _) zero_le_one
    have hB2 : 2 * (C₃ + 1) * S ≤ B := by
      have l1 : 0 ≤ C₄ * ((1 + (|K| + 1)) * ((|K| + 1) * S)) := by positivity
      linarith
    have hB3 : C₄ * ((1 + (|K| + 1)) * ((|K| + 1) * S)) ≤ B := by
      have l1 : 0 ≤ 2 * (C₃ + 1) * S := by positivity
      linarith
    have hsl := (hW.isTestField.isCompactPath.slowPart (v := fun _ _ => v) (m := fun _ _ => -v)
      (n := fun _ => n) continuous_const continuous_const continuous_const).1
    have hfa := hW.isTestField.isCompactPath.sub hsl
    refine ⟨?_, ?_, fun {F a} hF ha hF0 hFW => ?_⟩
    · have l1 := (hsl.norm_le_add he hfa zero_le_one zero_le_one (h := W) fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _).2
      rw [one_mul, one_mul] at l1
      have l2 : (C₃ + 1) * S * 1 * R ≤ (C₃ + 1) * S * N * R := by gcongr
      have l3 := mul_le_mul_of_nonneg_right hB2 (by positivity : 0 ≤ N * R)
      rw [← hN']
      linarith
    · have l1 : 0 ≤ (C₃ + 1) * S * R := by positivity
      have l2 := mul_le_mul_of_nonneg_right hB2 hR
      linarith
    · have hk : 0 < |K| + 1 := by positivity
      refine (h4 he hf hN.injOn (x := x) (y := y) (E := E) (G := G) (F := F) (a := a)
        (k := (|K| + 1) * l) (r := S * R) hx hy hxc hyc hE hG
        (fun b z => ⟨(hE1 b z).1, (hE1 b z).2.1, (hG1 b z).2⟩) (fun b z h => ?_) ha (by positivity)
        (by positivity) ?_ ?_ ?_ hF.1 hF0 fun b z hb => ?_).trans ?_
      · have hb : (b.im, z) ∈ D := by_contra fun hb => by simp [h0 b z hb] at h
        refine (hW.norm_le b.re _ hb fun l1 => ?_).1.trans
          (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hl.le)
        have l2 := hD b z hb
        rw [l1, (isLinearMap_slowPart _ _ _).map_zero, sub_zero, norm_zero] at l2
        exact h.elim (· (norm_eq_zero.1 l2.1.symm)) (· (norm_eq_zero.1 l2.2.symm))
      · refine iE.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
      · refine iG.trans ?_
        have l1 : C₁ ≤ ((|K| + 1) * S) ^ 2 := by
          rw [mul_pow]
          have l2 : 1 ≤ (|K| + 1) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg K])
          have l3 := mul_le_mul_of_nonneg_right l2 (sq_nonneg S)
          linarith
        have l2 := mul_le_mul_of_nonneg_right l1 (sq_nonneg (l * R))
        linarith
      · have hv := hf.dotProduct_line
        have hFn (V : SpinorPair) : ‖slowPart v (-v) n V‖ ≤ ‖V‖ := by
          have l1 := norm_slowHalf_le hv.le (m := -v) (by simp [hv])
            hN.isFlatFrame.spinorDirection.le 1 V
          rwa [slowHalf, if_pos one_pos] at l1
        have h00 : slowPart v (-v) n 0 = 0 := (isLinearMap_slowPart _ _ _).map_zero
        have l1 := integral_norm_sq_eq he hf hN.injOn (.inl rfl) hsl
          (fun t y hy => by rw [hW0 t y hy, h00]) (G := fun p : ℂ × ℂ => x p.1 p.2)
          (fun b z hb => (h0 b z hb).1) fun b z hb => by rw [one_mul, (hD b z hb).1]
        have l2 := integral_norm_sq_eq he hf hN.injOn (.inl rfl) hfa
          (fun t y hy => by rw [hW0 t y hy, h00, sub_zero]) (G := fun p : ℂ × ℂ => y p.1 p.2)
          (fun b z hb => (h0 b z hb).2) fun b z hb => by rw [one_mul, (hD b z hb).2]
        have l3 := (hW.isTestField.isCompactPath.norm_le_add he hW.isTestField.isCompactPath
          zero_le_one le_rfl (h := fun t y => slowPart v (-v) n (W t y)) fun t y => by
            rw [one_mul, zero_mul, add_zero]
            exact hFn _).1
        have l4 := (hW.isTestField.isCompactPath.norm_le_add he hW.isTestField.isCompactPath
          zero_le_one zero_le_one (h := fun t y => W t y - slowPart v (-v) n (W t y)) fun t y => by
            rw [one_mul]
            exact (norm_sub_le _ _).trans (add_le_add le_rfl (hFn _))).1
        have hxi : Integrable fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2 :=
          integrable_norm_sq hx.continuous hxc
        have hyi : Integrable fun p : ℂ × ℂ => ‖y p.1 p.2‖ ^ 2 :=
          integrable_norm_sq hy.continuous hyc
        rw [integral_integral_add hxi hyi, l1, l2]
        rw [one_mul, zero_mul, add_zero] at l3
        rw [one_mul] at l4
        have l5 := pow_le_pow_left₀ (pathMean_nonneg _) (l3.trans hR1) 2
        have l6 := pow_le_pow_left₀ (pathMean_nonneg _) (l4.trans (add_le_add hR1 hR1)) 2
        have l7 : 5 ≤ ((|K| + 1) * S) ^ 2 := by
          have l8 : 1 * 3 ≤ (|K| + 1) * S :=
            mul_le_mul (by linarith [abs_nonneg K]) (by linarith) (by norm_num) hk.le
          have l9 := pow_le_pow_left₀ (by norm_num) l8 2
          linarith
        have l8 := mul_le_mul_of_nonneg_right l7 (sq_nonneg (l * R))
        linarith
      · have l1 := norm_le_norm_add_norm_sub' (W b.re (f (b.im, z)))
          (slowPart v (-v) n (W b.re (f (b.im, z))))
        rw [(hD b z hb).1, (hD b z hb).2] at l1
        exact (hFW b.re _ hb).trans (mul_le_mul_of_nonneg_left l1 (by positivity))
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right hB3 (by positivity : 0 ≤ a * R))
        have l1 : (|K| + 1) * l ≤ |K| + 1 := mul_le_of_le_one_right hk.le hl1
        have l2 : (1 + (|K| + 1) * l) * ((|K| + 1) * l) ≤ (1 + (|K| + 1)) * (|K| + 1) :=
          mul_le_mul (by linarith) l1 (by positivity) (by positivity)
        have l3 := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ C₄ * (a * (S * R)))
        linarith

end SeibergWitten.ZeroLine
