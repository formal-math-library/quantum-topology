/-
The linearised Seiberg-Witten equations along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ComodeAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.NearModes

/-!
# The linearised equation along a curve

The Seiberg-Witten equations, linearised at thin vortices along a holomorphic curve, are nearly the
linearised equation of the curve. So the products with finitely many modes control their kernel, if
the adjoint equation of the curve can be solved.

## Main results

* `SeibergWitten.VortexSurface.exists_sqrt_curveIntegral_curveOperator_le`: the size of the values of
  the linearised equation of the curve.
* `SeibergWitten.VortexSurface.IsDualSolvable.exists_pathMean_smul_le`
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products with two spinors that are near each other. -/
private theorem mul_abs_sub_mul_le {ρ I J J' A B C₁ C₂ C₃ C₄ c d m N r : ℝ} (hρ : 0 ≤ ρ)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : √A ≤ C₄ * (d * m)) (hb : √B ≤ C₃ * m) (hρr : ρ * r ≤ C₂ * (C₁ * N))
    (h : ρ * |I - c * J'| ≤ C₁ * N * √(A + B)) (h' : |J - J'| ≤ r * √B) :
    ρ * |I - c * J| ≤ (|C₁| * (C₄ * d + C₃) + c * (C₂ * |C₁| * C₃)) * N * m := by
  have h1 : √(A + B) ≤ √A + √B := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    linarith [Real.sq_sqrt hA, Real.sq_sqrt hB,
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  have h2 : |I - c * J| ≤ |I - c * J'| + c * |J - J'| := by
    rw [← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, abs_sub_comm I, abs_sub_comm I]
    refine le_of_eq_of_le ?_ (abs_add_le _ _)
    ring_nf
  have h3 : C₁ * N ≤ |C₁| * N := mul_le_mul_of_nonneg_right (le_abs_self C₁) hN
  have h4 : C₁ * N * √(A + B) ≤ |C₁| * N * (C₄ * (d * m) + C₃ * m) :=
    mul_le_mul h3 (h1.trans (add_le_add ha hb)) (Real.sqrt_nonneg _) (by positivity)
  have h5 : ρ * (r * √B) ≤ C₂ * (|C₁| * N) * (C₃ * m) := by
    rw [← mul_assoc]
    exact mul_le_mul (hρr.trans (mul_le_mul_of_nonneg_left h3 hC₂)) hb (Real.sqrt_nonneg _)
      (by positivity)
  have h6 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h' hρ).trans h5) hc
  linarith [mul_le_mul_of_nonneg_left h2 hρ]

/-- The estimate of a variation in terms of the errors. -/
private theorem le_of_estimates {s K δ E X Z F T G A W I x y : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hX : 0 ≤ X) (hF : 0 ≤ F) (hT : 0 ≤ T) (hx : 0 ≤ x) (h1 : X ^ 2 ≤ G)
    (h2 : |G - A - W| ≤ δ * X * Z) (h3 : s ^ 2 * W ≤ I + E * X) (h4 : I ≤ s * F * (K * X) + E * X)
    (h5 : s ^ 2 * A ≤ K * X * (T + E)) (h6 : s * Z ≤ x + E) (h7 : y ≤ s * X + E) :
    y ≤ K * (F + s⁻¹ * T) + δ * x + ((K + 2) / s + δ + 1) * E := by
  have h8 : s * X ≤ K * (F + s⁻¹ * T) + δ * x + ((K + 2) / s + δ) * E := by
    rcases hX.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ (mul_pos hs h0)
      have h9 := mul_le_mul_of_nonneg_left (h1.trans (by linarith [le_abs_self (G - A - W)] :
        G ≤ A + W + δ * X * Z)) (sq_nonneg s)
      have h10 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ δ * (s * X))
      have h11 : (K * (F + s⁻¹ * T) + δ * x + ((K + 2) / s + δ) * E) * (s * X) =
          s * F * (K * X) + K * X * T + (K + 2) * E * X + δ * (s * X) * (x + E) := by
        field_simp
        ring
      rw [h11]
      linarith
  linarith

/-- The estimate of a variation near a mode. -/
private theorem le_of_errors {n : ℕ} {a A T Q : Fin n → ℝ} {s K δ ρ ε c a₁ a₂ a₃ C₄ C₅ C₆ C₇ : ℝ}
    {X Z w G W F l v r m U L J J' M Mx D y z : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hρ : 1 ≤ ρ) (hε : 0 ≤ ε) (hX : 0 ≤ X) (hF : 0 ≤ F)
    (hl0 : 0 ≤ l) (hv : 0 ≤ v) (hr : 0 ≤ r) (hm : 0 ≤ m) (hQ : ∀ i, 0 ≤ Q i)
    (ha₃ : 0 ≤ a₃) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆) (hC₇ : 0 ≤ C₇)
    (hc0 : 0 ≤ c) (c3 : a₃ * a₁ + C₄ * ((s + C₇) * K + a₃) * a₁ ≤ c) (c4 : C₇ * K ≤ c)
    (c5 : C₅ * (a₁ + a₂) * ∑ i, Q i ≤ c) (c6 : a₁ + C₇ * a₂ ≤ c) (c7 : a₁ + (C₆ + C₇) * a₂ ≤ c)
    (hlε : l ≤ ρ * ε) (hrm : ρ * r + m ≤ ρ * (a₁ * ε)) (hZ : Z ≤ ρ * (a₂ * ε)) (hXZ : X ≤ Z)
    (h1 : X ^ 2 ≤ G) (h2 : |G - ∑ i, a i * A i - W| ≤ δ * X * Z) (ha : ∀ i, |a i| ≤ K * X)
    (hw : w ≤ K * X) (hU : |U - s * w| ≤ C₇ / ρ * w) (hL : L ≤ a₃ * X)
    (hJ : ρ * |J - s ^ 2 * W| ≤ C₄ * (U + L) * m) (hJ' : |J'| ≤ L * r)
    (h3 : |J + J'| ≤ l * U) (h4 : |J + J'| ≤ F * U)
    (h5 : ∀ i, |T i - s ^ 2 * A i| ≤ C₅ * Q i * (r + ρ⁻¹ * Z))
    (hM : |M - s * Z| ≤ C₇ / ρ * Z) (hMv : M ≤ v + r)
    (hMx : |Mx - s * X| ≤ C₇ / ρ * X) (hD : D ≤ C₆ / ρ * Z) (hy : y ≤ r + z) (hz : z ≤ D + Mx) :
    y ≤ K * (F + s⁻¹ * ∑ i, |T i|) + δ * v + ((K + 2) / s + δ + 1) * (c * ε) := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have e0 {C : ℝ} (hC : 0 ≤ C) : C / ρ * Z ≤ C * a₂ * ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]
    linarith [mul_le_mul_of_nonneg_left hZ hC]
  have e1 : r ≤ a₁ * ε := le_of_mul_le_mul_left (by linarith) hρ0
  have e2 : m ≤ ρ * (a₁ * ε) := by linarith [mul_nonneg hρ0.le hr]
  have e3 : C₇ / ρ ≤ C₇ := div_le_self hC₇ hρ
  have hKX := mul_nonneg hK hX
  have e4 : U ≤ (s + C₇ / ρ) * (K * X) := by
    have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ s + C₇ / ρ)
    linarith [le_abs_self (U - s * w)]
  have hcε (h : ℝ) (hh : h ≤ c) : h * ε ≤ c * ε := mul_le_mul_of_nonneg_right hh hε
  refine le_of_estimates (I := J + J') hs hK hδ (mul_nonneg hc0 hε) hX hF
    (Finset.sum_nonneg fun i _ => abs_nonneg _) hv h1 h2 ?_ ?_ ?_ ?_ ?_
  · have g1 : L * r ≤ a₃ * X * (a₁ * ε) := mul_le_mul hL e1 hr (by positivity)
    have g2 : C₄ * (U + L) * m ≤ C₄ * ((s + C₇) * (K * X) + a₃ * X) * (ρ * (a₁ * ε)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (e4.trans ?_) hL) hC₄) e2 hm
        (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hKX
    have g3 : |J - s ^ 2 * W| ≤ C₄ * ((s + C₇) * (K * X) + a₃ * X) * (a₁ * ε) :=
      le_of_mul_le_mul_left (by linarith) hρ0
    have g4 := mul_le_mul_of_nonneg_right (hcε _ c3) hX
    linarith [neg_abs_le (J - s ^ 2 * W), neg_abs_le J']
  · have g1 := le_abs_self (J + J')
    have g2 : J + J' ≤ F * (s * (K * X)) + l * (C₇ / ρ * (K * X)) := by
      have k0 : 0 ≤ s * (K * X) := by positivity
      have k1 : 0 ≤ C₇ / ρ * (K * X) := by positivity
      rcases le_total F l with h | h
      · linarith [mul_le_mul_of_nonneg_left e4 hF, mul_le_mul_of_nonneg_right h k1]
      · linarith [mul_le_mul_of_nonneg_left e4 hl0, mul_le_mul_of_nonneg_right h k0]
    have g3 : l * (C₇ / ρ * (K * X)) ≤ C₇ * K * ε * X := by
      rw [show l * (C₇ / ρ * (K * X)) = l * (C₇ * K * X) / ρ by ring, div_le_iff₀ hρ0]
      linarith [mul_le_mul_of_nonneg_right hlε (by positivity : 0 ≤ C₇ * K * X)]
    linarith [mul_le_mul_of_nonneg_right (hcε _ c4) hX]
  · have g1 : ρ⁻¹ * Z ≤ a₂ * ε := by
      rw [inv_mul_le_iff₀ hρ0]
      exact hZ
    have g2 (i : Fin n) : s ^ 2 * (a i * A i) ≤
        K * X * |T i| + K * X * (C₅ * (a₁ + a₂) * ε) * Q i := by
      have k1 : |s ^ 2 * A i| ≤ |T i| + C₅ * Q i * (a₁ * ε + a₂ * ε) := by
        have := mul_le_mul_of_nonneg_left (add_le_add e1 g1) (mul_nonneg hC₅ (hQ i))
        have := abs_sub_abs_le_abs_sub (s ^ 2 * A i) (T i)
        rw [abs_sub_comm] at this
        linarith [h5 i]
      have k2 := mul_le_mul (ha i) k1 (abs_nonneg _) hKX
      rw [← abs_mul] at k2
      linarith [le_abs_self (a i * (s ^ 2 * A i))]
    have g3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => g2 i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at g3
    linarith [mul_le_mul_of_nonneg_left (hcε _ c5) hKX]
  · linarith [neg_abs_le (M - s * Z), e0 hC₇, hcε _ c6]
  · linarith [le_abs_self (Mx - s * X), e0 hC₇, e0 hC₆, hcε _ c7,
      mul_le_mul_of_nonneg_left hXZ (by positivity : 0 ≤ C₇ / ρ)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  {κ d : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)

include hu hu0 hv hvl hv1 hσ hd hc hΩ

/-- **The linearised equation of the curve** is bounded by the first derivatives. -/
theorem exists_sqrt_curveIntegral_curveOperator_le : ∃ C, 0 ≤ C ∧ ∀ η w : ℝ → Y → ℍ[ℝ],
    IsTestField univ η → IsTestField Ω (spread σ d foot η) → IsTestField univ w →
    (∀ t y, σ t y = 0 → w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
      √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ≤ C * curveMeanOne e σ d foot η := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_curveOperator_sub_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₂, hC₂, h2⟩ := exists_sqrt_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  have hd0 := hd.pos
  refine ⟨C₂ * (C₁ * d), by positivity, fun η w hη hH hw hwη => ?_⟩
  have hW := isTestField_spread_of_curveOperator hu hu0 hv hv1 hσ hd hc hΩ hH hw hwη
  let F : Option (Fin 4) → ℝ → Y → ℍ[ℝ] := fun i => i.elim η fun k t y =>
    pathDeriv e (spread σ d foot η) t y (unit k)
  have hF (i : Option (Fin 4)) : IsTestField Ω (spread σ d foot (F i)) := by
    rcases i with _ | k
    · exact hH
    · refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hH
        (hH.pathDeriv he (unit k)).1 fun p _ hp => ?_
      exact pathDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hp) _
  have h3 (t : ℝ) (y : Y) : ‖spread σ d foot w t y‖ ≤
      C₁ * ‖∑ i, ‖spread σ d foot (F i) t y‖‖ := by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    rcases le_or_gt (2 * d / 3) ‖σ t y‖ with h0 | h0
    · rw [spread, tubeCutoff_eq_zero hd0 h0, zero_smul, norm_zero]
      positivity
    · have hq := hd.eq_zero (t, y) (by linarith)
      have h4 := (h1 η hH (foot (t, y))).1
      rw [← hwη _ _ hq, spread_of_eq_zero hd hq] at h4
      simp only [spread, norm_smul, Fintype.sum_option, F, Option.elim, ← Finset.mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
  have h4 (i : Option (Fin 4)) : IsCompactPath fun t y => ‖spread σ d foot (F i) t y‖ :=
    (hF i).isCompactPath.of_eq_zero (hF i).1.continuous.norm fun t y h => by rw [h, norm_zero]
  have h5 := IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => h4 i
  have h6 : ∑ i, pathMean e (fun t y => ‖spread σ d foot (F i) t y‖) =
      d * curveMeanOne e σ d foot η := by
    rw [curveMeanOne_eq hd hσ.contMDiff.continuous, Fintype.sum_option, mul_add, Finset.mul_sum]
    simp only [curveMean, mul_div_cancel₀ _ hd0.ne', pathMean, norm_norm]
    rfl
  refine (h2 w hw hW).trans ?_
  rw [mul_assoc, mul_assoc, ← h6]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  exact ((IsCompactPath.sum _ fun i _ => h4 i).pathMean_le_mul he hC₁ h3).trans
    (mul_le_mul_of_nonneg_left h5 hC₁)

include hg hκ

/-- **The adjoint equation on the modes of the second type**, against the modes of the first type,
is the linearised equation of the curve. -/
theorem exists_abs_integral_comode_mode_sub_le : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ) (w η w' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w → IsTestField univ η →
      IsTestField Ω (spread σ d foot η) →
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ w' →
      (∀ t y, σ t y = 0 →
        w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
      let U := comode he u κ g ρ σ (spread σ d foot w)
      let L := pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) U
      ρ * |∫ p : ℝ × Y, ⟪L p.1 p.2,
            mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) - (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
            curveIntegral e σ foot fun t y => ⟪w t y, w' t y⟫| ≤
        C * (pathMean e U + pathMean e L) * curveMeanOne e σ d foot η := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, ρ₁, h1⟩ := exists_abs_integral_mode_sub_le hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ
    subset_rfl hΩ
  obtain ⟨C₂, ρ₂, hC₂, h2⟩ :=
    exists_sqrt_curveIntegral_le_pathMean hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₃, hC₃, h3⟩ :=
    exists_sqrt_curveIntegral_curveOperator_le hu hu0 hv hvl hv1 hσ hd hc hΩ
  obtain ⟨C₄, hC₄, h4⟩ := exists_sqrt_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  set c₀ := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2
  have hd0 := hd.pos
  refine ⟨|C₁| * (C₄ * d + C₃) + c₀ * (C₂ * |C₁| * C₃), max 1 (max ρ₁ ρ₂), by positivity,
    fun ρ w η w' hρ hw hW hwc hη hH hηv hw' hwη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  intro U L
  have hU := isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hW
  obtain ⟨x, hx, hX, hxc, hR, hI⟩ := h1 ρ U hρ₁ hU
  have hT := hI η w' hη hH hηv hw' hwη
  have hW' := isTestField_spread_of_curveOperator hu hu0 hv hv1 hσ hd hc hΩ hH hw' hwη
  have h5 := abs_curveIntegral_inner_sub_le hv hvl hv1 hσ hd hc hn hn1 hw hW hx hX hw' hW'
  have h6 : (spread σ d foot fun t y => w t y - x t y) = fun t y =>
      spread σ d foot w t y - spread σ d foot x t y :=
    funext fun t => funext fun y => smul_sub _ _ _
  have hcx := isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hX
  have h7 := h2 ρ (fun t y => w t y - x t y) hρ₂ (hw.sub hx) (by rw [h6]; exact hW.sub hX)
  have h8 : pathMean e (fun t y => modeValue κ g ρ ‖σ t y‖ 0
      (spread σ d foot (fun t y => w t y - x t y) t y)) ≤
        pathMean e fun t y => U t y - comode he u κ g ρ σ (spread σ d foot x) t y := by
    refine ((hU.sub hcx).isCompactPath.pathMean_le_mul he zero_le_one fun t y => ?_).trans_eq
      (one_mul _)
    rw [one_mul, h6, show U t y - _ = _ from (comode_sub _ t y).symm, ← norm_snd_modeValue]
    exact WithLp.norm_snd_le _ _
  have h9 := h3 η w' hη hH hw' hwη
  have h10 := h4 η hη hH
  have h11 := pathMean_spread_le (e := e) (σ := σ) hd0 foot η
  have h12 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hη hH)
    (isCurveFunction_norm_sq hd hw' hW') 1 1 (h := fun t y => ‖η t y‖ ^ 2 + ‖w' t y‖ ^ 2)
      fun t y _ => by rw [one_mul, one_mul]
  rw [one_mul, one_mul] at h12
  rw [h12] at hT
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hη hH
  have hB := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw' hW'
  have hN : 0 ≤ pathMean e U + pathMean e L := add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have h13 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h8 hC₂)) hρ0.le
  rw [mul_left_comm] at h13
  exact mul_abs_sub_mul_le hρ0.le hc₀.le hN hC₂ hA hB
    (h10.trans (mul_le_mul_of_nonneg_left h11 hC₄)) h9
      (h13.trans (mul_le_mul_of_nonneg_left hR hC₂)) hT h5

omit hΩ in
/-- **Cut-offs of modes** are nearly the modes of the fields that are cut off. -/
private theorem exists_pathMean_smul_mode_sub_le {β : ℝ → Y → ℝ}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β p.1 p.2)
    (hβ1 : ∃ C, ∀ t y k, |pathDeriv e β t y (unit k)| ≤ C) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (η : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ → IsTestField univ η → IsTestField Ω (spread σ d foot η) →
      pathMean e (fun t y => β t y • mode v e κ g ρ σ (normalField he u v σ d foot η) t y -
        mode v e κ g ρ σ (normalField he u v σ d foot fun t y => β t y • η t y) t y) ≤
          C / ρ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨K₀, hK₀⟩ := hβ1
  obtain ⟨C₀, hC₀, h0⟩ := exists_pathMean_modeValue_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K₀
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨C₀ * (C₁ * (4 * K + 1)), by positivity, fun ρ η hρ hη hH => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  set N := normalField he u v σ d foot η
  have h2 (t : ℝ) (y : Y) : β t y • mode v e κ g ρ σ N t y -
      mode v e κ g ρ σ (normalField he u v σ d foot fun t y => β t y • η t y) t y =
        modeValue κ g ρ ‖σ t y‖ ((β t y - β (foot (t, y)).1 (foot (t, y)).2) •
          (star (normalVector e σ t y (N t y)) * imQ (v t y)))
            ((β t y - β (foot (t, y)).1 (foot (t, y)).2) • N t y) := by
    have h3 : normalField he u v σ d foot (fun t y => β t y • η t y) t y =
        β (foot (t, y)).1 (foot (t, y)).2 • N t y :=
      (congrArg (alphaMap _ _) (smul_comm _ _ _)).trans (map_smul _ _ _)
    rw [mode, mode, h3, normalVector_smul, Quaternion.star_smul, smul_mul_assoc, modeValue_smul,
      ← sub_smul, ← modeValue_smul]
  have h4 (t : ℝ) (y : Y) : |β t y - β (foot (t, y)).1 (foot (t, y)).2| * ‖N t y‖ ≤
      C₁ * ‖σ t y‖ * ‖spread σ d foot η t y‖ := by
    rcases eq_or_ne (spread σ d foot η t y) 0 with h5 | h5
    · simp [N, normalField, h5, alphaPart]
    obtain ⟨-, h6, -, h7⟩ := hH.foot_mem hd (p := (t, y)) h5
    have h8 := h1 (fun t y => β t y • 1) (hβ.smul contMDiff_const) (fun t y k => by
      rw [pathDeriv_smul (hβ.mdifferentiable (by simp) (t, y)) mdifferentiableAt_const,
        pathDeriv_const, smul_zero, add_zero, norm_smul, norm_one, mul_one]
      exact hK₀ t y k) (t, y) h6 h7
    rw [← sub_smul, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at h8
    refine mul_le_mul h8 (le_of_sq_le_sq ?_ (norm_nonneg _)) (norm_nonneg _) (by positivity)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (norm_sq_eq (φ := spread σ d foot η t y) (hv1 t y) (hn1 y)).symm
  simp only [h2]
  rw [mul_div_assoc]
  refine h0 (C₁ * (4 * K + 1) / ρ) ρ _ _ η (by positivity) hρ hη hH fun t y => ?_
  rw [norm_smul, norm_smul, norm_mul, norm_star, norm_imQ (hv1 t y), mul_one, Real.norm_eq_abs]
  have h5 := mul_le_mul_of_nonneg_left (hK.norm_normalVector_le t y (N t y))
    (abs_nonneg (β t y - β (foot (t, y)).1 (foot (t, y)).2))
  have h6 := mul_le_mul_of_nonneg_left (h4 t y) (by positivity : 0 ≤ 4 * K + 1)
  have h7 : C₁ * (4 * K + 1) * ‖σ t y‖ ≤ C₁ * (4 * K + 1) / ρ * (1 + ρ * ‖σ t y‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
    have : 0 ≤ C₁ * (4 * K + 1) := by positivity
    linarith
  have h8 := mul_le_mul_of_nonneg_right h7 (norm_nonneg (spread σ d foot η t y))
  linarith

omit hu hu0 hΩ hg hκ in
/-- Integrals over the curve of finite linear combinations. -/
private theorem curveIntegral_sum (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {ι : Type*} [Fintype ι]
    {f : ι → ℝ → Y → ℝ} {h : ℝ → Y → ℝ} (hf : ∀ i, IsCurveFunction σ Ω (f i)) (a : ι → ℝ)
    (hh : ∀ t y, σ t y = 0 → h t y = ∑ i, a i * f i t y) :
    curveIntegral e σ foot h = ∑ i, a i * curveIntegral e σ foot (f i) := by
  have h1 (i : ι) := (hf i).tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  refine ((tendsto_finsetSum _ fun i _ => (h1 i).2.const_mul (a i)).congr' ?_).limUnder_eq
  have hd0 := hd.pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
  simp only [mul_left_comm (a _), ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (((h1 i).1 r hr.2.le).const_mul (a i)).const_mul _]
  refine setIntegral_congr_fun (measurableSet_lt hσ.contMDiff.continuous.norm.measurable
    measurable_const) fun p (hp : ‖σ p.1 p.2‖ < r) => ?_
  simp only [hh _ _ (hd.eq_zero p (by linarith [hr.2])), Finset.mul_sum]

omit hu hu0 hΩ hg hκ in
/-- The products of the adjoint equation with a normal field. -/
private theorem curveIntegral_inner_sub_sub
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {n : ℕ} {q : Fin n → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ IsTestField Ω (spread σ d foot (q i)))
    {x η w w' : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x))
    (hη : IsTestField univ η) (hw : IsTestField univ w) (hW : IsTestField Ω (spread σ d foot w))
    (hw' : IsTestField univ w') (a : Fin n → ℝ) :
    curveIntegral e σ foot
        (fun t y => ⟪x t y - ∑ i, a i • q i t y, η t y⟫ - ⟪w t y, w' t y⟫) =
      curveIntegral e σ foot (fun t y => ⟪x t y, η t y⟫) -
        ∑ i, a i * curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) -
          curveIntegral e σ foot fun t y => ⟪w t y, w' t y⟫ := by
  have h1 (j : Option (Option (Fin n))) : IsCurveFunction σ Ω (j.elim (fun t y => ⟪w t y, w' t y⟫)
      fun j => j.elim (fun t y => ⟪x t y, η t y⟫) fun i t y => ⟪q i t y, η t y⟫) := by
    rcases j with _ | _ | i
    · exact hw.isCurveFunction_inner hd hW hw'.1.continuous
    · exact hx.isCurveFunction_inner hd hX hη.1.continuous
    · exact (hq i).1.isCurveFunction_inner hd (hq i).2 hη.1.continuous
  rw [curveIntegral_sum hv hvl hv1 hσ hd hc hn hn1 h1 (fun j => j.elim (-1) fun j => j.elim 1
    fun i => -a i) fun t y _ => ?_]
  · simp only [Fintype.sum_option, Option.elim, neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  · simp only [Fintype.sum_option, Option.elim, neg_mul, Finset.sum_neg_distrib, one_mul,
      inner_sub_left, sum_inner, real_inner_smul_left]
    ring

omit hg hκ in
/-- **The solutions of the adjoint equation** have bounded derivatives. -/
private theorem exists_curveMeanOne_le_norm {n : ℕ} {q : Fin n → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ IsTestField Ω (spread σ d foot (q i))) {K δ : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) : ∃ C, 0 ≤ C ∧ ∀ (x w : ℝ → Y → ℍ[ℝ]) (a : Fin n → ℝ),
      IsTestField univ x → IsTestField Ω (spread σ d foot x) → IsTestField univ w →
      IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
      ∑ i, a i ^ 2 + curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤
        K ^ 2 * curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) →
      (∀ η w' : ℝ → Y → ℍ[ℝ], IsTestField univ η → IsTestField Ω (spread σ d foot η) →
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ w' →
        (∀ t y, σ t y = 0 →
          w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
        curveIntegral e σ foot
            (fun t y => ⟪x t y - ∑ i, a i • q i t y, η t y⟫ - ⟪w t y, w' t y⟫) ^ 2 ≤
          δ ^ 2 * curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) *
            curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) →
      curveMeanOne e σ d foot w ≤ C * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_curveMeanOne_le_of_forall hn hn1 hv hvl hv1 hσ hd hΩ hc
  obtain ⟨N, hN⟩ : ∃ N : (ℝ → Y → ℍ[ℝ]) → ℝ, ∀ x, √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) =
    N x := ⟨_, fun _ => rfl⟩
  have hN0 (x : ℝ → Y → ℍ[ℝ]) : 0 ≤ N x := hN x ▸ Real.sqrt_nonneg _
  have hA : 0 ≤ ∑ i, N (q i) := Finset.sum_nonneg fun i _ => hN0 _
  refine ⟨C₁ * (1 + K * ∑ i, N (q i) + δ + K), by positivity,
    fun x w a hx hX hw hW hwc hK1 h => ?_⟩
  have hs {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x)) :
      curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) = N x ^ 2 := by
    rw [← hN, Real.sq_sqrt (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX)]
  simp only [hN] at h1 ⊢
  rw [hs hx hX, hs hw hW, ← mul_pow] at hK1
  have hKx : 0 ≤ K * N x := mul_nonneg hK (hN0 x)
  have h2 (i : Fin n) : |a i| ≤ K * N x :=
    abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg (a i))
      (Finset.mem_univ i)).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hK1)) hKx
  have h3 : N w ≤ K * N x := le_of_sq_le_sq ((le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => sq_nonneg (a i))).trans hK1) hKx
  have hM : 0 ≤ (1 + K * ∑ i, N (q i) + δ) * N x := mul_nonneg (by positivity) (hN0 x)
  refine (h1 w _ hM hw hW hwc fun η w' hη hH hηv hw' hwη => ?_).trans ?_
  · have h5 := h η w' hη hH hηv hw' hwη
    rw [curveIntegral_inner_sub_sub hv hvl hv1 hσ hd hc hn hn1 hq hx hX hη hw hW hw', hs hx hX,
      hs hη hH, ← mul_pow, ← mul_pow] at h5
    have h6 := abs_le_of_sq_le_sq h5 (mul_nonneg (mul_nonneg hδ (hN0 x)) (hN0 η))
    have h7 := abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc hx hX hη hH
    have h8 (i : Fin n) : |a i * curveIntegral e σ foot fun t y => ⟪q i t y, η t y⟫| ≤
        K * N x * (N (q i) * N η) := by
      have h9 := abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc (hq i).1 (hq i).2 hη hH
      rw [hN, hN] at h9
      rw [abs_mul]
      exact mul_le_mul (h2 i) h9 (abs_nonneg _) hKx
    have h9 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun i _ => h8 i)
    rw [← Finset.mul_sum, ← Finset.sum_mul] at h9
    rw [hN, hN] at h7
    rw [abs_le] at h6 h7 h9 ⊢
    constructor <;> linarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC₁

omit hΩ in
/-- **Products with the modes of the first type**, for variations that are near such a mode. -/
private theorem exists_abs_integral_mode_inner_sub_le : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ) (q η : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → IsTestField univ q →
      IsTestField Ω (spread σ d foot q) →
      (∀ t y, imQ (v t y) * q t y = q t y * imQ (direction he u y)) → IsTestField univ η →
      IsTestField Ω (spread σ d foot η) →
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField Ω V →
      |∫ p : ℝ × Y, ⟪mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2, V p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) - (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
          curveIntegral e σ foot fun t y => ⟪q t y, η t y⟫| ≤
        C * √(curveIntegral e σ foot fun t y => ‖q t y‖ ^ 2) *
          (pathMean e (fun t y => V t y - mode v e κ g ρ σ (normalField he u v σ d foot η) t y) +
            ρ⁻¹ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_integral_mode_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨ρ₂, h2⟩ := exists_pathMean_mode_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  set c₀ := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2
  refine ⟨√(2 * c₀) + C₁, max 1 ρ₂, by positivity,
    fun ρ q η V hρ hq hQ hqv hη hH hηv hV => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h3 {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField Ω (spread σ d foot x)) :=
    (isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField (he := he) (u := u) hn hv hx)).isCompactPath
  have h4 := h1 ρ q η hρ1 hq hQ hqv hη hH hηv
  have h5 := (h2 ρ q ((le_max_right _ _).trans hρ) hq hQ).1 hqv
  have h6 := (h3 hQ).abs_integral_inner_le he (hV.isCompactPath.sub (h3 hH))
  have h7 := (h3 hQ).integrable_inner he (hV.isCompactPath.sub (h3 hH))
  have h8 : ∫ p : ℝ × Y, ⟪mode v e κ g ρ σ (normalField he u v σ d foot q) p.1 p.2, V p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = _ :=
    (integral_congr_ae (.of_forall fun p => by simp only [← inner_add_right, sub_add_cancel])).trans
      (integral_add h7 ((h3 hQ).integrable_inner he (h3 hH)))
  have h9 := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖q t y‖ ^ 2)
  have h10 := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)
  have h11 := pathMean_nonneg (e := e) fun t y =>
    V t y - mode v e κ g ρ σ (normalField he u v σ d foot η) t y
  rw [h8, add_sub_assoc]
  refine (abs_add_le _ _).trans ((add_le_add (h6.trans (mul_le_mul_of_nonneg_right h5 h11))
    h4).trans ?_)
  rw [div_eq_mul_inv]
  generalize √(curveIntegral e σ foot fun t y => ‖q t y‖ ^ 2) = x at *
  generalize √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) = y at *
  generalize pathMean e (fun t y => V t y -
    mode v e κ g ρ σ (normalField he u v σ d foot η) t y) = r at *
  have h12 : 0 ≤ C₁ * x * r := by positivity
  have h13 : 0 ≤ √(2 * c₀) * x * (ρ⁻¹ * y) := by positivity
  linarith

omit hΩ in
/-- **The norms of the modes** of both types. -/
private theorem exists_abs_pathMean_mode_sub_mul_le : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (w : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsTestField univ w → IsTestField Ω (spread σ d foot w) →
      let s := √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2)
      let N := √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)
      ((∀ t y, imQ (v t y) * w t y = w t y * imQ (direction he u y)) →
        |pathMean e (mode v e κ g ρ σ (normalField he u v σ d foot w)) - s * N| ≤ C / ρ * N) ∧
      (IsConormal he u v σ w →
        |pathMean e (comode he u κ g ρ σ (spread σ d foot w)) - s * N| ≤ C / ρ * N) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C, h⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  refine ⟨|C| / √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2), by positivity,
    fun ρ w hρ hw hW => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  intro s N
  have hs : 0 < s := Real.sqrt_pos.2 hc₀
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have h1 := h ρ w hρ hw hW
  rw [← Real.sq_sqrt (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hW),
    ← Real.sq_sqrt hc₀.le] at h1
  have h2 {x : ℝ} (hx : 0 ≤ x) (h : |x ^ 2 - s ^ 2 * N ^ 2| ≤ C / ρ * N ^ 2) :
      |x - s * N| ≤ |C| / s / ρ * N := by
    rcases hN.eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero,
        abs_of_nonneg (sq_nonneg x)] at h
      rw [← h0, mul_zero, mul_zero, sub_zero, pow_eq_zero_iff two_ne_zero |>.1
        (h.antisymm (sq_nonneg x)), abs_zero]
    · refine le_of_mul_le_mul_right (le_trans ?_ (h.trans ?_)) (mul_pos hs h0)
      · rw [← mul_pow, sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ x + s * N)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx) (abs_nonneg _)
      · rw [show |C| / s / ρ * N * (s * N) = |C| / ρ * N ^ 2 by field_simp]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) hρ0.le)
          (sq_nonneg N)
  exact ⟨fun hw => h2 (pathMean_nonneg _) (h1.1 hw), fun hw => h2 (pathMean_nonneg _) (h1.2 hw)⟩

/-- **The linearised equation where the current is simple.** -/
theorem IsDualSolvable.exists_pathMean_smul_le {n : ℕ} {q : Fin n → ℝ → Y → ℍ[ℝ]}
    {Ω₁ Ω' : Set (ℝ × Y)} (hΩ' : Ω' ⊆ Ω) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hq : ∀ i, IsTestField Set.univ (q i) ∧ IsTestField Ω (spread σ d foot (q i)) ∧
      ∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y))
    (h : IsDualSolvable he u v σ P B d foot q Ω Ω₁ Ω' K δ) {β f : ℝ → Y → ℝ}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β p.1 p.2)
    (hβ0 : ∀ t y, β t y ∈ Icc (0 : ℝ) 1) (hβ1 : ∃ C, ∀ t y k, |pathDeriv e β t y (unit k)| ≤ C)
    (hβΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ tsupport (fun p : ℝ × Y => β p.1 p.2) → p ∈ Ω₁)
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (hf1 : ∀ p ∈ Ω', f p.1 p.2 = 1) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ V : ℝ → Y → SpinorPair, IsTestField Ω V →
      let L := pathHessian he u 1 (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) V
      pathMean e (fun t y => β t y • V t y) ≤
        K * (pathMean e (fun t y => f t y • L t y) +
          (√(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2))⁻¹ * ∑ i, |∫ p : ℝ × Y, ⟪mode v e κ g ρ σ
            (normalField he u v σ d foot (q i)) p.1 p.2, V p.1 p.2⟫
              ∂(volume.prod (frameVolume e))|) +
        δ * pathMean e V + C / ρ * (pathMean e V + pathMean e L) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hq' (i : Fin n) : IsTestField univ (q i) ∧ IsTestField Ω (spread σ d foot (q i)) :=
    ⟨(hq i).1, (hq i).2.1⟩
  obtain ⟨C₁, ρ₁, h1⟩ := exists_norm_sub_mode_le hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ
  obtain ⟨C₂, ρ₂, h2⟩ := exists_pathMean_comode_le hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ
  obtain ⟨C₃, hC₃, h3⟩ := exists_curveMeanOne_le_norm hu hu0 hv hvl hv1 hσ hd hc hΩ hq' hK hδ
  obtain ⟨C₄, ρ₄, hC₄, h4⟩ :=
    exists_abs_integral_comode_mode_sub_le hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ
  obtain ⟨C₅, ρ₅, hC₅, h5⟩ :=
    exists_abs_integral_mode_inner_sub_le hu hu0 hv hvl hv1 hσ hg hκ hd hc
  obtain ⟨C₆, hC₆, h6⟩ :=
    exists_pathMean_smul_mode_sub_le hu hu0 hv hvl hv1 hσ hg hκ hd hc hβ hβ1
  obtain ⟨C₇, hC₇, h7⟩ := exists_abs_pathMean_mode_sub_mul_le hu hu0 hv hvl hv1 hσ hg hκ hd hc
  obtain ⟨C₈, hC₈, h8⟩ := exists_sqrt_curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) = s :=
    ⟨_, Real.sqrt_pos.2 hc₀, rfl⟩
  have hs3 : ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = s ^ 2 := by rw [← hs2, Real.sq_sqrt hc₀.le]
  obtain ⟨N, hN⟩ : ∃ N : (ℝ → Y → ℍ[ℝ]) → ℝ, ∀ x, √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) =
    N x := ⟨_, fun _ => rfl⟩
  have hN0 (x : ℝ → Y → ℍ[ℝ]) : 0 ≤ N x := hN x ▸ Real.sqrt_nonneg _
  have hNs {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) (hX : IsTestField Ω (spread σ d foot x)) :
      curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) = N x ^ 2 := by
    rw [← hN, Real.sq_sqrt (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX)]
  simp only [hs2] at h7
  simp only [hs3, hN] at h3 h4 h5 h6 h7 h8
  have hd0 := hd.pos
  obtain ⟨ρ₀, r0, r1, r2, r4, r5⟩ : ∃ ρ₀, 1 ≤ ρ₀ ∧ ρ₁ ≤ ρ₀ ∧ ρ₂ ≤ ρ₀ ∧ ρ₄ ≤ ρ₀ ∧ ρ₅ ≤ ρ₀ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₁).and ((eventually_ge_atTop ρ₂).and
      ((eventually_ge_atTop ρ₄).and (eventually_ge_atTop ρ₅))))).exists
  set a₂ := C₈ * (d * |C₁|)
  obtain ⟨c, hc0, c3, c4, c5, c6, c7⟩ : ∃ c : ℝ, 0 ≤ c ∧
      |C₂| * C₃ * |C₁| + C₄ * ((s + C₇) * K + |C₂| * C₃) * |C₁| ≤ c ∧ C₇ * K ≤ c ∧
      C₅ * (|C₁| + a₂) * ∑ i, N (q i) ≤ c ∧ |C₁| + C₇ * a₂ ≤ c ∧ |C₁| + (C₆ + C₇) * a₂ ≤ c :=
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))).exists
  refine ⟨((K + 2) / s + δ + 1) * c, ρ₀, fun ρ hρ V hV => ?_⟩
  intro L
  rw [hs2]
  have hρ1 := r0.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨η, hη, hH, hηv, hR⟩ := h1 ρ (r1.trans hρ) V hV
  obtain ⟨hx, hX, hX₁⟩ := isTestField_spread_smul hσ hd hβ hη hH hβΩ
  have hxv (t : ℝ) (y : Y) : imQ (v t y) * β t y • η t y = β t y • η t y *
      imQ (direction he u y) := by
    rw [mul_smul_comm, smul_mul_assoc, hηv]
  obtain ⟨w, a, hw, hW', hwc, hb, hl⟩ := h _ hx hX₁ hxv
  have hW : IsTestField Ω (spread σ d foot w) := ⟨hW'.1, hW'.2.1, hW'.2.2.trans hΩ'⟩
  have k3 := h3 _ w a hx hX hw hW hwc hb hl
  have k2 := h2 ρ (r2.trans hρ) w hw hW hwc
  have kη := (h7 ρ η hρ1 hη hH).1 hηv
  have kx := (h7 ρ _ hρ1 hx hX).1 hxv
  have kw := (h7 ρ w hρ1 hw hW).2 hwc
  set w' := curveOperator he u P B σ (normalField he u v σ d foot η)
  have hw' : IsTestField univ w' := by
    obtain ⟨h1, h2, -⟩ := isTestField_curveOperator (he := he) hn hσ.contMDiff hσ.contMDiff_form
      hσ.contMDiff_spinor (isTestField_normalField (he := he) (u := u) hn hv hH)
    exact ⟨h1, h2, subset_univ _⟩
  have k4 := h4 ρ w η w' (r4.trans hρ) hw hW hwc hη hH hηv hw' fun _ _ _ => rfl
  have kl := hl η w' hη hH hηv hw' fun _ _ _ => rfl
  rw [curveIntegral_inner_sub_sub hv hvl hv1 hσ hd hc hn hn1 hq' hx hX hη hw hW hw', hNs hx hX,
    hNs hη hH, ← mul_pow, ← mul_pow] at kl
  replace kl := abs_le_of_sq_le_sq kl (mul_nonneg (mul_nonneg hδ (hN0 _)) (hN0 η))
  rw [hNs hx hX, hNs hw hW, ← mul_pow] at hb
  have hKx := mul_nonneg hK (hN0 fun t y => β t y • η t y)
  have ka (i : Fin n) : |a i| ≤ K * N fun t y => β t y • η t y :=
    abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg (a i))
      (Finset.mem_univ i)).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hb)) hKx
  have kw' : N w ≤ K * N fun t y => β t y • η t y := le_of_sq_le_sq ((le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => sq_nonneg (a i))).trans hb) hKx
  -- the products with the solution
  set U := comode he u κ g ρ σ (spread σ d foot w)
  set M := mode v e κ g ρ σ (normalField he u v σ d foot η)
  obtain ⟨hA', hφ'⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hU := isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hW'
  have hM : IsCompactPath M := (isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.imQ_mul (isTestField_normalField (he := he) (u := u) hn hv hH)).isCompactPath
  have hVc := hV.isCompactPath
  have hL : IsCompactPath L := (hV.pathHessian (he := he) hu hu0 hA' hφ' 1).isCompactPath
  have hL' := (hU.pathHessian (he := he) hu hu0 hA' hφ' (-1)).isCompactPath
  have i1 := integral_inner_pathHessian (he := he) hu hu0 hA' hφ' ⟨hV.1, hV.2.1, subset_univ _⟩
    ⟨hU.1, hU.2.1, subset_univ _⟩ 1
  have i2 := hL'.abs_integral_inner_le he (hVc.sub hM)
  have i3 : ∫ p : ℝ × Y, ⟪L p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = _ :=
    (i1.trans (integral_congr_ae (.of_forall fun p => by
      rw [← inner_add_right, add_sub_cancel, real_inner_comm]))).trans
        (integral_add (hL'.integrable_inner he hM) (hL'.integrable_inner he (hVc.sub hM)))
  have i4 := hL.abs_integral_inner_le he hU.isCompactPath
  have i5 : |∫ p : ℝ × Y, ⟪L p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e (fun t y => f t y • L t y) * pathMean e U := by
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun p => ?_)))
      (IsCompactPath.abs_integral_inner_le he (hL.of_eq_zero (hf.smul hL.1) fun t y h => by
        rw [h, smul_zero]) hU.isCompactPath)
    by_cases hp : U p.1 p.2 = 0
    · simp only [hp, inner_zero_right]
    · simp only [hf1 p (hU.2.2 (subset_tsupport _ hp)), one_smul]
  -- the variation near the mode
  have hβV (t : ℝ) (y : Y) (z : SpinorPair) : ‖β t y • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hβ0 t y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hβ0 t y).2
  have hβM : IsCompactPath fun t y => β t y • M t y :=
    hM.of_eq_zero (hβ.continuous.smul hM.1) fun t y h => by rw [h, smul_zero]
  have hMx := (isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    (isTestField_normalField (he := he) (u := u) hn hv hX)).isCompactPath
  have j1 := ((hVc.sub hM).norm_le_add he hβM zero_le_one zero_le_one
    (h := fun t y => β t y • V t y) fun t y => by
      rw [one_mul, one_mul, show β t y • V t y = β t y • (V t y - M t y) + β t y • M t y by
        rw [← smul_add, sub_add_cancel]]
      exact (norm_add_le _ _).trans (add_le_add_left (hβV t y _) _)).1
  have j2 := (hβM.sub hMx).pathMean_add_le he hMx
  simp only [sub_add_cancel] at j2
  rw [one_mul, one_mul] at j1
  have j3 := (hVc.norm_le_add he (hVc.sub hM) zero_le_one zero_le_one (h := M) fun t y => by
    rw [one_mul, one_mul]
    exact (congrArg _ (sub_sub_self _ _).symm).trans_le (norm_sub_le _ _)).1
  rw [one_mul, one_mul] at j3
  have j4 := h6 ρ η hρ1 hη hH
  have j5 : N (fun t y => β t y • η t y) ≤ N η := by
    rw [← hN, ← hN]
    refine Real.sqrt_le_sqrt (curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
      (isCurveFunction_norm_sq hd hx hX) (isCurveFunction_norm_sq hd hη hH) fun t y _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hβ0 t y).1]
    exact pow_le_pow_left₀ (mul_nonneg (hβ0 t y).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hβ0 t y).2) 2
  have j6 : N (fun t y => β t y • η t y) ^ 2 ≤
      curveIntegral e σ foot fun t y => ⟪β t y • η t y, η t y⟫ := by
    rw [← hNs hx hX]
    refine curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hx hX)
      (hx.isCurveFunction_inner hd hX hη.1.continuous) fun t y _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (hβ0 t y).1, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (hβ0 t y).1 (hβ0 t y).2 two_ne_zero)
      (sq_nonneg _)
  have j7 := h8 η hη hH
  have j8 := pathMean_spread_le (e := e) (σ := σ) hd0 foot η
  have j9 (i : Fin n) := h5 ρ (q i) η V (r5.trans hρ) (hq i).1 (hq i).2.1 (hq i).2.2 hη hH hηv hV
  -- the estimates
  obtain ⟨ε, hε⟩ : ∃ ε, ρ * ε = pathMean e L + pathMean e V := ⟨_, mul_div_cancel₀ _ hρ0.ne'⟩
  have hv0 := pathMean_nonneg (e := e) V
  have hl0 := pathMean_nonneg (e := e) L
  have hr0 := pathMean_nonneg (e := e) fun t y => V t y - M t y
  have hm0 := curveMeanOne_nonneg (e := e) (σ := σ) hd0 foot η
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_right (by linarith) hρ0
  have hR' := hR.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (add_nonneg hl0 hv0))
  rw [← hε, mul_left_comm] at hR'
  rw [show ((K + 2) / s + δ + 1) * c / ρ * (pathMean e V + pathMean e L) =
    ((K + 2) / s + δ + 1) * (c * ε) by rw [add_comm (pathMean e V), ← hε]; field_simp]
  refine le_of_errors hs hK hδ hρ1 hε0 (hN0 _) (pathMean_nonneg _) hl0 hv0 hr0 hm0
    (fun i => hN0 (q i)) (by positivity) hC₄ hC₅ hC₆ hC₇ hc0 c3 c4 c5 c6 c7 (by linarith) hR' ?_ j5
    j6 kl ka kw' kw ?_ k4 i2 (i3 ▸ i4) (i3 ▸ i5) j9 kη j3 kx j4 j1 j2
  · have h9 : curveMeanOne e σ d foot η ≤ ρ * (|C₁| * ε) := by linarith [mul_nonneg hρ0.le hr0]
    have h10 := mul_le_mul_of_nonneg_left (j8.trans (mul_le_mul_of_nonneg_left h9 hd0.le)) hC₈
    linarith
  · rw [mul_assoc]
    exact k2.trans (mul_le_mul (le_abs_self _) k3 (curveMeanOne_nonneg hd0 foot w) (abs_nonneg _))

end SeibergWitten.VortexSurface
