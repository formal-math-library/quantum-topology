/-
Cut-offs of solutions of the adjoint equation along a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableWith

/-!
# The adjoint equation along a curve, with cut-offs

The formal adjoint of the Seiberg-Witten equations, linearised at thin vortices along a holomorphic
curve, is nearly the adjoint of the linearised equation of the curve. If the equation of the curve
can be solved on a part of it, then a variation is bounded on this part by the value of the adjoint
equation where the solutions have their support. There may be columns: modes along the curve with
unknown coefficients on the right. Then the equation of the curve has to be solved with given
products with their normal fields.

## Main result

* `SeibergWitten.VortexSurface.IsSolvableWith.exists_sqrt_le`: the bound.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A number whose square is nearly that of a multiple of another one. -/
private theorem abs_sub_le_of_abs_sq_sub_le {s E y z : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : |y ^ 2 - s ^ 2 * z ^ 2| ≤ E * z ^ 2) : |y - s * z| ≤ E / s * z := by
  rcases hz.eq_or_lt with rfl | hz
  · have h1 : y ^ 2 ≤ 0 := by simpa using h
    simp [pow_eq_zero_iff two_ne_zero |>.1 (h1.antisymm (sq_nonneg y))]
  · have h1 : |y - s * z| * (s * z) ≤ |y - s * z| * |y + s * z| :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by positivity)]; linarith) (abs_nonneg _)
    rw [← abs_mul, show (y - s * z) * (y + s * z) = y ^ 2 - s ^ 2 * z ^ 2 by ring] at h1
    refine le_of_mul_le_mul_right ((h1.trans h).trans_eq ?_) (mul_pos hs hz)
    field_simp

/-- The lengths of two vectors that differ in one component. -/
private theorem sqrt_sq_add_sq_le {a b c r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h : a ≤ b + r) : √(a ^ 2 + c ^ 2) ≤ √(b ^ 2 + c ^ 2) + r := by
  have h1 : b ≤ √(b ^ 2 + c ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg c])
  have h2 : √(b ^ 2 + c ^ 2) ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  linarith [pow_le_pow_left₀ ha h 2, mul_le_mul_of_nonneg_left h1 hr]

/-- The inequality of Cauchy and Schwarz for two components. -/
private theorem mul_add_mul_le {a b c d D M : ℝ} (hD : 0 ≤ D * M) (h : a ^ 2 + b ^ 2 ≤ D ^ 2)
    (hM : M ^ 2 = c ^ 2 + d ^ 2) : a * c + b * d ≤ D * M := by
  refine le_of_sq_le_sq ?_ hD
  rw [mul_pow, hM]
  linarith [sq_nonneg (a * d - b * c), mul_le_mul_of_nonneg_right h
    (add_nonneg (sq_nonneg c) (sq_nonneg d))]

/-- The size of a multiple of a solution of the adjoint equation in terms of the errors. -/
private theorem exists_le_of_cut_estimates {s C K δ : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) : ∃ C' ρ₀ : ℝ, ∀ {ρ A G H M N T X μ n m r x F S y c E : ℝ}, ρ₀ ≤ ρ → 0 ≤ A →
      0 ≤ G → 0 ≤ M → 0 ≤ N → G ≤ A → M ^ 2 = A ^ 2 + (c / s) ^ 2 → N ^ 2 = G ^ 2 + (c / s) ^ 2 →
      0 ≤ H → H ≤ K * N → N ^ 2 - δ * M * N ≤ X → 0 ≤ μ → 0 ≤ n → 0 ≤ m → 0 ≤ F → 0 ≤ S →
      0 ≤ x → 0 ≤ y → T ≤ F * μ → T ≤ S * μ → |μ ^ 2 - s ^ 2 * H ^ 2| ≤ C / ρ * H ^ 2 →
      |n ^ 2 - s ^ 2 * A ^ 2| ≤ C / ρ * A ^ 2 → |m ^ 2 - s ^ 2 * G ^ 2| ≤ C / ρ * G ^ 2 →
      ρ * |T - s ^ 2 * X| ≤ C * E * N → ρ * r ≤ C * E → n ≤ x + r → y ≤ r + C / ρ * A + m →
      x ≤ E → S ≤ C * E → √(y ^ 2 + c ^ 2) ≤ K * F + δ * √(x ^ 2 + c ^ 2) + C' / ρ * E := by
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 ≤ D ∧ D = 2 / s * (1 + C) := ⟨_, by positivity, rfl⟩
  refine ⟨C + C * D + C / s * D + δ * (C + C / s * D) + (C / s * C * K + C) / s,
    max 1 (2 * C / s ^ 2), ?_⟩
  intro ρ A G H M N T X μ n m r x F S y c E hρ hA hG hM0 hN0 hGA hM hN hH hHN hX hμ0 hn0 hm0 hF hS
    hx hy0 hTF hTS hμ hn hm hTX hr hnx hy hxE hSE
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ ∀ b, b / ρ = b * t :=
    ⟨ρ⁻¹, inv_pos.2 hρ0, inv_le_one_of_one_le₀ hρ1, fun b => div_eq_mul_inv b ρ⟩
  have htρ {a b : ℝ} (h : ρ * a ≤ b) : a ≤ b * t := by
    rw [← ht, le_div_iff₀ hρ0, mul_comm]
    exact h
  rw [ht] at hμ hn hm hy ⊢
  have h1 := le_of_abs_le (abs_sub_le_of_abs_sq_sub_le hs hμ0 hH hμ)
  have h2 := neg_le_of_abs_le (abs_sub_le_of_abs_sq_sub_le hs hn0 hA hn)
  have h3 := le_of_abs_le (abs_sub_le_of_abs_sq_sub_le hs hm0 hG hm)
  have h4 := htρ hr
  have h5 := neg_le_of_abs_le (htρ hTX)
  have hE : 0 ≤ E := hx.trans hxE
  rw [show C * t / s = C / s * t by ring] at h1 h2 h3
  have hct : C / s * t ≤ s / 2 := by
    have h6 := (le_max_right _ _).trans hρ
    rw [div_le_iff₀ (by positivity), mul_comm ρ, ← div_le_iff₀ hρ0, ht] at h6
    rw [← show C * t / s = C / s * t by ring, div_le_iff₀ hs]
    linarith
  set k := C / s
  have hk : 0 ≤ k := by positivity
  have hAE : A ≤ D * E := by
    have h6 : s / 2 * A ≤ x + C * E * t := by linarith [mul_le_mul_of_nonneg_right hct hA]
    have h7 : C * E * t ≤ C * E := mul_le_of_le_one_right (by positivity) ht1
    have h8 : A = 2 / s * (s / 2 * A) := by field_simp
    rw [h8, hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hkA : k * t * A ≤ k * t * (D * E) := by gcongr
  have hkG : k * t * G ≤ k * t * (D * E) := by
    gcongr
    exact hGA.trans hAE
  have hCA : C * t * A ≤ C * t * (D * E) := by gcongr
  have hsq {a b : ℝ} (hb : 0 ≤ b) (h : b ^ 2 = a ^ 2 + (c / s) ^ 2) :
      √((s * a) ^ 2 + c ^ 2) = s * b := by
    rw [show (s * a) ^ 2 + c ^ 2 = (s * b) ^ 2 by rw [mul_pow s b, h]; field_simp,
      Real.sqrt_sq (mul_nonneg hs.le hb)]
  have h6 : √(y ^ 2 + c ^ 2) ≤ s * N + (C + C * D + k * D) * t * E := by
    rw [← hsq hN0 hN]
    exact sqrt_sq_add_sq_le hy0 (by positivity) (by linarith)
  have h7 : s * M ≤ √(x ^ 2 + c ^ 2) + (C + k * D) * t * E := by
    rw [← hsq hM0 hM]
    exact sqrt_sq_add_sq_le (by positivity) (by positivity) (by linarith)
  have hT : T ≤ (F * s + S * (k * t)) * K * N := by
    have h8 : T ≤ min F S * μ := by
      rcases le_total F S with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have h9 : μ ≤ (s + k * t) * (K * N) := by
      have h10 : μ ≤ (s + k * t) * H := by linarith
      exact h10.trans (by gcongr)
    have h11 : min F S * (s + k * t) ≤ F * s + S * (k * t) := by
      rw [mul_add]
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    calc T ≤ min F S * ((s + k * t) * (K * N)) := h8.trans (by gcongr)
      _ = min F S * (s + k * t) * (K * N) := by ring
      _ ≤ (F * s + S * (k * t)) * (K * N) := by gcongr
      _ = _ := by ring
  have h8 : s ^ 2 * (N - δ * M) ≤ (F * s + C * E * (k * t)) * K + C * E * t := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h, zero_sub, mul_neg]
      exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    · refine le_of_mul_le_mul_right ?_ h
      have h9 := mul_le_mul_of_nonneg_left hX (sq_nonneg s)
      have h10 : (F * s + S * (k * t)) * K * N ≤ (F * s + C * E * (k * t)) * K * N := by gcongr
      linarith
  have h9 : s * (N - δ * M) ≤ K * F + (k * C * K + C) / s * t * E := by
    refine le_of_mul_le_mul_left ?_ hs
    have h10 : s * ((k * C * K + C) / s * t * E) = (k * C * K + C) * t * E := by field_simp
    rw [mul_add, h10]
    linarith
  linarith [mul_le_mul_of_nonneg_left h7 hδ]

/-- A bound for the products with the square of the radius. -/
private theorem sq_mul_exp_neg_le {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    y ^ 2 * Real.exp (-(b * y)) ≤ 2 / b * (2 / (b / 2)) * Real.exp (-(b / 2 / 2 * y)) := by
  calc _ = y * (y * Real.exp (-(b * y))) := by ring
    _ ≤ y * (2 / b * Real.exp (-(b / 2 * y))) :=
      mul_le_mul_of_nonneg_left (mul_exp_neg_le hb y) hy
    _ = 2 / b * (y * Real.exp (-(b / 2 * y))) := by ring
    _ ≤ 2 / b * (2 / (b / 2) * Real.exp (-(b / 2 / 2 * y))) :=
      mul_le_mul_of_nonneg_left (mul_exp_neg_le (half_pos hb) y) (by positivity)
    _ = _ := by ring

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

section Multiples

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hg : IsProfile κ g) (hκ : 0 < κ)

include hn hn1 hv hvl hv1 hσ hd hc hg hκ

omit [MeasurableSpace Y] [BorelSpace Y] hvl hg hκ in
/-- Multiples of a spinor near the curve are near the spinors with the multiples on the curve. -/
private theorem exists_norm_smul_spread_sub_le (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (β : ℝ → Y → ℝ) (x : ℝ → Y → ℍ[ℝ]),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => β p.1 p.2) →
      (∀ t y k, |pathDeriv e β t y (unit k)| ≤ K) → IsTestField Ω (spread σ d foot x) → ∀ t y,
        ‖β t y • spread σ d foot x t y - spread σ d foot (fun t y => β t y • x t y) t y‖ ≤
          C * ‖σ t y‖ * ‖spread σ d foot x t y‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K
  refine ⟨C, hC, fun β x hβ hK hX t y => ?_⟩
  have h1 : β t y • spread σ d foot x t y - spread σ d foot (fun t y => β t y • x t y) t y =
      (β t y - β (foot (t, y)).1 (foot (t, y)).2) • spread σ d foot x t y := by
    simp only [spread, sub_smul, smul_comm (tubeCutoff σ d t y)]
  rw [h1, norm_smul]
  rcases eq_or_ne (spread σ d foot x t y) 0 with h2 | h2
  · simp [h2]
  obtain ⟨-, hp1, -, hp3⟩ := hX.foot_mem hd (p := (t, y)) h2
  have h3 := h (fun t y => β t y • (1 : ℍ[ℝ])) (hβ.smul contMDiff_const) (fun t y k => ?_)
    (t, y) hp1 hp3
  · rw [← sub_smul, norm_smul, norm_one, mul_one] at h3
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  · have h4 := pathDeriv_comp (e := e) (g := fun a : ℝ => a • (1 : ℍ[ℝ]))
      (hβ.mdifferentiableAt (x := (t, y)) (by simp)) (by fun_prop) (unit k)
    have h5 : fderiv ℝ (fun a : ℝ => a • (1 : ℍ[ℝ])) (β t y) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight 1 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])).fderiv
    rw [h4, h5, ContinuousLinearMap.smulRight_apply, norm_smul, norm_one, mul_one]
    exact hK t y k

/-- Multiples of modes of the second type are nearly modes. -/
private theorem exists_pathMean_smul_comode_sub_le (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (β : ℝ → Y → ℝ) (x : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => β p.1 p.2) →
      (∀ t y k, |pathDeriv e β t y (unit k)| ≤ K) → IsTestField univ x →
      IsTestField Ω (spread σ d foot x) →
        pathMean e (fun t y => β t y • comode he u κ g ρ σ (spread σ d foot x) t y -
          comode he u κ g ρ σ (spread σ d foot fun t y => β t y • x t y) t y) ≤
            C / ρ * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) := by
  obtain ⟨b, C₁, hb, hC₁, h1⟩ := exists_norm_comode_sq_le hg hκ hn1 hσ
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_smul_spread_sub_le hn hn1 hv hv1 hσ hd hc K
  obtain ⟨C₃, hC₃, h3⟩ :=
    exists_integral_mul_exp_le hn hn1 hv hvl hv1 hσ hd hc (half_pos (half_pos hb))
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 ≤ D ∧ D = C₁ * C₂ ^ 2 * (2 / b * (2 / (b / 2))) :=
    ⟨_, by positivity, rfl⟩
  refine ⟨√(D * C₃), Real.sqrt_nonneg _, fun ρ β x hρ hβ hK hx hX => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h4 (p : ℝ × Y) : ‖β p.1 p.2 • comode he u κ g ρ σ (spread σ d foot x) p.1 p.2 -
      comode he u κ g ρ σ (spread σ d foot fun t y => β t y • x t y) p.1 p.2‖ ^ 2 ≤
        D * (‖spread σ d foot x p.1 p.2‖ ^ 2 *
          Real.exp (-(b / 2 / 2 * (ρ * ‖σ p.1 p.2‖)))) := by
    have h5 : β p.1 p.2 • comode he u κ g ρ σ (spread σ d foot x) p.1 p.2 -
        comode he u κ g ρ σ (spread σ d foot fun t y => β t y • x t y) p.1 p.2 =
          comode he u κ g ρ σ (fun t y => β t y • spread σ d foot x t y -
            spread σ d foot (fun t y => β t y • x t y) t y) p.1 p.2 := by
      rw [comode_sub]
      exact congrArg (· - _) ((isLinearMap_comode p.1 p.2).map_smul (β p.1 p.2) _).symm
    rw [h5]
    refine (h1 ρ _ p.1 p.2 hρ0.le).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h2 β x hβ hK hX p.1 p.2) 2) (by positivity)).trans ?_)
    have h6 := mul_le_mul_of_nonneg_left
      (sq_mul_exp_neg_le hb (mul_nonneg hρ0.le (norm_nonneg (σ p.1 p.2))))
      (show 0 ≤ C₁ * C₂ ^ 2 * ‖spread σ d foot x p.1 p.2‖ ^ 2 by positivity)
    rw [hD]
    linarith
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX
  have h5 : Integrable (fun p : ℝ × Y => ‖spread σ d foot x p.1 p.2‖ ^ 2 *
      Real.exp (-(b / 2 / 2 * (ρ * ‖σ p.1 p.2‖)))) (volume.prod (frameVolume e)) :=
    (hX.integrable_mul_norm_sq he (Real.continuous_exp.comp
      ((hσ.contMDiff.continuous.norm.const_mul ρ).const_mul (b / 2 / 2)).neg)).congr
        (.of_forall fun p => mul_comm _ _)
  refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hρ0.le)
    (Real.sqrt_nonneg _))
  rw [pathMean_sq, mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hD0 hC₃), Real.sq_sqrt hA]
  refine (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (h5.const_mul D)
    (.of_forall h4)).trans ?_
  rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ0 2)]
  linarith [mul_le_mul_of_nonneg_left (h3 ρ x hρ hx hX) hD0]

/-- Combinations of the modes for given normal fields. -/
private theorem exists_abs_integral_sum_unitMode_sub_le {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ IsTestField (closure Ω) (spread σ d foot (q i)) ∧
      ∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (c : Fin m → ℝ), 1 ≤ ρ →
      IsCompactPath (fun t y => ∑ i, c i • unitMode he u v κ g σ d foot (q i) ρ t y) ∧
      pathMean e (fun t y => ∑ i, c i • unitMode he u v κ g σ d foot (q i) ρ t y) ≤ C * ‖c‖ ∧
      ∀ η : ℝ → Y → ℍ[ℝ], IsTestField univ η → IsTestField Ω (spread σ d foot η) →
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
        ρ * |∫ p : ℝ × Y, ⟪∑ i, c i • unitMode he u v κ g σ d foot (q i) ρ p.1 p.2,
            mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) -
          √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
            ∑ i, c i * curveIntegral e σ foot fun t y => ⟪q i t y, η t y⟫| ≤
          C * ‖c‖ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  have hσ' := hσ.closure hn hn1 hv hv1
  obtain ⟨C₁, h1⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ' hd hc hg hκ
  obtain ⟨C₂, hC₂, h2⟩ :=
    exists_abs_integral_mode_mode_sub_le hn hn1 hv hvl hv1 hσ' hd hc hg hκ
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) = s ∧
      ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = s ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hc₀, rfl, (Real.sq_sqrt hc₀.le).symm⟩
  simp only [unitMode, hs1]
  simp only [hs2] at h1 h2
  have hI (i : Fin m) :=
    curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ' hd hc (hq i).1 (hq i).2.1
  obtain ⟨I, hI0, hI2⟩ : ∃ I : Fin m → ℝ, (∀ i, 0 ≤ I i) ∧ ∀ i,
      √(curveIntegral e σ foot fun t y => ‖q i t y‖ ^ 2) = I i :=
    ⟨_, fun i => Real.sqrt_nonneg _, fun i => rfl⟩
  have hI' := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hI0 i
  refine ⟨s⁻¹ * (√(s ^ 2 + |C₁|) + C₂) * ∑ i, I i, mul_nonneg (by positivity) hI',
    fun ρ c hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hQ {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField (closure Ω) (spread σ d foot w)) :=
    (isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField (he := he) (u := u) hn hv hw)).isCompactPath
  have hF (i : Fin m) : IsCompactPath fun t y =>
      c i • s⁻¹ • mode v e κ g ρ σ (normalField he u v σ d foot (q i)) t y :=
    (hQ (hq i).2.1).of_eq_zero (((hQ (hq i).2.1).1.const_smul s⁻¹).const_smul (c i))
      fun t y h => by rw [h, smul_zero, smul_zero]
  refine ⟨.sum Finset.univ fun i _ => hF i, ?_, fun η hη hηΩ hηv => ?_⟩
  · refine (IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => hF i).trans ?_
    have h3 (i : Fin m) : pathMean e (fun t y =>
        c i • s⁻¹ • mode v e κ g ρ σ (normalField he u v σ d foot (q i)) t y) ≤
          ‖c‖ * s⁻¹ * (√(s ^ 2 + |C₁|) * I i) := by
      refine ((hQ (hq i).2.1).pathMean_le_mul he (c := ‖c‖ * s⁻¹) (by positivity)
        fun t y => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_of_nonneg (inv_pos.2 hs).le]
        gcongr
        exact norm_le_pi_norm c i
      · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (hI0 i))
        have h4 := le_of_abs_le ((h1 ρ (q i) hρ (hq i).1 (hq i).2.1).1 (hq i).2.2)
        rw [mul_pow, Real.sq_sqrt (by positivity), ← hI2, Real.sq_sqrt (hI i), add_mul]
        have h5 : C₁ / ρ ≤ |C₁| :=
          (div_le_div_of_nonneg_right (le_abs_self C₁) hρ0.le).trans (div_le_self (abs_nonneg _) hρ)
        linarith [mul_le_mul_of_nonneg_right h5 (hI i)]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h4 : 0 ≤ s⁻¹ * C₂ * (∑ i, I i) * ‖c‖ := by positivity
    linarith
  · have hηΩ' : IsTestField (closure Ω) (spread σ d foot η) :=
      ⟨hηΩ.1, hηΩ.2.1, hηΩ.2.2.trans subset_closure⟩
    have hηc := hQ hηΩ'
    simp only [sum_inner]
    rw [integral_finsetSum _ fun i _ => (hF i).integrable_inner he hηc, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have h3 (i : Fin m) : ρ * |∫ p : ℝ × Y, ⟪c i • s⁻¹ •
        mode v e κ g ρ σ (normalField he u v σ d foot (q i)) p.1 p.2,
          mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫
            ∂(volume.prod (frameVolume e)) -
          s * (c i * curveIntegral e σ foot fun t y => ⟪q i t y, η t y⟫)| ≤
        s⁻¹ * C₂ * ‖c‖ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) * I i := by
      have h4 := h2 ρ (q i) η hρ (hq i).1 (hq i).2.1 (hq i).2.2 hη hηΩ' hηv
      simp only [real_inner_smul_left, integral_const_mul]
      rw [hI2, div_mul_eq_mul_div, le_div_iff₀' hρ0] at h4
      have h5 (a b : ℝ) : c i * (s⁻¹ * a) - s * (c i * b) = c i * s⁻¹ * (a - s ^ 2 * b) := by
        field_simp
      rw [h5, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs), mul_left_comm]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (inv_pos.2 hs).le) h4
        (by positivity) (by positivity)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hρ0.le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.mul_sum]
    have h4 : 0 ≤ s⁻¹ * √(s ^ 2 + |C₁|) * (∑ i, I i) * ‖c‖ *
      √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by positivity
    linarith

end Multiples

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g)
  (hκ : 0 < κ) (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)

include hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ

/-- **The adjoint estimate with columns** where the current is simple, without a cut-off in the
equation. -/
theorem IsSolvableWith.exists_sqrt_le {Ω₁ Ω' : Set (ℝ × Y)} (hΩ' : Ω' ⊆ Ω) {m : ℕ}
    {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, IsTestField univ (q i) ∧
      IsTestField (closure Ω) (spread σ d foot (q i)) ∧
      ∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) {K δ : ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (h : IsSolvableWith he u v σ P B d foot q Ω₁ Ω' K δ)
    {β f : ℝ → Y → ℝ}
    (hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => β p.1 p.2)
    (hβ0 : ∀ t y, β t y ∈ Icc (0 : ℝ) 1) (hβ1 : ∃ C, ∀ t y k, |pathDeriv e β t y (unit k)| ≤ C)
    (hβΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ tsupport (fun p : ℝ × Y => β p.1 p.2) → p ∈ Ω₁)
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) (hf1 : ∀ p ∈ Ω', f p.1 p.2 = 1) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ (U : ℝ → Y → SpinorPair) (c : Fin m → ℝ), IsTestField Ω U →
      let L := pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) U
      √(pathMean e (fun t y => β t y • U t y) ^ 2 + ∑ i, c i ^ 2) ≤
        K * pathMean e (fun t y => f t y •
          (L t y + ∑ i, c i • unitMode he u v κ g σ d foot (q i) ρ t y)) +
        δ * √(pathMean e U ^ 2 + ∑ i, c i ^ 2) + C / ρ * (pathMean e U + ‖c‖ + pathMean e L) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨M, hM⟩ := hβ1
  obtain ⟨C₁, ρ₁, h1⟩ :=
    exists_abs_integral_mode_sub_le hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ subset_rfl hΩ
  obtain ⟨C₂, h2⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₃, -, h3⟩ := exists_pathMean_smul_comode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ M
  obtain ⟨C₄, hC₄, h4⟩ :=
    exists_abs_integral_sum_unitMode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ hq
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ √(∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) = s ∧
      ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = s ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hc₀, rfl, (Real.sq_sqrt hc₀.le).symm⟩
  rw [hs1] at h4
  simp only [hs2] at h1 h2
  obtain ⟨C, a0, a1, a2, a3, a4⟩ : ∃ C, |C₁| * (K + 1 + δ) + C₄ * K ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧
      C₃ ≤ C ∧ 1 + C₄ ≤ C :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop C₁).and ((eventually_ge_atTop C₂).and
      ((eventually_ge_atTop C₃).and (eventually_ge_atTop _))))).exists
  obtain ⟨C', ρ', hfin⟩ := exists_le_of_cut_estimates (C := C) hs (by linarith) hK hδ
  obtain ⟨ρ₀, r1, r2, r3⟩ : ∃ ρ₀, 1 ≤ ρ₀ ∧ ρ₁ ≤ ρ₀ ∧ ρ' ≤ ρ₀ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₁).and (eventually_ge_atTop ρ'))).exists
  refine ⟨C', ρ₀, fun ρ hρ U c hU => ?_⟩
  intro L
  have hρ1 := r1.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨x, hx, hxΩ, hxc, hR, hI⟩ := h1 ρ U (r2.trans hρ) hU
  obtain ⟨hV, hVc, hVI⟩ := h4 ρ c hρ1
  obtain ⟨hb, hbΩ, hbΩ₁⟩ := isTestField_spread_smul hσ hd hβ hx hxΩ hβΩ
  have hbc : IsConormal he u v σ fun t y => β t y • x t y := fun t y h0 a b ha hb => by
    rw [real_inner_smul_left, hxc t y h0 a b ha hb, mul_zero]
  obtain ⟨η, w, hη, hηΩ', hηv, hw, hwη, hηK, hwb⟩ := h _ (fun i => c i / s) hb hbΩ₁ hbc
  have hηΩ : IsTestField Ω (spread σ d foot η) := ⟨hηΩ'.1, hηΩ'.2.1, hηΩ'.2.2.trans hΩ'⟩
  have hwΩ := isTestField_spread_of_curveOperator hu hu0 hv hv1 hσ hd hc hΩ hηΩ hw hwη
  have hT := hI η w hη hηΩ hηv hw hwη
  have hTV := hVI η hη hηΩ hηv
  have hμ := (h2 ρ η hρ1 hη hηΩ).1 hηv
  have hν := (h2 ρ x hρ1 hx hxΩ).2 hxc
  have hm := (h2 ρ _ hρ1 hb hbΩ).2 hbc
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hxΩ
  have hG := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hb hbΩ
  have hH := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hη hηΩ
  have hW := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hwΩ
  have hβ' (t : ℝ) (y : Y) : β t y ^ 2 ≤ β t y :=
    pow_le_of_le_one (hβ0 t y).1 (hβ0 t y).2 two_ne_zero
  have hGA : curveIntegral e σ foot (fun t y => ‖β t y • x t y‖ ^ 2) ≤
      curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2 :=
    curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hb hbΩ)
      (isCurveFunction_norm_sq hd hx hxΩ) fun t y _ => by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) ((hβ' t y).trans (hβ0 t y).2)
  have hGX : curveIntegral e σ foot (fun t y => ‖β t y • x t y‖ ^ 2) ≤
      curveIntegral e σ foot fun t y => ⟪β t y • x t y, x t y⟫ :=
    curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hb hbΩ)
      (hb.isCurveFunction_inner hd hbΩ hx.1.continuous) fun t y _ => by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        exact mul_le_mul_of_nonneg_right (hβ' t y) (sq_nonneg _)
  have hX := abs_curveIntegral_inner_sub_le hv hvl hv1 hσ hd hc hn hn1 hw hwΩ hb hbΩ hx hxΩ
  have hD := curveIntegral_norm_sub_smul_sq hn hn1 hv hvl hv1 hσ hd hc hw hwΩ hb hbΩ 1
  have hwG := abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc hw hwΩ hb hbΩ
  have hq := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hη hηΩ)
    (isCurveFunction_norm_sq hd hw hwΩ) 1 1 (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2)
      fun t y _ => by rw [one_mul, one_mul]
  -- the products
  obtain ⟨hA', hφ'⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hL : IsCompactPath L := (hU.pathHessian (he := he) hu hu0 hA' hφ' (-1)).isCompactPath
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Y → SpinorPair, ∀ t y,
    L t y + ∑ i, c i • unitMode he u v κ g σ d foot (q i) ρ t y = F t y := ⟨_, fun _ _ => rfl⟩
  have hFc : IsCompactPath F := by
    have h5 := hL.add hV
    simpa only [hF] using h5
  have hfF : IsCompactPath fun t y => f t y • F t y :=
    hFc.of_eq_zero (hf.smul hFc.1) fun t y h => by rw [h, smul_zero]
  have hmode := (isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    (isTestField_normalField (he := he) (u := u) hn hv hηΩ)).isCompactPath
  have hTF := (le_abs_self _).trans (hFc.abs_integral_inner_le he hmode)
  have hTf := (le_abs_self _).trans (hfF.abs_integral_inner_le he hmode)
  have hTT : ∫ p : ℝ × Y, ⟪f p.1 p.2 • F p.1 p.2,
      mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
        ∫ p : ℝ × Y, ⟪F p.1 p.2, mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) := by
    refine integral_congr_ae (.of_forall fun p => ?_)
    rcases eq_or_ne (spread σ d foot η p.1 p.2) 0 with h0 | h0
    · simp [mode, modeValue, normalField, normalVector, alphaPart, h0]
    · simp only [hf1 p (hηΩ'.2.2 (subset_tsupport _ h0)), one_smul]
  rw [hTT] at hTf
  have hTA := integral_add (hL.integrable_inner he hmode) (hV.integrable_inner he hmode)
  simp only [← inner_add_left, hF] at hTA
  have hSF := hL.pathMean_add_le he hV
  simp only [hF] at hSF ⊢
  -- the variation
  have hcx := (isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    hxΩ).isCompactPath
  have hcb := (isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    hbΩ).isCompactPath
  have hUc := hU.isCompactPath.sub hcx
  have hUn := (hU.isCompactPath.norm_le_add he hUc
    (h := comode he u κ g ρ σ (spread σ d foot x)) zero_le_one zero_le_one fun t y => by
      have h4 := norm_sub_le (U t y) (U t y - comode he u κ g ρ σ (spread σ d foot x) t y)
      rw [sub_sub_cancel] at h4
      linarith).1
  have hβU : IsCompactPath fun t y => β t y •
      (U t y - comode he u κ g ρ σ (spread σ d foot x) t y) :=
    hUc.of_eq_zero (hβ.continuous.smul hUc.1) fun t y h => by rw [h, smul_zero]
  have hβc : IsCompactPath fun t y => β t y • comode he u κ g ρ σ (spread σ d foot x) t y -
      comode he u κ g ρ σ (spread σ d foot fun t y => β t y • x t y) t y :=
    (hcx.of_eq_zero (hβ.continuous.smul hcx.1) fun t y h => by rw [h, smul_zero]).sub hcb
  have y1 := (hβU.add hβc).pathMean_add_le he hcb
  have y2 := hβU.pathMean_add_le he hβc
  have y3 := hUc.pathMean_le_mul he (f := fun t y => β t y •
    (U t y - comode he u κ g ρ σ (spread σ d foot x) t y)) zero_le_one fun t y => by
      rw [norm_smul, Real.norm_of_nonneg (hβ0 t y).1]
      exact mul_le_mul_of_nonneg_right (hβ0 t y).2 (norm_nonneg _)
  have y4 := h3 ρ β x hρ1 hβ hM hx hxΩ
  simp only [smul_sub, sub_add_sub_cancel, sub_add_cancel] at y1 y2 y3
  -- the estimates
  have hXc : (fun t y => ⟪w t y, x t y⟫) = fun t y => ⟪x t y, w t y⟫ := by
    simp only [real_inner_comm]
  simp only [one_smul, mul_one, one_pow, one_mul] at hD hq hUn y3
  rw [hD] at hwb
  rw [hXc, hD] at hX
  obtain ⟨A, hA0, hA2⟩ : ∃ A, 0 ≤ A ∧ curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) = A ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt hA).symm⟩
  obtain ⟨G, hG0, hG2⟩ : ∃ G, 0 ≤ G ∧
      curveIntegral e σ foot (fun t y => ‖β t y • x t y‖ ^ 2) = G ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt hG).symm⟩
  obtain ⟨H, hH0, hH2⟩ : ∃ H, 0 ≤ H ∧ curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) = H ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt hH).symm⟩
  obtain ⟨W, hW0, hW2⟩ : ∃ W, 0 ≤ W ∧ curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) = W ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt hW).symm⟩
  obtain ⟨b, hb0, hb2⟩ : ∃ b, 0 ≤ b ∧ ∑ i, c i ^ 2 = b ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (c i))).symm⟩
  have hbs : ∑ i, (c i / s) ^ 2 = (b / s) ^ 2 := by
    rw [div_pow, ← hb2, Finset.sum_div]
    simp only [div_pow]
  obtain ⟨N, hN0, hN2⟩ : ∃ N, 0 ≤ N ∧ N ^ 2 = G ^ 2 + (b / s) ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨M', hM'0, hM'2⟩ : ∃ M, 0 ≤ M ∧ M ^ 2 = A ^ 2 + (b / s) ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  rw [hq, hH2, hW2] at hT
  rw [hH2] at hμ
  rw [hH2, Real.sqrt_sq hH0] at hTV
  rw [hA2] at hν y4 hX
  rw [hG2] at hm hGX hwb hX hwG hηK
  rw [hG2, hA2] at hGA
  rw [hH2, hbs, ← hN2, ← mul_pow] at hηK
  rw [hbs, ← hN2, ← mul_pow, hW2] at hwb
  rw [hW2] at hX hwG
  rw [Real.sqrt_sq hA0] at hX y4
  rw [Real.sqrt_sq hW0, Real.sqrt_sq hG0] at hwG
  rw [hb2]
  have hGA' : G ≤ A := le_of_sq_le_sq hGA hA0
  have hGN : G ≤ N := le_of_sq_le_sq (by rw [hN2]; linarith [sq_nonneg (b / s)]) hN0
  have hHN : H ≤ K * N := le_of_sq_le_sq hηK (by positivity)
  obtain ⟨J, hJ⟩ : ∃ J : Fin m → ℝ, ∀ i,
    curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = J i := ⟨_, fun _ => rfl⟩
  simp only [hJ] at hwb hTV
  have hwG' := le_of_abs_le hwG
  have hJ0 : 0 ≤ ∑ i, (J i - c i / s) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hWN : W ≤ (1 + δ) * N := by
    have h5 : (W - G) ^ 2 ≤ (δ * N) ^ 2 := by linarith
    linarith [le_of_abs_le (abs_le_of_sq_le_sq h5 (by positivity))]
  have hHW : √(H ^ 2 + W ^ 2) ≤ (K + 1 + δ) * N :=
    (Real.sqrt_le_iff.2 ⟨add_nonneg hH0 hW0, by linarith [mul_nonneg hH0 hW0]⟩).trans (by linarith)
  have hX' : N ^ 2 - δ * M' * N ≤ curveIntegral e σ foot (fun t y => ⟪x t y, w t y⟫) +
      ∑ i, c i / s * J i := by
    have h5 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => J i - c i / s)
      fun i => -(c i / s)
    simp only [neg_sq, hbs, Real.sqrt_sq (show 0 ≤ b / s by positivity), sub_mul, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_comm (J _), ← sq] at h5
    have h6 := mul_add_mul_le (a := √(W ^ 2 - 2 *
      (curveIntegral e σ foot fun t y => ⟪w t y, β t y • x t y⟫) + G ^ 2))
        (b := √(∑ i, (J i - c i / s) ^ 2)) (D := δ * N) (by positivity) (by
          rw [Real.sq_sqrt hJ0, Real.sq_sqrt (by linarith [sq_nonneg (W - G)])]
          exact hwb) hM'2
    linarith [neg_le_of_abs_le hX]
  have hC {a : ℝ} (ha : a ≤ C) : a / ρ ≤ C / ρ := div_le_div_of_nonneg_right ha hρ0.le
  have hU0 := pathMean_nonneg (e := e) U
  have hL0 := pathMean_nonneg (e := e) L
  have hTX : ρ * |∫ p : ℝ × Y, ⟪F p.1 p.2,
      mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫ ∂(volume.prod (frameVolume e)) -
        s ^ 2 * (curveIntegral e σ foot (fun t y => ⟪x t y, w t y⟫) + ∑ i, c i / s * J i)| ≤
      C * (pathMean e U + ‖c‖ + pathMean e L) * N := by
    have h5 (a : ℝ) : s ^ 2 * (a + ∑ i, c i / s * J i) = s ^ 2 * a + s * ∑ i, c i * J i := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hTA, h5, add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ0.le).trans ?_
    rw [mul_add]
    refine (add_le_add hT hTV).trans ?_
    have h6 : C₁ * (pathMean e U + pathMean e L) * √(H ^ 2 + W ^ 2) ≤
        |C₁| * (pathMean e U + ‖c‖ + pathMean e L) * ((K + 1 + δ) * N) := by
      gcongr
      · exact le_abs_self C₁
      · linarith [norm_nonneg c]
    have h7 : C₄ * ‖c‖ * H ≤ C₄ * (pathMean e U + ‖c‖ + pathMean e L) * (K * N) := by
      gcongr
      linarith
    have h8 := mul_le_mul_of_nonneg_right a0
      (show 0 ≤ (pathMean e U + ‖c‖ + pathMean e L) * N by positivity)
    linarith
  refine hfin (r3.trans hρ) hA0 hG0 hM'0 hN0 hGA' hM'2 hN2 hH0 hHN hX' (pathMean_nonneg _)
    (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _)
    (pathMean_nonneg _) (pathMean_nonneg _) hTf hTF
    (hμ.trans (mul_le_mul_of_nonneg_right (hC a2) (sq_nonneg _)))
    (hν.trans (mul_le_mul_of_nonneg_right (hC a2) (sq_nonneg _)))
    (hm.trans (mul_le_mul_of_nonneg_right (hC a2) (sq_nonneg _))) hTX ?_ hUn ?_ ?_ ?_
  · refine hR.trans ((mul_le_mul_of_nonneg_right a1 (add_nonneg hU0 hL0)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg c]) (by linarith)
  · linarith [mul_le_mul_of_nonneg_right (hC a3) hA0]
  · linarith [norm_nonneg c]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right a4 (by positivity))
    linarith [mul_nonneg hC₄ (add_nonneg hU0 hL0), norm_nonneg c]

end SeibergWitten.VortexSurface
