/-
The formal adjoint of the linearised Seiberg-Witten equations along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveModes
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeProduct
import Canon.Lemmas.SeibergWitten.VortexSurface.NearComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinTubes

/-!
# The adjoint equation along a curve

The formal adjoint of the Seiberg-Witten equations, linearised at thin vortices along a holomorphic
curve, is nearly the adjoint of the linearised equation of the curve. So it is injective, with a
uniform bound, if the equation of the curve can be solved.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_integral_mode_sub_le`: products with modes of the first
  type.
* `SeibergWitten.VortexSurface.IsSolvable.exists_pathMean_le`: the bound.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A number whose multiple is nearly the square of a small one. -/
private theorem sqrt_le_of_abs_sub_le {A C c n M ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (h : 2 * C / c ≤ ρ) (hA : 0 ≤ A) (h1 : |n ^ 2 - c * A| ≤ C / ρ * A) (hn0 : 0 ≤ n) (hn : n ≤ M) :
    √A ≤ √(2 / c) * M := by
  have h2 : C / ρ ≤ c / 2 := by
    rw [div_le_iff₀ hc] at h
    rw [div_le_div_iff₀ hρ two_pos]
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hA
  have h4 := pow_le_pow_left₀ hn0 hn 2
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (hn0.trans hn), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith [(abs_le.1 h1).1]

/-- The estimate of products with modes in terms of the errors. -/
private theorem mul_abs_sub_le {C ρ I J X c S r z e₁ c' E a b h m q N : ℝ} (hC : 0 ≤ C) (hρ : 1 ≤ ρ)
    (hS : 0 ≤ S) (hSN : S ≤ N) (hr0 : 0 ≤ r) (hr : ρ * r ≤ C * N) (ha : a ≤ C * N)
    (hb0 : 0 ≤ b) (hb : b ≤ q) (hh0 : 0 ≤ h) (hh : h ≤ q) (hm0 : 0 ≤ m) (hm : m ≤ C * (h + b))
    (hz : z ≤ C / ρ * h) (he : e₁ ≤ C * m) (hc : c' ≤ C * b) (hE : E ≤ C / ρ * (C * a) * m)
    (hJ : |J - c * X| ≤ C / ρ * (a * b)) (hI : |I - J| ≤ S * z + r * (e₁ + c') + E) :
    ρ * |I - c * X| ≤ (C + 2 * C ^ 2 + 2 * C ^ 3 + 2 * C ^ 4) * N * q := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hN : 0 ≤ N := hS.trans hSN
  have hq : 0 ≤ q := hb0.trans hb
  have hCN : 0 ≤ C * N := by positivity
  have hm' : m ≤ 2 * C * q := hm.trans (by nlinarith)
  have h1 : ρ * |I - c * X| ≤ ρ * (S * z) + ρ * r * (e₁ + c') + ρ * E + ρ * (C / ρ * (a * b)) := by
    have h2 := mul_le_mul_of_nonneg_left (abs_sub_le I J (c * X)) hρ0.le
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hI hJ) hρ0.le
    linarith
  have h2 : ρ * (S * z) ≤ N * (C * q) := calc
    ρ * (S * z) ≤ ρ * (S * (C / ρ * h)) := by gcongr
    _ = S * (C * h) := by field_simp
    _ ≤ N * (C * q) := by gcongr
  have h3 : ρ * r * (e₁ + c') ≤ C * N * (C * (2 * C * q) + C * q) :=
    (mul_le_mul_of_nonneg_left (add_le_add (he.trans (mul_le_mul_of_nonneg_left hm' hC))
      (hc.trans (mul_le_mul_of_nonneg_left hb hC))) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hr (by positivity))
  have h4 : ρ * E ≤ C * (C * (C * N)) * (2 * C * q) := calc
    ρ * E ≤ ρ * (C / ρ * (C * a) * m) := by gcongr
    _ = C * (C * a) * m := by field_simp
    _ ≤ C * (C * (C * N)) * (2 * C * q) := by gcongr
  have h5 : ρ * (C / ρ * (a * b)) ≤ C * (C * N * q) := calc
    ρ * (C / ρ * (a * b)) = C * (a * b) := by field_simp
    _ ≤ C * (C * N * q) := by gcongr
  linarith

/-- A number whose square is nearly that of another one. -/
private theorem le_of_abs_sq_sub_le {s δ y z : ℝ} (hs : 0 < s) (hδ : δ ≤ s ^ 2 / 100) (hz : 0 ≤ z)
    (h : |y ^ 2 - s ^ 2 * z ^ 2| ≤ δ * z ^ 2) :
    99 / 100 * (s * z) ^ 2 ≤ y ^ 2 ∧ y ≤ 101 / 100 * (s * z) := by
  have h1 := mul_le_mul_of_nonneg_right hδ (sq_nonneg z)
  have h2 := abs_le.1 h
  have h3 : 0 ≤ s ^ 2 * z ^ 2 := by positivity
  have h4 := mul_pow s z 2
  refine ⟨by linarith, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow (101 / 100), h4]
  linarith

/-- Two vectors whose difference is a quarter of the first one, in terms of their product. -/
private theorem le_of_sq_sub_le {a b X : ℝ} (ha : 0 ≤ a) (hX : X ≤ a * b)
    (h : b ^ 2 - 2 * X + a ^ 2 ≤ (1 / 4) ^ 2 * a ^ 2) : 3 / 4 * a ^ 2 ≤ X ∧ b ≤ 5 / 4 * a := by
  have h1 : (b - a) ^ 2 ≤ (a / 4) ^ 2 := by linarith
  obtain ⟨h2, h3⟩ := abs_le.1 (abs_le_of_sq_le_sq h1 (by positivity))
  have h4 : (3 / 4 * a) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact ⟨by linarith, by linarith⟩

/-- The size of a solution of the adjoint equation in terms of the errors. -/
private theorem le_of_adjoint_estimates {s C K ρ a h S T X μ n q r x : ℝ} (hs : 0 < s)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : 0 < ρ) (ha : 0 ≤ a) (hh0 : 0 ≤ h) (hh : h ≤ K * a) (hS : 0 ≤ S)
    (h1 : C ≤ s ^ 2 / 100 * ρ) (h2 : C * (1 + 2 * (K + 5 / 4) / s) ≤ ρ / 20)
    (hμ : |μ ^ 2 - s ^ 2 * h ^ 2| ≤ C / ρ * h ^ 2) (hn : |n ^ 2 - s ^ 2 * a ^ 2| ≤ C / ρ * a ^ 2)
    (hX : 3 / 4 * a ^ 2 ≤ X) (hT : T ≤ S * μ)
    (hTX : ρ * |T - s ^ 2 * X| ≤ C * (x + S) * q) (hq : q ≤ (K + 5 / 4) * a)
    (hr : ρ * r ≤ C * (x + S)) (hx : x ≤ n + r) : x ≤ 2 * (K + 1) * S := by
  have e1 : C / ρ ≤ s ^ 2 / 100 := (div_le_iff₀ hρ).2 h1
  have k1 := (le_of_abs_sq_sub_le hs e1 hh0 hμ).2
  have k2 := (le_of_abs_sq_sub_le hs e1 ha hn).2
  rcases le_or_gt (x + S) 0 with hN | hN
  · exact (by linarith : x ≤ 0).trans (by positivity)
  set D := C / ρ
  have hD0 : 0 ≤ D := by positivity
  have k3 : |T - s ^ 2 * X| ≤ D * (x + S) * ((K + 5 / 4) * a) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
    exact hTX.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have k4 : r ≤ D * (x + S) := by
    rwa [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
  have k5 : D * (1 + 2 * (K + 5 / 4) / s) ≤ 1 / 20 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
    linarith
  have k6 : T ≤ S * (101 / 100 * (s * (K * a))) := hT.trans (mul_le_mul_of_nonneg_left
    (k1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hs.le) (by norm_num))) hS)
  have k7 : 3 / 4 * (s * a) ≤ 101 / 100 * (S * K) + D * (x + S) * ((K + 5 / 4) / s) := by
    rcases ha.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ (mul_pos hs h0)
      have k8 := mul_le_mul_of_nonneg_left hX (sq_nonneg s)
      have k9 : D * (x + S) * ((K + 5 / 4) / s) * (s * a) = D * (x + S) * ((K + 5 / 4) * a) := by
        field_simp
      rw [add_mul, k9]
      linarith [neg_abs_le (T - s ^ 2 * X)]
  have k8 := mul_le_mul_of_nonneg_right k5 hN.le
  have k9 : 0 ≤ D * (x + S) * ((K + 5 / 4) / s) := by positivity
  have k10 : D * (1 + 2 * (K + 5 / 4) / s) * (x + S) =
    D * (x + S) + 2 * (D * (x + S) * ((K + 5 / 4) / s)) := by ring
  have k11 := mul_nonneg hS hK
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Corrections of order zero of the modes are small. -/
private theorem exists_pathMean_apply_normalField_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
      (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (K : ℝ) {c : ℝ} (hc0 : 0 < c) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (Z : ℝ → Y → ℍ[ℝ] →L[ℝ] SpinorPair) (η : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      (∀ t y, (t, y) ∈ Ω → ‖Z t y‖ ≤ K * Real.exp (-(c * ρ * ‖σ t y‖))) → IsTestField univ η →
      IsTestField Ω (spread σ d foot η) →
        pathMean e (fun t y => Z t y (normalField he u v σ d foot η t y)) ≤
          C / ρ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  obtain ⟨C, hC, h1⟩ := exists_integral_mul_exp_le hn hn1 hv hvl hv1 hσ hd hc
    (mul_pos two_pos hc0)
  refine ⟨|K| * √C, by positivity, fun ρ Z η hρ hZ hη hη' => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨K', -, h2⟩ := exists_abs_integral_spread_sub_le hn hn1 hv hvl hv1 hσ hd hc
  have hA := (h2 η hη hη').1
  have h3 := h1 ρ η hρ hη hη'
  have h4 (p : ℝ × Y) : ‖Z p.1 p.2 (normalField he u v σ d foot η p.1 p.2)‖ ^ 2 ≤ K ^ 2 *
      (‖spread σ d foot η p.1 p.2‖ ^ 2 * Real.exp (-(2 * c * (ρ * ‖σ p.1 p.2‖)))) := by
    rcases eq_or_ne (spread σ d foot η p.1 p.2) 0 with h0 | h0
    · simp [normalField, h0, alphaPart]
    · have h5 := hZ p.1 p.2 (hη'.foot_mem hd h0).1
      have h6 := norm_sq_eq (φ := spread σ d foot η p.1 p.2) (hv1 p.1 p.2) (hn1 p.2)
      have h7 : Real.exp (-(2 * c * (ρ * ‖σ p.1 p.2‖))) =
          Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
      refine (pow_le_pow_left₀ (norm_nonneg _) ((Z p.1 p.2).le_of_opNorm_le h5 _) 2).trans ?_
      rw [h7, mul_pow, mul_pow, mul_assoc, mul_comm (‖spread σ d foot η p.1 p.2‖ ^ 2)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg K)
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h6.symm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [pathMean_sq, mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt hC, Real.sq_sqrt hA]
  refine (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) ?_ (.of_forall h4)).trans ?_
  · exact ((hη'.integrable_mul_norm_sq he (Real.continuous_exp.comp
      ((hσ.contMDiff.continuous.norm.const_mul ρ).const_mul (2 * c)).neg)).congr
        (.of_forall fun p => mul_comm _ _)).const_mul _
  · rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ0 2)]
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg K)]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Products of values of the adjoint equation at `U` with a field `m`, in terms of fields near `U`
and near the value of the equation at `m + z`. -/
private theorem abs_integral_sub_le {A φ : ℝ → Y → ℍ[ℝ]} {U m z c c' : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hU : IsTestField univ U) (hm : IsTestField univ m)
    (hz : IsCompactPath z) (hM : IsTestField univ fun t y => m t y + z t y)
    (hc : IsCompactPath c) (hc' : IsCompactPath c') :
    |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) A φ U p.1 p.2, m p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, ⟪c p.1 p.2, c' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e (pathHessian he u (-1) A φ U) * pathMean e z +
        pathMean e (fun t y => U t y - c t y) * (pathMean e (fun t y =>
          pathHessian he u 1 A φ (fun t y => m t y + z t y) t y - c' t y) + pathMean e c') +
        |∫ p : ℝ × Y, ⟪c p.1 p.2, pathHessian he u 1 A φ (fun t y => m t y + z t y) p.1 p.2 -
          c' p.1 p.2⟫ ∂(volume.prod (frameVolume e))| := by
  have hV := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).isCompactPath
  have hL := (hM.pathHessian (he := he) hu hu0 hA hφ 1).isCompactPath
  have h1 := integral_inner_pathHessian (he := he) hu hu0 hA hφ hU hM (-1)
  simp only [neg_neg] at h1
  have h2 := hV.abs_integral_inner_le he hz
  have h3 := (hU.isCompactPath.sub hc).abs_integral_inner_le he hL
  have h4 := (hL.sub hc').pathMean_add_le he hc'
  simp only [sub_add_cancel] at h4
  generalize pathHessian he u 1 A φ (fun t y => m t y + z t y) = L at *
  generalize pathHessian he u (-1) A φ U = V at *
  have i1 := hV.integrable_inner he hm.isCompactPath
  have i2 := hV.integrable_inner he hz
  have i3 := (hU.isCompactPath.sub hc).integrable_inner he hL
  have i4 := hc.integrable_inner he (hL.sub hc')
  have i5 := hc.integrable_inner he hc'
  have e1 : ∫ p : ℝ × Y, ⟪V p.1 p.2, m p.1 p.2 + z p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪V p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        ∫ p : ℝ × Y, ⟪V p.1 p.2, z p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    simp only [inner_add_right]
    exact integral_add i1 i2
  have e2 : ∫ p : ℝ × Y, ⟪U p.1 p.2, L p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
      (∫ p : ℝ × Y, ⟪U p.1 p.2 - c p.1 p.2, L p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        (∫ p : ℝ × Y, ⟪c p.1 p.2, L p.1 p.2 - c' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
          ∫ p : ℝ × Y, ⟪c p.1 p.2, c' p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    have i6 : Integrable (fun p : ℝ × Y => ⟪U p.1 p.2 - c p.1 p.2, L p.1 p.2⟫ +
      ⟪c p.1 p.2, L p.1 p.2 - c' p.1 p.2⟫) (volume.prod (frameVolume e)) := i3.add i4
    rw [← integral_add i3 i4, ← integral_add i6 i5]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [e1, e2] at h1
  replace h3 := h3.trans (mul_le_mul_of_nonneg_left h4 (pathMean_nonneg _))
  rw [abs_le] at h2 h3 ⊢
  have h5 := le_abs_self (∫ p : ℝ × Y, ⟪c p.1 p.2, L p.1 p.2 - c' p.1 p.2⟫
    ∂(volume.prod (frameVolume e)))
  have h6 := neg_abs_le (∫ p : ℝ × Y, ⟪c p.1 p.2, L p.1 p.2 - c' p.1 p.2⟫
    ∂(volume.prod (frameVolume e)))
  constructor <;> linarith

variable (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hg : IsProfile κ g) (hκ : 0 < κ)

include hv hvl hv1 hσ hd hc hΩ hg hκ

/-- **Products with the modes of the first type**: near a curve the adjoint equation at `U` is that
of the curve, at the spinor `x` whose mode of the second type is near `U`. -/
theorem exists_abs_integral_mode_sub_le {Ω' : Set (ℝ × Y)} (hΩ' : Ω' ⊆ Ω) (hΩ'' : ∀ p q : ℝ × Y,
      ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω' → q ∈ Ω') :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → IsTestField Ω' U →
      let V := pathHessian he u (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) U
      let N := pathMean e U + pathMean e V
      ∃ x : ℝ → Y → ℍ[ℝ], IsTestField Set.univ x ∧ IsTestField Ω' (spread σ d foot x) ∧
        IsConormal he u v σ x ∧
        ρ * pathMean e (fun t y => U t y - comode he u κ g ρ σ (spread σ d foot x) t y) ≤ C * N ∧
        ∀ η w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η → IsTestField Ω (spread σ d foot η) →
          (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField Set.univ w →
          (∀ t y, σ t y = 0 →
            w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
          ρ * |∫ p : ℝ × Y, ⟪V p.1 p.2,
                mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2⟫
                ∂(volume.prod (frameVolume e)) -
              (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2) *
                curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
            C * N * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hσ' : IsNormalSection he u v Ω' σ P B := { hσ with
    exists_pathDirac_le := hσ.exists_pathDirac_le.imp fun C hC t y hy => hC t y (hΩ' hy)
    exists_normalVector_le := hσ.exists_normalVector_le.imp fun C hC t y hy => hC t y (hΩ' hy) }
  obtain ⟨C₁, ρ₁, h1⟩ := exists_norm_sub_comode_le hu hu0 hv hvl hv1 hσ' hd hc hΩ'' hg hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_integral_comode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₃, c₃, ρ₃, hc₃, h3⟩ := exists_pathHessian_mode hg hκ hu hu0 hv hvl hv1 hσ hd hΩ hc
  obtain ⟨C₄, h4⟩ := exists_curveMeanOne_le hn hn1 hv hvl hv1 hσ hd hΩ hc
  obtain ⟨C₅, hC₅, h5⟩ := exists_curveMean_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨C₆, hC₆, h6⟩ := exists_pathMean_apply_normalField_le hn hn1 hv hvl hv1 hσ hd hc C₃ hc₃
  obtain ⟨C₇, h7⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨ρ₈, h8⟩ := exists_pathMean_mode_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  set c₀ := ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ ({0, C₁, C₂, C₃, |C₄| * C₅, C₅, C₆, √(2 * c₀),
    √(2 / c₀) * (1 + |C₁|)} : Finset ℝ), x ≤ C := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hC
  obtain ⟨hC0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hC
  obtain ⟨ρ₀, r1, r2, r3, r4, r5⟩ : ∃ ρ₀, 1 ≤ ρ₀ ∧ ρ₁ ≤ ρ₀ ∧ ρ₃ ≤ ρ₀ ∧ ρ₈ ≤ ρ₀ ∧
      2 * C₇ / c₀ ≤ ρ₀ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₁).and ((eventually_ge_atTop ρ₃).and
      ((eventually_ge_atTop ρ₈).and (eventually_ge_atTop (2 * C₇ / c₀)))))).exists
  refine ⟨C + (C + 2 * C ^ 2 + 2 * C ^ 3 + 2 * C ^ 4), ρ₀, fun ρ U hρ hU => ?_⟩
  have hρ1 := r1.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  intro V N
  obtain ⟨x, hx, hxΩ', hxc, hR⟩ := h1 ρ (r2.trans hρ) U hU
  have hxΩ : IsTestField Ω (spread σ d foot x) := ⟨hxΩ'.1, hxΩ'.2.1, hxΩ'.2.2.trans hΩ'⟩
  have hcx := isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hxΩ
  have hS : 0 ≤ pathMean e V := pathMean_nonneg _
  have hU0 : 0 ≤ pathMean e U := pathMean_nonneg _
  have hN0 : 0 ≤ N := add_nonneg hU0 hS
  have hr0 := pathMean_nonneg (e := e) fun t y => U t y -
    comode he u κ g ρ σ (spread σ d foot x) t y
  rw [add_comm] at hR
  have hr := hR.trans (mul_le_mul_of_nonneg_right a1 hN0)
  -- the spinor on the curve
  have hcxn : pathMean e (comode he u κ g ρ σ (spread σ d foot x)) ≤ (1 + |C₁|) * N := by
    have h9 := hU.isCompactPath.norm_le_add he (hU.isCompactPath.sub hcx.isCompactPath)
      (h := comode he u κ g ρ σ (spread σ d foot x)) zero_le_one zero_le_one fun t y => by
        have h10 := norm_sub_le (U t y) (U t y - comode he u κ g ρ σ (spread σ d foot x) t y)
        rw [sub_sub_cancel] at h10
        linarith
    have h10 := (le_mul_of_one_le_left hr0 hρ1).trans (hR.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) hN0))
    linarith [h9.1, show N = pathMean e U + pathMean e V from rfl]
  have hxn := (sqrt_le_of_abs_sub_le hc₀ hρ0 (r5.trans hρ)
    (curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hxΩ) ((h7 ρ x hρ1 hx hxΩ).2 hxc)
      (pathMean_nonneg _) hcxn)
  rw [← mul_assoc] at hxn
  replace hxn := hxn.trans (mul_le_mul_of_nonneg_right a8 hN0)
  refine ⟨x, hx, hxΩ', hxc, hr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by positivity)) hN0), fun η w hη hηΩ hηv hw hwη => ?_⟩
  have hNη := isTestField_normalField (he := he) (u := u) hn hv hηΩ
  have hwΩ : IsTestField Ω (spread σ d foot w) := by
    refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc hNη hw.1 fun p h0 hp => ?_
    rw [hwη p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
      (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := h3 ρ (r3.trans hρ)
  obtain ⟨hwc, hE, hE'⟩ := hZ2 η w hη hηΩ hηv hw hwη
  have hΩu {f : ℝ → Y → SpinorPair} (hf : IsTestField Ω f) : IsTestField univ f :=
    ⟨hf.1, hf.2.1, subset_univ _⟩
  have hmode := isTestField_mode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hNη
  have hZN : IsTestField Ω fun t y => Z t y (normalField he u v σ d foot η t y) :=
    hNη.bilin (ContinuousLinearMap.apply ℝ SpinorPair) hZ
  have hM : IsTestField Ω fun s z => mode v e κ g ρ σ (normalField he u v σ d foot η) s z +
      Z s z (normalField he u v σ d foot η s z) :=
    hNη.of_eq_zero (hmode.1.add hZN.1) fun t y h => by
      rw [h, map_zero, add_zero]
      simp [mode, modeValue, normalVector, h]
  obtain ⟨hA', hφ'⟩ := contMDiff_vortexForm_vortexSpinor hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hcw := isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hwΩ
  have key := abs_integral_sub_le (he := he) hu hu0 hA' hφ' ⟨hU.1, hU.2.1, subset_univ _⟩
    (hΩu hmode) hZN.isCompactPath (hΩu hM) hcx.isCompactPath hcw.isCompactPath
  have hη0 := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hη hηΩ
  have hw0 := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hwΩ
  have hq := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hη hηΩ)
    (isCurveFunction_norm_sq hd hw hwΩ) 1 1 (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2)
      fun t y _ => by rw [one_mul, one_mul]
  rw [one_mul, one_mul] at hq
  rw [hq]
  have hm0 := curveMeanOne_nonneg (e := e) (σ := σ) hd.pos foot η
  refine (mul_abs_sub_le hC0 hρ1 hS (le_add_of_nonneg_left hU0) hr0 hr hxn (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left hη0)) (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right hw0)) hm0 ?_ ?_ ?_ ?_ ?_ ?_ key).trans ?_
  · have k1 := h4 η w hη hηΩ hηv hw hwη
    have k2 := h5 w hw hwΩ
    have k3 := h5 η hη hηΩ
    have k4 : 0 ≤ curveMean e σ d foot w + curveMean e σ d foot η :=
      add_nonneg (div_nonneg (pathMean_nonneg _) hd.pos.le)
        (div_nonneg (pathMean_nonneg _) hd.pos.le)
    refine k1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₄) k4).trans
      ((mul_le_mul_of_nonneg_left (add_le_add k2 k3) (abs_nonneg C₄)).trans ?_))
    rw [← mul_add, ← mul_assoc, add_comm (√_)]
    exact mul_le_mul_of_nonneg_right a4 (by positivity)
  · exact (h6 ρ Z η hρ1 hZ1 hη hηΩ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right a6 hρ0.le) (Real.sqrt_nonneg _))
  · exact hE.trans (mul_le_mul_of_nonneg_right a3 hm0)
  · exact ((h8 ρ w (r4.trans hρ) hw hwΩ).2 hwc).trans
      (mul_le_mul_of_nonneg_right a7 (Real.sqrt_nonneg _))
  · refine (hE' x hx hxΩ).trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right a3 hρ0.le) ((h5 x hx hxΩ).trans (mul_le_mul_of_nonneg_right a5
        (Real.sqrt_nonneg _))) (div_nonneg (pathMean_nonneg _) hd.pos.le) (by positivity)) hm0)
  · exact (h2 ρ x w hρ1 hx hxΩ hxc hw hwΩ hwc).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right a2 hρ0.le) (by positivity))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) hN0)
      (Real.sqrt_nonneg _)

/-- **The adjoint estimate where the current is simple.** -/
theorem IsSolvable.exists_pathMean_le {Ω' : Set (ℝ × Y)} (hΩ' : Ω' ⊆ Ω) (hΩ'' : ∀ p q : ℝ × Y,
      ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω' → q ∈ Ω') {K : ℝ} (hK : 0 ≤ K)
    (h : IsSolvable he u v σ P B d foot Ω' Ω K (1 / 4)) : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
      ∀ U : ℝ → Y → SpinorPair, IsTestField Ω' U → pathMean e U ≤ 2 * (K + 1) *
        pathMean e (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
          (vortexSpinor κ g ρ σ B) U) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, ρ₁, h1⟩ :=
    exists_abs_integral_mode_sub_le hu hu0 hv hvl hv1 hσ hd hc hΩ hg hκ hΩ' hΩ''
  obtain ⟨C₂, h2⟩ := exists_abs_pathMean_mode_sub_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  have hc₀ := integral_norm_modeValue_sq_pos hg hκ (a := 1) (b := 1) (.inl one_ne_zero)
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 1 1‖ ^ 2 = s ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hc₀, (Real.sq_sqrt hc₀.le).symm⟩
  simp only [hs2] at h1 h2
  obtain ⟨C, hC0, a1, a2⟩ : ∃ C, 0 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C :=
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop C₁).and (eventually_ge_atTop C₂))).exists
  obtain ⟨ρ₀, r1, r2, r3, r4⟩ : ∃ ρ₀, 1 ≤ ρ₀ ∧ ρ₁ ≤ ρ₀ ∧ C ≤ s ^ 2 / 100 * ρ₀ ∧
      C * (1 + 2 * (K + 5 / 4) / s) ≤ ρ₀ / 20 :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₁).and
      (((tendsto_id.const_mul_atTop (by positivity : 0 < s ^ 2 / 100)).eventually_ge_atTop C).and
        ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 20)).eventually_ge_atTop
          (C * (1 + 2 * (K + 5 / 4) / s)))))).exists
  refine ⟨ρ₀, fun ρ hρ U hU => ?_⟩
  have hρ1 := r1.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨x, hx, hxΩ', hxc, hR, hI⟩ := h1 ρ U (r2.trans hρ) hU
  obtain ⟨η, w, hη, hηΩ, hηv, hw, hwη, hηK, hwx⟩ := h x hx hxΩ' hxc
  have hΩx : IsTestField Ω (spread σ d foot x) := ⟨hxΩ'.1, hxΩ'.2.1, hxΩ'.2.2.trans hΩ'⟩
  have hwΩ : IsTestField Ω (spread σ d foot w) := by
    refine isTestField_spread_of_tsupport hn hn1 hv hv1 hσ hd hΩ hc
      (isTestField_normalField (he := he) (u := u) hn hv hηΩ) hw.1 fun p h0 hp => ?_
    rw [hwη p.1 p.2 h0, curveOperator_congr (η' := fun _ _ => 0)
      (notMem_tsupport_iff_eventuallyEq.1 hp), curveOperator_zero]
  have hT := hI η w hη hηΩ hηv hw hwη
  have hμ := (h2 ρ η hρ1 hη hηΩ).1 hηv
  have hν := (h2 ρ x hρ1 hx hΩx).2 hxc
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hΩx
  have hB := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hw hwΩ
  have hH := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hη hηΩ
  have hX := (le_abs_self _).trans (abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc hx hΩx
    hw hwΩ)
  have hD := curveIntegral_norm_sub_smul_sq hn hn1 hv hvl hv1 hσ hd hc hw hwΩ hx hΩx 1
  have hq := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (isCurveFunction_norm_sq hd hη hηΩ)
    (isCurveFunction_norm_sq hd hw hwΩ) 1 1 (h := fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2)
      fun t y _ => by rw [one_mul, one_mul]
  rw [one_mul, one_mul] at hq
  simp only [one_smul, mul_one, one_pow, one_mul, real_inner_comm] at hD
  rw [hD] at hwx
  rw [hq] at hT
  obtain ⟨hA', hφ'⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hV := (hU.pathHessian (he := he) hu hu0 hA' hφ' (-1)).isCompactPath
  have hmode := (isTestField_mode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    (isTestField_normalField (he := he) (u := u) hn hv hηΩ)).isCompactPath
  have hTV := (le_abs_self _).trans (hV.abs_integral_inner_le he hmode)
  have hcx := isTestField_comode (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hΩx
  have hUn := hcx.isCompactPath.pathMean_add_le he (hU.isCompactPath.sub hcx.isCompactPath)
  simp only [add_sub_cancel] at hUn
  have hS := pathMean_nonneg (e := e) (pathHessian he u (-1) (vortexForm he u v g ρ P σ)
    (vortexSpinor κ g ρ σ B) U)
  have hU0 := pathMean_nonneg (e := e) U
  rw [← Real.sq_sqrt hA] at hν hwx hηK
  rw [← Real.sq_sqrt hH] at hμ hηK
  rw [← Real.sq_sqrt hB] at hwx
  have ha := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2)
  have hb := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)
  have hh := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)
  obtain ⟨k1, k2⟩ := le_of_sq_sub_le ha hX hwx
  have k3 := le_of_sq_le_sq (hηK.trans_eq (mul_pow _ _ 2).symm) (mul_nonneg hK ha)
  have k4 : √((curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) +
      curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ≤
        (K + 5 / 4) * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) := by
    refine (Real.sqrt_le_iff.2 ⟨add_nonneg hh hb, ?_⟩).trans ((add_le_add k3 k2).trans_eq (by ring))
    linarith [Real.sq_sqrt hH, Real.sq_sqrt hB, mul_nonneg hh hb]
  have k5 : C₂ / ρ ≤ C / ρ := div_le_div_of_nonneg_right a2 hρ0.le
  exact le_of_adjoint_estimates hs hC0 hK hρ0 ha hh k3 hS (r3.trans (by gcongr))
    (r4.trans (by gcongr)) (hμ.trans (mul_le_mul_of_nonneg_right k5 (sq_nonneg _)))
    (hν.trans (mul_le_mul_of_nonneg_right k5 (sq_nonneg _))) k1 hTV
    (hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 (add_nonneg hU0 hS))
      (Real.sqrt_nonneg _))) k4 (hR.trans (mul_le_mul_of_nonneg_right a1 (add_nonneg hU0 hS))) hUn

end SeibergWitten.VortexSurface
