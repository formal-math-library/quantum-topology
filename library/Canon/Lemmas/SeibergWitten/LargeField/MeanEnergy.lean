/-
The curvature of a solution with a large perturbation, in the mean.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Divergence
import Canon.Lemmas.SeibergWitten.LargeField.MeanBeta
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# The curvature of a solution in the mean

The energy of a solution with a large perturbation `r v` is the integral of the curvature against a
one-form that is one on `v`.  It bounds the integrals of `|∇ φ|²` and of the length of the
curvature, with constants that depend only on the bounds for the frame.

## Main results

* `SeibergWitten.LargeField.exists_integral_le_of_energy_le`: the bounds.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

/-- Right multiplication by a quaternion is a similarity. -/
private theorem inner_mul_mul_right (p q a : ℍ[ℝ]) : ⟪p * a, q * a⟫ = ‖a‖ ^ 2 * ⟪p, q⟫ := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- The vector of a spinor is a multiple of the unit field, up to the part `β`. -/
theorem abs_spinorVector_sub_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ])
    (k : Fin 3) : |spinorVector n φ k - (‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2) * v k| ≤
      2 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by
  have hα := imQ_mul_alphaPart (φ := φ) hv hn
  have hβ := imQ_mul_betaPart (φ := φ) hv hn
  have hφ := alphaPart_add_betaPart v n φ
  set a := alphaPart v n φ
  set b := betaPart v n φ
  have hk : ‖imQ (Pi.single k 1 : Fin 3 → ℝ)‖ = 1 := norm_imQ (by simp)
  have h1 : ⟪imQ (Pi.single k 1), imQ v⟫ = v k := by
    fin_cases k <;> simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 : spinorVector n φ k - (‖a‖ ^ 2 - ‖b‖ ^ 2) * v k =
      ⟪imQ (Pi.single k 1) * b, imQ v * a⟫ - ⟪imQ (Pi.single k 1) * a, imQ v * b⟫ := by
    have h3 : φ * imQ n = imQ v * a - imQ v * b := by
      rw [hα, hβ, ← hφ]
      noncomm_ring
    rw [spinorVector, h3, ← hφ, mul_add, inner_add_left, inner_sub_right, inner_sub_right,
      inner_mul_mul_right, inner_mul_mul_right, h1]
    ring
  have h3 (p q : ℍ[ℝ]) : |⟪imQ (Pi.single k 1) * p, imQ v * q⟫| ≤ ‖p‖ * ‖q‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, norm_mul, hk, norm_imQ hv, one_mul, one_mul]
  rw [h2]
  refine (abs_sub _ _).trans ((add_le_add (h3 b a) (h3 a b)).trans_eq ?_)
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v l : Y → Fin 3 → ℝ} {K r : ℝ} {x : MonopoleFloer.Field Y}

/-- The vector of the spinor of a solution at a point. -/
private theorem abs_spinorVector_sub_le_mul (h : HasFrameBounds he u v K) {y : Y}
    (hx2 : ‖x.2 y‖ ^ 2 ≤ 2) (k : Fin 3) :
    |spinorVector (direction he u y) (x.2 y) k -
      (‖x.2 y‖ ^ 2 - 2 * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) * v y k| ≤
        3 * ‖betaPath he u v (fun _ => x) 0 y‖ := by
  have h1 := abs_spinorVector_sub_le (h.dotProduct_self y) (h.dotProduct_direction y) (x.2 y) k
  have h2 := norm_sq_eq (φ := x.2 y) (h.dotProduct_self y) (h.dotProduct_direction y)
  change |_ - (_ - ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2) * _| ≤
    2 * (_ * ‖betaPath he u v (fun _ => x) 0 y‖) at h1
  change _ = _ + ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 at h2
  set b := ‖betaPath he u v (fun _ => x) 0 y‖
  set a := ‖alphaPart (v y) (direction he u y) (x.2 y)‖
  have hb : 0 ≤ b := norm_nonneg _
  have ha : a ≤ 3 / 2 := by nlinarith [sq_nonneg b]
  rw [show ‖x.2 y‖ ^ 2 - 2 * b ^ 2 = a ^ 2 - b ^ 2 by rw [h2]; ring]
  exact h1.trans (by nlinarith)

/-- The curvature of a solution at a point. -/
theorem abs_starCurvature_le (h : HasFrameBounds he u v K) (hr : 0 < r)
    (hx : IsPath he u v 0 r fun _ => x) {y : Y} (hx2 : ‖x.2 y‖ ^ 2 ≤ 2) (k : Fin 3) :
    |starCurvature he u x.1 y k| ≤ r * (1 - ‖x.2 y‖ ^ 2) + 2 * (r * max (‖x.2 y‖ ^ 2 - 1) 0) +
      r * (2 * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 +
        3 * ‖betaPath he u v (fun _ => x) 0 y‖) := by
  have h1 := abs_spinorVector_sub_le_mul h hx2 k
  have hv : |v y k| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, ← h.dotProduct_self y, sq]
    exact Finset.single_le_sum (f := fun k => v y k * v y k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h2 : starCurvature he u x.1 y k =
      r * (spinorVector (direction he u y) (x.2 y) k - v y k) := by
    rw [(isPath_const_iff.1 hx).2.1 y k]
    simp
  set b := ‖betaPath he u v (fun _ => x) 0 y‖
  have h3 : |(‖x.2 y‖ ^ 2 - 1 - 2 * b ^ 2) * v y k| ≤
      1 - ‖x.2 y‖ ^ 2 + 2 * max (‖x.2 y‖ ^ 2 - 1) 0 + 2 * b ^ 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) hv).trans ?_
    have := le_max_left (‖x.2 y‖ ^ 2 - 1) 0
    have := le_max_right (‖x.2 y‖ ^ 2 - 1) 0
    have := sq_nonneg b
    rw [abs_le]
    constructor <;> linarith
  have h4 := (abs_add_le _ _).trans (add_le_add h1 h3)
  rw [h2, abs_mul, abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left ((congrArg abs ?_).trans_le h4) hr.le).trans_eq ?_ <;> ring

/-- The energy of a solution at a point. -/
theorem mul_one_sub_norm_sq_le (h : HasFrameBounds he u v K) (hr : 0 < r)
    (hx : IsPath he u v 0 r fun _ => x) {y : Y} (hx2 : ‖x.2 y‖ ^ 2 ≤ 2) (hl : l y ⬝ᵥ v y = 1)
    (hlK : ∀ k, |l y k| ≤ K) : r * (1 - ‖x.2 y‖ ^ 2) ≤
      -(l y ⬝ᵥ starCurvature he u x.1 y) +
        9 * K * (r * ‖betaPath he u v (fun _ => x) 0 y‖) := by
  have h1 := abs_spinorVector_sub_le_mul (x := x) h hx2
  have h2 (k : Fin 3) : starCurvature he u x.1 y k =
      r * (spinorVector (direction he u y) (x.2 y) k - v y k) := by
    rw [(isPath_const_iff.1 hx).2.1 y k]
    simp
  set b := ‖betaPath he u v (fun _ => x) 0 y‖
  set q := spinorVector (direction he u y) (x.2 y)
  have h3 : |∑ k, l y k * (q k - (‖x.2 y‖ ^ 2 - 2 * b ^ 2) * v y k)| ≤ 9 * K * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      (abs_mul _ _).trans_le (mul_le_mul (hlK k) (h1 k) (abs_nonneg _)
        ((abs_nonneg _).trans (hlK k)))).trans_eq ?_)
    simp
    ring
  have h4 : ∑ k, l y k * (q k - (‖x.2 y‖ ^ 2 - 2 * b ^ 2) * v y k) =
      ∑ k, l y k * q k - (‖x.2 y‖ ^ 2 - 2 * b ^ 2) := by
    have h5 : ∑ k, l y k * v y k = 1 := hl
    generalize ‖x.2 y‖ ^ 2 - 2 * b ^ 2 = c
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum, h5, mul_one]
  have h5 : l y ⬝ᵥ starCurvature he u x.1 y = r * (∑ k, l y k * q k - 1) := by
    rw [← hl, dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h2]; ring
  rw [h4] at h3
  have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h3).2 hr.le
  have h7 : 0 ≤ r * b ^ 2 := by positivity
  rw [h5]
  linarith

variable [CompactSpace Y] [T2Space Y]

/-- **The curvature and the gradient of a solution in the mean** are bounded by its energy. -/
theorem exists_integral_le_of_energy_le (K : ℝ) :
    ∃ C, ∀ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (v l : Y → Fin 3 → ℝ), HasFrameBounds he u v K →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l → (∀ y, l y ⬝ᵥ v y = 1 ∧ ∀ k, |l y k| ≤ K) → ∀ r ≥ C,
        ∀ x, IsPath he u v 0 r (fun _ => x) → (∀ y, ‖x.2 y‖ ^ 2 ≤ 2) → ∀ E ≥ 0,
          -∫ y, l y ⬝ᵥ starCurvature he u x.1 y ∂frameVolume e ≤ E →
          ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e ≤
            C * (E + 1) ∧
          ∫ y, ∑ k, |starCurvature he u x.1 y k| ∂frameVolume e ≤ C * (E + 1) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_gradientNorm_le (Y := Y) K
  obtain ⟨C₂, hC₂⟩ := exists_integral_betaPath_le (Y := Y) K
  set D := |C₂| + 1
  set A := 1 + 81 * |K| ^ 3 * D + 2 * |C₁|
  have hD : 0 < D := by positivity
  have hA : 0 < A := by positivity
  refine ⟨3 * (3 + A + 2 * |C₁| + 5 * |C₂| * (A + 3) + 3 * |K|),
    fun e he u v l h hl hlv r hr x hx hx2 E hE hxE => ?_⟩
  have hK : 0 ≤ K := measureReal_nonneg.trans h.volume_le
  have hr2 : C₂ ≤ r := by
    refine le_trans ?_ hr
    have h1 : 0 ≤ |C₂| * A := by positivity
    have := le_abs_self C₂
    have := abs_nonneg C₁
    have := abs_nonneg K
    have := abs_nonneg C₂
    linarith
  have hr1 : 1 ≤ r := by
    refine le_trans ?_ hr
    have h1 : 0 ≤ 5 * |C₂| * (A + 3) := by positivity
    have := abs_nonneg C₁
    have := abs_nonneg K
    linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2⟩ := hC₁ e he u v h r hr0 x hx hx2
  have h3 := hC₂ e he u v h r hr2 x hx hx2
  have hs : IsSmoothField x := (isPath_const_iff.1 hx).1
  have hi {f : Y → ℝ} (hf : Continuous f) := integrable_frameVolume he hf
  have hX : 0 ≤ ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e :=
    integral_nonneg fun _ => sq_nonneg _
  set X := ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ∂frameVolume e
  have hp : Continuous fun y => ‖x.2 y‖ ^ 2 := hs.2.continuous.norm.pow 2
  have hb : Continuous fun y => ‖betaPath he u v (fun _ => x) 0 y‖ :=
    ((isSmoothFunctionFamily_betaPath (he := he) h.contMDiff_direction h.smooth
      hx.smooth).contMDiff 0).continuous.norm
  have hF (k : Fin 3) : Continuous fun y => starCurvature he u x.1 y k :=
    ((isSmoothFunctionFamily_starCurvature (he := he) h.contMDiff_direction
      (isSmoothFunctionFamily_const hs.1) k).contMDiff 0).continuous
  have hlF : Continuous fun y => l y ⬝ᵥ starCurvature he u x.1 y :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hl.continuous).mul (hF k)
  set b := ∫ y, ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 ∂frameVolume e
  have h4 : r * ∫ y, (1 - ‖x.2 y‖ ^ 2) ∂frameVolume e ≤
      E + 1 / (2 * D) * (r ^ 2 * b) + K * (81 / 2 * K ^ 2 * D) := by
    have h5 : ∫ y, r * (1 - ‖x.2 y‖ ^ 2) ∂frameVolume e ≤
        ∫ y, (-(l y ⬝ᵥ starCurvature he u x.1 y) + (r ^ 2 / (2 * D) *
          ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 + 81 / 2 * K ^ 2 * D)) ∂frameVolume e := by
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun y => ?_
      refine (mul_one_sub_norm_sq_le h hr0 hx (hx2 y) (hlv y).1 (hlv y).2).trans
        (add_le_add le_rfl ?_)
      set q := ‖betaPath he u v (fun _ => x) 0 y‖
      have h6 : r ^ 2 / (2 * D) * q ^ 2 + 81 / 2 * K ^ 2 * D - 9 * K * (r * q) =
          1 / (2 * D) * (r * q - 9 * K * D) ^ 2 := by
        field_simp
        ring
      have h7 : 0 ≤ 1 / (2 * D) * (r * q - 9 * K * D) ^ 2 := by positivity
      linarith
    rw [integral_const_mul, integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_neg,
      integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const,
      smul_eq_mul] at h5
    have h6 := mul_le_mul_of_nonneg_right h.volume_le (by positivity : 0 ≤ 81 / 2 * K ^ 2 * D)
    have h7 : r ^ 2 / (2 * D) * b = 1 / (2 * D) * (r ^ 2 * b) := by ring
    linarith
  have h5 : r ^ 2 * b ≤ |C₂| * (X + 1) :=
    h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have h6 : 1 / (2 * D) * (r ^ 2 * b) ≤ (X + 1) / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hKA : A = 1 + 81 * K ^ 3 * D + 2 * |C₁| := by rw [← abs_of_nonneg hK]
  have hC₁' := le_abs_self C₁
  have hC₁0 := abs_nonneg C₁
  have hC₂0 := abs_nonneg C₂
  have h7 : X ≤ 2 * E + A := by linarith
  have hAE : 0 ≤ A * E := by positivity
  have hCE : 0 ≤ |C₁| * E := by positivity
  have hKE : 0 ≤ K * E := by positivity
  have hDE : 0 ≤ |C₂| * (A * E) := by positivity
  have hDE' : 0 ≤ |C₂| * E := by positivity
  have hDA : 0 ≤ |C₂| * A := by positivity
  rw [abs_of_nonneg hK]
  refine ⟨by linarith, ?_⟩
  have h8 : ∫ y, ∑ k, |starCurvature he u x.1 y k| ∂frameVolume e ≤
      ∫ y, 3 * (r * (1 - ‖x.2 y‖ ^ 2) + 2 * (r * max (‖x.2 y‖ ^ 2 - 1) 0) +
        (5 * r ^ 2 * ‖betaPath he u v (fun _ => x) 0 y‖ ^ 2 + 3)) ∂frameVolume e := by
    refine integral_mono (hi (continuous_finsetSum _ fun k _ => (hF k).abs)) (hi (by fun_prop))
      fun y => (Finset.sum_le_sum fun k _ =>
        abs_starCurvature_le h hr0 hx (hx2 y) k).trans ?_
    set q := ‖betaPath he u v (fun _ => x) 0 y‖
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h9 : r * (2 * q ^ 2 + 3 * q) ≤ 5 * r ^ 2 * q ^ 2 + 3 := by
      nlinarith [mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 hr1)) (sq_nonneg q),
        sq_nonneg (r * q - 1)]
    push_cast
    linarith
  rw [integral_const_mul, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
    (hi (by fun_prop)), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul] at h8
  change _ ≤ 3 * (_ + (5 * r ^ 2 * b + _)) at h8
  have h9 := h.volume_le
  have h10 := mul_le_mul_of_nonneg_left h7 hC₂0
  linarith

end SeibergWitten.LargeField
