/-
The curvatures of solutions with a large perturbation.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.LargeField.APriori
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.LargeField.FormLaplacian

/-!
# The differences of the curvatures of solutions

For a large perturbation the spinors of solutions of the Seiberg-Witten equations have at most the
size `ρ` and derivatives of the size `ρ²`. So the exterior derivative of the difference of the
connections of two solutions is bounded by the difference of the spinors, and its derivative has at
most the size `ρ³`.

## Main results

* `SeibergWitten.VortexLine.exists_norm_spinor_le`: the bounds of a solution.
* `SeibergWitten.VortexLine.exists_abs_frameCurl_sub_le`: the bounds of the difference.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

/-- The vectors of two spinors are close if the spinors are. -/
theorem abs_spinorVector_sub_spinorVector_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (a b : ℍ[ℝ])
    (k : Fin 3) : |spinorVector n a k - spinorVector n b k| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have hk : (Pi.single k 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
  have h1 : spinorVector n a k - spinorVector n b k =
      ⟪imQ (Pi.single k 1) * (a - b), a * imQ n⟫ + ⟪imQ (Pi.single k 1) * b, (a - b) * imQ n⟫ := by
    rw [spinorVector, spinorVector, mul_sub, sub_mul, inner_sub_left, inner_sub_right]
    ring
  rw [h1]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hk, norm_imQ hn]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

variable [T2Space Y] [CompactSpace Y]

/-- **The spinors of solutions** and the derivatives of their vectors. -/
theorem exists_norm_spinor_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K ρ₀ : ℝ, 0 < K ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w : MonopoleFloer.Field Y, IsSmoothField w →
      gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w = 0 → ∀ y, ‖w.2 y‖ ≤ K * ρ ∧ ∀ k,
        starCurvature he u w.1 y k =
          spinorVector (direction he u y) (w.2 y) k - 2 * κ * ρ ^ 2 * v y k + b y k ∧
        ∀ i, |frameDeriv e i (fun y => spinorVector (direction he u y) (w.2 y) k) y| ≤
          K * ρ ^ 3 := by
  obtain ⟨B, hB, h1⟩ := exists_isBoundedSolution hn hn1 hv hv1 hb
  obtain ⟨A, hA, h2⟩ := exists_abs_pathDeriv_spinorVector_le (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hn) (fun _ => hn1)
    (isCompact_singleton (x := 0))
  have hc : 0 < √(2 * κ) := by positivity
  refine ⟨2 * √(2 * κ) + 2 * A * (2 + 2 * B) ^ 2 * √(2 * κ) ^ 3,
    max 0 ((1 + B) / √(2 * κ)), by positivity, fun ρ hρ w hw hw0 y => ?_⟩
  set s := √(2 * κ) * ρ with hs
  have hρ0 : 0 ≤ ρ := (le_max_left _ _).trans hρ
  have hsB : 1 + B ≤ s := by
    rw [hs, mul_comm]
    exact (div_le_iff₀ hc).1 ((le_max_right _ _).trans hρ)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hr : 2 * κ * ρ ^ 2 = s ^ 2 := by rw [hs, mul_pow, Real.sq_sqrt (by positivity)]
  have hrB : B ≤ s ^ 2 := by nlinarith
  rw [hr] at hw0 ⊢
  have hx2 : √(s ^ 2) • s⁻¹ • w.2 = w.2 := by
    rw [Real.sqrt_sq hs0.le, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hxs : IsSmoothField (w.1, s⁻¹ • w.2) := ⟨hw.1,
    (s⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hw.2⟩
  have hp : IsPath he u v b (s ^ 2) fun _ => (w.1, s⁻¹ • w.2) :=
    (isPath_const_iff_gradient (by positivity)).2 ⟨hxs, by rwa [hx2]⟩
  obtain ⟨-, h3, h4, h5, h6⟩ := h1 (s ^ 2) hrB _ hp
  have h7 := (isPath_const_iff.1 hp).2.1 y
  set z : ℝ → MonopoleFloer.Field Y := fun _ => (w.1, s⁻¹ • w.2) with hz
  have h8 := norm_sq_spinor_eq (z := z) (he := he) (u := u) hn1 hv1 0 y
  have h9 := gradientNorm_add_le (he := he) (u := u) (a := fun t => (z t).1)
    (isSmoothFunctionFamily_alphaPath hn hv hp.smooth)
    (isSmoothFunctionFamily_betaPath hn hv hp.smooth) 0 y
  simp only [alphaPath_add_betaPath] at h9
  have e1 (k : Fin 3) (y : Y) : spinorVector (direction he u y) (w.2 y) k =
      s ^ 2 * spinorVector (direction he u y) ((s⁻¹ • w.2) y) k := by
    rw [Pi.smul_apply, spinorVector_smul, inv_pow, mul_inv_cancel_left₀ (by positivity)]
  have e2 : B / s ^ 2 ≤ 1 := by rwa [div_le_one (by positivity)]
  have e3 : ‖(z 0).2 y‖ ≤ 2 := by
    have h10 := h3 y
    have h11 : s ^ 2 * ‖betaPath he u v z 0 y‖ ^ 2 ≤ s ^ 2 * 2 := by
      refine (h4 y).trans ((mul_le_mul hrB ?_ (by linarith) (by positivity)))
      linarith [sq_nonneg ‖alphaPath he u v z 0 y‖]
    have h12 := le_of_mul_le_mul_left h11 (by positivity)
    exact abs_le_of_sq_le_sq' (by linarith) two_pos.le |>.2
  have e4 : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) 0 y ≤ (1 + 2 * B) * s := by
    have h10 : gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) 0 y ≤ (1 + B) * s := by
      refine abs_le_of_sq_le_sq' ((h5 y).trans ?_) (by positivity) |>.2
      have h11 := h3 y
      have h12 : B * s ^ 2 * (1 - ‖alphaPath he u v z 0 y‖ ^ 2 + B / s ^ 2) ≤ B * s ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖alphaPath he u v z 0 y‖])
          (by positivity)
      refine h12.trans ?_
      have h13 : 0 ≤ (1 + B ^ 2) * s ^ 2 := by positivity
      linarith
    have h11 := (h6 y).trans (le_mul_of_one_le_right hB.le hs1)
    linarith
  have hA' : 0 ≤ 2 * A * (2 + 2 * B) ^ 2 * √(2 * κ) ^ 3 := by positivity
  refine ⟨?_, fun k => ⟨?_, fun i => ?_⟩⟩
  · have h10 : ‖(z 0).2 y‖ = s⁻¹ * ‖w.2 y‖ := by
      change ‖s⁻¹ • w.2 y‖ = _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
    rw [h10, inv_mul_le_iff₀ hs0] at e3
    have h12 := mul_nonneg hA' hρ0
    rw [add_mul]
    linarith
  · rw [h7, e1]
    ring
  · have h10 := h2 0 rfl (fun t => (z t).1) (fun t => (z t).2) hp.smooth.1 hp.smooth.2 (some i) k
      0 y
    have h11 : frameDeriv e i (fun y => spinorVector (direction he u y) (w.2 y) k) y = s ^ 2 *
        pathDeriv e (some i) (fun t y => spinorVector (direction he u y) ((z t).2 y) k) 0 y := by
      have h12 : IsSmoothFunctionFamily fun t => (z t).2 := hp.smooth.2
      have h13 := ((isSmoothFunctionFamily_spinorVector hn h12 k).contMDiff 0).mdifferentiableAt
        (x := y) (by simp)
      simp only [e1]
      exact frameDeriv_clm_apply e i ((s ^ 2) • ContinuousLinearMap.id ℝ ℝ) h13
    rw [h11, abs_mul, abs_of_nonneg (sq_nonneg s)]
    refine (mul_le_mul_of_nonneg_left h10 (sq_nonneg s)).trans ?_
    have h12 : ‖(z 0).2 y‖ ^ 2 + ‖(z 0).2 y‖ *
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) 0 y ≤ 2 * (2 + 2 * B) ^ 2 * s := by
      have h13 := pow_le_pow_left₀ (norm_nonneg _) e3 2
      have h14 := mul_le_mul e3 e4 (gradientNorm_nonneg _ _) two_pos.le
      have h15 : 0 ≤ (B ^ 2 * 8 + 12 * B) * s := by positivity
      linarith
    have h13 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hA) (sq_nonneg s)
    have h14 : s ^ 2 * (A * (2 * (2 + 2 * B) ^ 2 * s)) =
        2 * A * (2 + 2 * B) ^ 2 * √(2 * κ) ^ 3 * ρ ^ 3 := by
      rw [hs]
      ring
    have h15 : 0 ≤ 2 * √(2 * κ) * ρ ^ 3 := by positivity
    linarith

/-- **The connections of two solutions** have close curvatures if the spinors are close. -/
theorem exists_abs_frameCurl_sub_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K ρ₀ : ℝ, 0 < K ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w' : MonopoleFloer.Field Y, IsSmoothField w →
      IsSmoothField w' → gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w = 0 →
      gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w' = 0 → ∀ y, ‖w.2 y‖ ≤ K * ρ ∧ ∀ k,
        |frameCurl he (fun l x => w.1 x l - w'.1 x l) k y| ≤ K * ρ * ‖w.2 y - w'.2 y‖ ∧
        ∀ i, |frameDeriv e i (frameCurl he (fun l x => w.1 x l - w'.1 x l) k) y| ≤ K * ρ ^ 3 := by
  obtain ⟨K, ρ₀, hK, h1⟩ := exists_norm_spinor_le hn hn1 hv hv1 hb hκ
  refine ⟨2 * K, max 0 ρ₀, by positivity, fun ρ hρ w w' hw hw' hg hg' y => ?_⟩
  have hρ0 : 0 ≤ ρ := (le_max_left _ _).trans hρ
  have h2 := h1 ρ ((le_max_right _ _).trans hρ) w hw hg
  have h3 := h1 ρ ((le_max_right _ _).trans hρ) w' hw' hg'
  have h4 (k : Fin 3) : frameCurl he (fun l x => w.1 x l - w'.1 x l) k = fun y =>
      spinorVector (direction he u y) (w.2 y) k + -1 * spinorVector (direction he u y) (w'.2 y) k :=
    funext fun y => by
      have h5 := frameCurl_add_mul (he := he) hw.1 hw'.1 (-1) k y
      have h6 := ((h2 y).2 k).1
      have h7 := ((h3 y).2 k).1
      rw [starCurvature_eq_frameCurl_sub] at h6 h7
      simp only [neg_one_mul, ← sub_eq_add_neg] at h5 ⊢
      linarith
  have h5 {f : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (k : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => spinorVector (direction he u y) (f y) k :=
    (isSmoothFunctionFamily_spinorVector hn (LargeField.isSmoothFunctionFamily_const hf)
      k).contMDiff 0
  have h6 : 0 ≤ K * ρ := by positivity
  refine ⟨(h2 y).1.trans (by linarith), fun k => ⟨?_, fun i => ?_⟩⟩
  · rw [h4]
    simp only [neg_one_mul, ← sub_eq_add_neg]
    refine (abs_spinorVector_sub_spinorVector_le (hn1 y) _ _ k).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(h2 y).1, (h3 y).1]) (norm_nonneg _)
  · rw [h4, frameDeriv_add_mul (h5 hw.2 k) (h5 hw'.2 k), neg_one_mul, ← sub_eq_add_neg]
    refine (abs_sub _ _).trans ?_
    linarith [((h2 y).2 k).2 i, ((h3 y).2 k).2 i]

end SeibergWitten.VortexLine
