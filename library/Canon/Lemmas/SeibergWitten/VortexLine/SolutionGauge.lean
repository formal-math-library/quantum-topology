/-
Gauge fixing near solutions with vortices.
-/
import Canon.Lemmas.Manifold.FrameHodge.SmallDivergence
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.BoundedGauge
import Canon.Lemmas.SeibergWitten.VortexLine.PairNorm
import Canon.Lemmas.SeibergWitten.VortexLine.SolutionCurvature
import Canon.Lemmas.SeibergWitten.VortexLine.SupGauge

/-!
# Gauge fixing near solutions with vortices

Two solutions of the Seiberg-Witten equations with a large perturbation that are close to each other
in the supremum norm, compared with the size `ρ` of the spinors, have gauge transforms whose
difference is close to the orthogonal complement of the gauge orbit and still small.

First a gauge transformation makes the divergence of the difference of the connections small. Then
we solve the equation of gauge fixing. The connection stays small since its divergence and its
exterior derivative are.

## Main result

* `SeibergWitten.VortexLine.exists_gaugeField_sub_le`: the gauge transformations.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- Multiplication by `exp (i t)` moves a spinor by at most `2 |t|` times its length. -/
theorem norm_spinorSMul_exp_sub_le {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (t : ℝ)
    (φ : ℍ[ℝ]) : ‖spinorSMul n (exp (I * t)) φ - φ‖ ≤ 2 * |t| * ‖φ‖ := by
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
  have h2 := (abs_re_le_norm _).trans h1
  rw [mul_comm I, Complex.sub_re, exp_ofReal_mul_I_re, one_re, Real.norm_eq_abs] at h2
  rw [mul_comm I, spinorSMul_exp, add_sub_right_comm]
  have h3 : Real.cos t • φ - φ = (Real.cos t - 1) • φ := by module
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_spinorSMul hn norm_I, ← add_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.abs_sin_le_abs (x := t)]) (norm_nonneg φ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- The adjoint of the infinitesimal gauge action by the codifferential. -/
theorem orbitAdjoint_eq_codifferential (w h : MonopoleFloer.Field Y) (y : Y) :
    orbitAdjoint he u w h y = -(1 / 2) * FrameHodge.codifferential he (fun k x => h.1 x k) y +
      ⟪spinorSMul (direction he u y) I (w.2 y), h.2 y⟫ := by
  rw [orbitAdjoint, FrameHodge.codifferential]
  ring

/-- The codifferential bounds the adjoint of the infinitesimal gauge action, and conversely. -/
theorem abs_orbitAdjoint_le (hu0 : ∀ y, u y ≠ 0) (w h : MonopoleFloer.Field Y) (y : Y) :
    |orbitAdjoint he u w h y| ≤ |FrameHodge.codifferential he (fun k x => h.1 x k) y| +
        ‖w.2 y‖ * ‖h.2 y‖ ∧
      |FrameHodge.codifferential he (fun k x => h.1 x k) y| ≤
        2 * (|orbitAdjoint he u w h y| + ‖w.2 y‖ * ‖h.2 y‖) := by
  have h1 := abs_real_inner_le_norm (spinorSMul (direction he u y) I (w.2 y)) (h.2 y)
  rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) norm_I] at h1
  have h2 := orbitAdjoint_eq_codifferential (he := he) (u := u) w h y
  rw [abs_le] at h1
  set c := FrameHodge.codifferential he (fun k x => h.1 x k) y
  set o := orbitAdjoint he u w h y
  have h3 := le_abs_self c
  have h4 := neg_abs_le c
  have h5 := le_abs_self o
  have h6 := neg_abs_le o
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {w w' : MonopoleFloer.Field Y} {l : Y → ℝ}

/-- The spinor of a gauge transform. -/
theorem norm_gaugeField_exp_snd_sub_le (hu0 : ∀ y, u y ≠ 0) (l : Y → ℝ)
    (w w' : MonopoleFloer.Field Y) (y : Y) :
    ‖(gaugeField he u (fun y => exp (I * l y)) w - w').2 y‖ ≤
      2 * |l y| * ‖w.2 y‖ + ‖w.2 y - w'.2 y‖ := by
  have h1 : (gaugeField he u (fun y => exp (I * l y)) w - w').2 y =
      (spinorSMul (direction he u y) (exp (I * l y)) (w.2 y) - w.2 y) + (w.2 y - w'.2 y) := by
    rw [sub_add_sub_cancel]
    rfl
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_spinorSMul_exp_sub_le (direction_sq_add_sq_add_sq he u (hu0 y)) _ _) le_rfl)

/-- The connection of a gauge transform. -/
theorem gaugeField_exp_fst_sub (hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l)
    (w w' : MonopoleFloer.Field Y) (y : Y) (k : Fin 3) :
    (gaugeField he u (fun y => exp (I * l y)) w - w').1 y k =
      w.1 y k - w'.1 y k - 2 * frameDeriv e k l y := by
  have h1 : gaugeField he u (fun y => exp (I * l y)) w = orbitPath he u w l 1 := by
    rw [← gaugeField_exp hl]
    simp only [one_mul, mul_comm I]
  rw [h1]
  simp only [orbitPath, one_mul, Prod.fst_sub, Pi.sub_apply]
  ring

variable [T2Space Y] [CompactSpace Y]

/-- **A first gauge transformation** after which two solutions differ by a field that is close to
the orthogonal complement of the gauge orbit. -/
theorem exists_orbitAdjoint_le_mul
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hu0 : ∀ y, u y ≠ 0) {K : ℝ}
    (hK : 0 < K) : ∃ M : ℝ, 0 < M ∧ ∀ ρ, 1 ≤ ρ → ∀ w w' : MonopoleFloer.Field Y, IsSmoothField w →
      IsSmoothField w' → (∀ y, ‖w.2 y‖ ≤ K * ρ ∧ ‖w'.2 y‖ ≤ K * ρ ∧ ∀ k,
        |frameCurl he (fun l x => w.1 x l - w'.1 x l) k y| ≤ K * ρ * ‖w.2 y - w'.2 y‖ ∧
        ∀ i, |frameDeriv e i (frameCurl he (fun l x => w.1 x l - w'.1 x l) k) y| ≤ K * ρ ^ 3) →
      ∀ θ, 0 < θ → θ ≤ 1 →
      (∀ y, ‖w.1 y - w'.1 y‖ ≤ θ ^ 2 * ρ ∧ ‖w.2 y - w'.2 y‖ ≤ θ ^ 2 * ρ) →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y, |f y| ≤ M * θ ∧
        ‖(gaugeField he u (fun y => exp (I * f y)) w - w').2 y‖ ≤ M * θ * ρ ∧
        |orbitAdjoint he u w' (gaugeField he u (fun y => exp (I * f y)) w - w') y| ≤
          M * θ * ρ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := FrameHodge.exists_codifferential_sub_le he
  refine ⟨C * (1 + 2 * K) + (1 + K) * (C * K + 1) + C, by positivity,
    fun ρ hρ w w' hw hw' hww θ hθ hθ1 hd => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith
  obtain ⟨f, hf, h2⟩ := h1 (fun y k => w.1 y k - w'.1 y k) (θ / ρ) (θ ^ 2 * ρ) (K * θ ^ 2 * ρ ^ 2)
    (K * ρ ^ 3) (hw.1.sub hw'.1) (by positivity) ((div_le_one hρ0).2 (by linarith))
    (fun y k => (norm_le_pi_norm (w.1 y - w'.1 y) k).trans (hd y).1)
    (fun y k => (((hww y).2.2 k).1.trans (mul_le_mul_of_nonneg_left (hd y).2
      (by positivity))).trans_eq (by ring)) fun y i k => ((hww y).2.2 k).2 i
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => 1 / 2 * f y := contMDiff_const.mul hf
  refine ⟨_, hf', fun y => ?_⟩
  obtain ⟨h3, h4⟩ := h2 y
  have h5 : |f y| ≤ C * θ := by
    refine h3.trans ?_
    have h6 : C * (θ / ρ) * (θ ^ 2 * ρ) = C * θ * θ ^ 2 := by
      field_simp
    rw [h6]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hθ.le hθ1)
  have h6 : |FrameHodge.codifferential he (fun k x => (gaugeField he u
      (fun y => exp (I * (1 / 2 * f y : ℝ))) w - w').1 x k) y| ≤ C * (1 + 2 * K) * θ * ρ ^ 2 := by
    have h7 (k : Fin 3) (x : Y) : (gaugeField he u (fun y => exp (I * (1 / 2 * f y : ℝ))) w -
        w').1 x k = w.1 x k - w'.1 x k - frameDeriv e k f x := by
      have h8 : frameDeriv e k (fun y => 1 / 2 * f y) x = 1 / 2 * frameDeriv e k f x :=
        frameDeriv_clm_apply e k ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (hf.mdifferentiableAt (by simp))
      rw [gaugeField_exp_fst_sub hf', h8]
      ring
    simp only [h7]
    refine h4.trans ?_
    have h8 : θ ^ 2 * ρ / (θ / ρ) + K * θ ^ 2 * ρ ^ 2 + θ / ρ * (K * ρ ^ 3) =
        (θ + K * θ ^ 2 + K * θ) * ρ ^ 2 := by
      field_simp
    have h9 : θ + K * θ ^ 2 + K * θ ≤ (1 + 2 * K) * θ := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (sq_nonneg ρ)) hC.le
    rw [h8]
    linarith
  have h7 := norm_gaugeField_exp_snd_sub_le (he := he) hu0 (fun y => 1 / 2 * f y) w w' y
  have h8 := (abs_orbitAdjoint_le (he := he) hu0 w' (gaugeField he u
    (fun y => exp (I * (1 / 2 * f y : ℝ))) w - w') y).1
  have h9 : |1 / 2 * f y| ≤ 1 / 2 * (C * θ) := by
    rw [abs_mul, abs_of_pos one_half_pos]
    exact mul_le_mul_of_nonneg_left h5 one_half_pos.le
  have h10 : ‖(gaugeField he u (fun y => exp (I * (1 / 2 * f y : ℝ))) w - w').2 y‖ ≤
      (C * K + 1) * θ * ρ := by
    refine h7.trans ?_
    have h11 := mul_le_mul (mul_le_mul_of_nonneg_left h9 two_pos.le) (hww y).1 (norm_nonneg _)
      (by positivity)
    have h12 := mul_le_mul_of_nonneg_right hθ2 hρ0.le
    linarith [(hd y).2]
  have h11 := mul_le_mul (hww y).2.1 h10 (norm_nonneg _) (by positivity)
  have e1 : 0 ≤ C * θ := by positivity
  have e2 : 0 ≤ C * (1 + 2 * K) * θ := by positivity
  have e3 : 0 ≤ K * (C * K + 1) * θ := by positivity
  have e4 : 0 ≤ (C * K + 1) * θ := by positivity
  refine ⟨by linarith, h10.trans ?_, h8.trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hρ0.le
    linarith
  · have h12 : C * (1 + 2 * K) * θ * ρ ^ 2 + K * ρ * ((C * K + 1) * θ * ρ) =
        (C * (1 + 2 * K) * θ + K * (C * K + 1) * θ) * ρ ^ 2 := by ring
    refine (add_le_add h6 h11).trans (h12.trans_le (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ρ)))
    linarith

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] in
/-- The section of a field is bounded by its connection and its spinor. -/
theorem norm_extendedSection_zero_le (h : MonopoleFloer.Field Y) (y : Y) {a : ℝ}
    (ha : ∀ k, |h.1 y k| ≤ a) : ‖extendedSection (0, h) y‖ ≤ ‖h.2 y‖ + a := by
  have h1 : ‖extendedSection (0, h) y‖ ^ 2 = ‖h.2 y‖ ^ 2 + 1 / 4 * ∑ k, h.1 y k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
    simp only [Pi.zero_apply, real_inner_self_eq_norm_sq, ← sq]
    ring
  have h2 := (abs_nonneg _).trans (ha 0)
  have h3 (k : Fin 3) : h.1 y k ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 (ha k)).1 (abs_le.1 (ha k)).2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1, Fin.sum_univ_three]
  nlinarith [h3 0, h3 1, h3 2, mul_nonneg (norm_nonneg (h.2 y)) h2]

/-- **The difference from a solution** after a gauge transformation by a small function. -/
theorem exists_norm_extendedSection_gaugeField_sub_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hu0 : ∀ y, u y ≠ 0) {K : ℝ}
    (hK : 0 < K) : ∃ M ρ₀ : ℝ, 0 < M ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w' : MonopoleFloer.Field Y,
      IsSmoothField w → IsSmoothField w' → (∀ y, ‖w.2 y‖ ≤ K * ρ ∧ ‖w'.2 y‖ ≤ K * ρ ∧ ∀ k,
        |frameCurl he (fun l x => w.1 x l - w'.1 x l) k y| ≤ K * ρ * ‖w.2 y - w'.2 y‖) →
      ∀ (B : ℝ) (l : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l →
      (∀ y, ‖w.1 y - w'.1 y‖ ≤ B * ρ ∧ ‖w.2 y - w'.2 y‖ ≤ B * ρ ∧ |l y| ≤ B ∧
        |orbitAdjoint he u w' (gaugeField he u (fun y => exp (I * l y)) w - w') y| ≤ B * ρ ^ 2) →
      ∀ y, ‖extendedSection (0, gaugeField he u (fun y => exp (I * l y)) w - w') y‖ ≤
        M * B * ρ := by
  obtain ⟨C, ρ₀, hC, h1⟩ := FrameHodge.exists_abs_le_of_codifferential_of_frameCurl he
  refine ⟨(2 * K + 1) + C * (2 * (1 + K * (2 * K + 1)) + K + 2), max 1 ρ₀, by positivity,
    fun ρ hρ w w' hw hw' hww B l hl hB y => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y).2.2.1
  set h := gaugeField he u (fun y => exp (I * l y)) w - w' with hh
  set N := 2 * (1 + K * (2 * K + 1)) + K + 2 with hN
  have hN1 : 0 ≤ K * (2 * K + 1) := by positivity
  have hN2 : 2 * B ≤ N * B := mul_le_mul_of_nonneg_right (by linarith) hB0
  have hN3 : 2 * (1 + K * (2 * K + 1)) * B ≤ N * B := mul_le_mul_of_nonneg_right (by linarith) hB0
  have hN4 : K * B ≤ N * B := mul_le_mul_of_nonneg_right (by linarith) hB0
  have h2 (y : Y) : ‖h.2 y‖ ≤ (2 * K + 1) * B * ρ := by
    refine (norm_gaugeField_exp_snd_sub_le hu0 l w w' y).trans ?_
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left (hB y).2.2.1 two_pos.le) (hww y).1
      (norm_nonneg _) (by positivity)
    linarith [(hB y).2.1]
  have h3 (y : Y) (k : Fin 3) : h.1 y k = w.1 y k - w'.1 y k - 2 * frameDeriv e k l y :=
    gaugeField_exp_fst_sub hl w w' y k
  have h4 := h1 ρ ((le_max_right _ _).trans hρ) h.1 (fun y => -2 * l y) (N * B) ?_
    (contMDiff_const.mul hl) fun y => ⟨?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · have h5 := norm_extendedSection_zero_le h y (h4 y)
    have h6 := h2 y
    linarith
  · refine contMDiff_pi_space.2 fun k => ?_
    simp only [h3]
    exact ((contMDiff_pi_space.1 hw.1 k).sub (contMDiff_pi_space.1 hw'.1 k)).sub
      (contMDiff_const.mul (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hl))
  · rw [abs_mul, abs_neg, abs_two]
    linarith [(hB y).2.2.1]
  · refine (abs_orbitAdjoint_le hu0 w' h y).2.trans ?_
    have h5 := mul_le_mul (hww y).2.1 (h2 y) (norm_nonneg _) (by positivity)
    have h6 := (hB y).2.2.2
    have h7 := mul_le_mul_of_nonneg_right hN3 (sq_nonneg ρ)
    linarith
  · have h5 : frameDeriv e k (fun y => -2 * l y) y = -2 * frameDeriv e k l y :=
      frameDeriv_clm_apply e k ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (hl.mdifferentiableAt (by simp))
    have h6 := (norm_le_pi_norm (w.1 y - w'.1 y) k).trans (hB y).1
    rw [Real.norm_eq_abs, Pi.sub_apply] at h6
    rw [h3, h5, neg_mul, sub_neg_eq_add, sub_add_cancel]
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ hρ0.le)
    linarith
  · have h5 : frameCurl he (fun l x => h.1 x l) k y =
        frameCurl he (fun l x => w.1 x l - w'.1 x l) k y := by
      simp only [h3]
      have h6 := frameCurl_add_mul (he := he) (c := fun x l => w.1 x l - w'.1 x l)
        (d := fun x k => frameDeriv e k l x) (hw.1.sub hw'.1) (contMDiff_pi_space.2 fun k =>
          contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hl) (-2) k y
      have h7 := frameCurl_frameDeriv he hl k y
      simp only [neg_mul, ← sub_eq_add_neg] at h6
      exact h6.trans (by rw [h7, mul_zero, sub_zero])
    rw [h5]
    have h6 := ((hww y).2.2 k).trans (mul_le_mul_of_nonneg_left (hB y).2.1 (by positivity))
    have h7 := mul_le_mul_of_nonneg_right hN4 (sq_nonneg ρ)
    linarith

variable [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **Gauge fixing near solutions** with vortices along closed orbits. -/
theorem exists_gaugeField_sub_le
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    {K R c ε : ℝ} (hK : 0 < K) (hR : 0 < R) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w w' : MonopoleFloer.Field Y, IsSmoothField w →
      IsSmoothField w' → (∀ y, ‖w.2 y‖ ≤ K * ρ ∧ ‖w'.2 y‖ ≤ K * ρ ∧ ∀ k,
        |frameCurl he (fun l x => w.1 x l - w'.1 x l) k y| ≤ K * ρ * ‖w.2 y - w'.2 y‖ ∧
        ∀ i, |frameDeriv e i (frameCurl he (fun l x => w.1 x l - w'.1 x l) k) y| ≤ K * ρ ^ 3) →
      (∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → c * ρ ≤ ‖w'.2 y‖) →
      (∀ y, ‖w.1 y - w'.1 y‖ ≤ δ * ρ ∧ ‖w.2 y - w'.2 y‖ ≤ δ * ρ) → ∀ η, 0 < η →
      ∃ l : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l ∧ ∀ y,
        ‖extendedSection (0, gaugeField he u (fun y => exp (I * l y)) w - w') y‖ ≤ ε * ρ ∧
        |orbitAdjoint he u w' (gaugeField he u (fun y => exp (I * l y)) w - w') y| ≤ η := by
  obtain ⟨M, hM, h1⟩ := exists_orbitAdjoint_le_mul he hu0 hK
  obtain ⟨N, ρ₁, hN, h2⟩ := exists_norm_extendedSection_gaugeField_sub_le he hu0 hK
  obtain ⟨C, ε₀, ρ₂, hε₀, h3⟩ := exists_orbitAdjoint_gaugeField_le (K := K) hd hn hu0 hR hc
  obtain ⟨θ, hθ, hθ1, hθ2, hθ3⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ M * θ ≤ ε₀ ∧
      N * ((M + |C| * M + 1) * θ) ≤ ε := by
    have hx {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT ha) fun _ h => h.2
    have hL : 0 < N * (M + |C| * M + 1) := by positivity
    have hx0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    obtain ⟨θ, h4, h5, h6, h7⟩ := (hx0.and ((hx one_pos).and
      ((hx (div_pos hε₀ hM)).and (hx (div_pos hε hL))))).exists
    refine ⟨θ, h4, h5, ?_, ?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hM).1 h6
    · rw [← mul_assoc, mul_comm]
      exact (le_div_iff₀ hL).1 h7
  refine ⟨θ ^ 2, max 1 (max ρ₁ ρ₂), by positivity, fun ρ hρ w w' hw hw' hww hcw hww' η hη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨f, hf, h4⟩ := h1 ρ hρ.1 w w' hw hw' hww θ hθ hθ1 hww'
  set w₁ := gaugeField he u (fun y => exp (I * f y)) w with hw₁
  have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => exp (I * f y)) ∈ gaugeGroup Y := by
    simpa [mul_comm] using exp_mem_gaugeGroup hf 1
  have hw₁s : IsSmoothField w₁ := isSmoothField_gaugeField hn (hg hf) hw
  have hw₁K (y : Y) : ‖w₁.2 y‖ ≤ K * ρ :=
    (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) ((hg hf).2 y) _).trans_le (hww y).1
  obtain ⟨l, hl, h5⟩ := h3 ρ hρ.2.2 w₁ w' hw₁s hw' (fun y => ⟨hw₁K y, (hww y).2.1⟩) hcw (M * θ) hθ2
    (fun y => ⟨(h4 y).2.1, (h4 y).2.2⟩) (min η θ) (lt_min hη hθ)
  have h6 : gaugeField he u (fun y => exp (I * l y)) w₁ =
      gaugeField he u (fun y => exp (I * (f y + l y : ℝ))) w := by
    rw [hw₁, gaugeField_gaugeField hu0 (hg hl) (hg hf)]
    refine congrArg (fun g => gaugeField he u g w) (funext fun y => ?_)
    rw [← Complex.exp_add, ← mul_add, ofReal_add]
  rw [h6] at h5
  refine ⟨_, hf.add hl, fun y => ⟨?_, (h5 y).2.trans (min_le_left _ _)⟩⟩
  refine (h2 ρ hρ.2.1 w w' hw hw' (fun y => ⟨(hww y).1, (hww y).2.1, fun k => ((hww y).2.2 k).1⟩)
    ((M + |C| * M + 1) * θ) _ (hf.add hl) (fun y => ?_) y).trans
      (mul_le_mul_of_nonneg_right hθ3 (by linarith))
  have hB1 : 0 ≤ M * θ := by positivity
  have hB2 : 0 ≤ |C| * M * θ := by positivity
  have hB3 : θ ≤ (M + |C| * M + 1) * θ := by linarith
  have hθ4 : θ ^ 2 ≤ (M + |C| * M + 1) * θ := (by nlinarith : θ ^ 2 ≤ θ).trans hB3
  have hρ0 : 0 ≤ ρ := by linarith
  refine ⟨(hww' y).1.trans (mul_le_mul_of_nonneg_right hθ4 hρ0),
    (hww' y).2.trans (mul_le_mul_of_nonneg_right hθ4 hρ0), ?_, ?_⟩
  · have h7 := (h5 y).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hB1)
    refine (abs_add_le _ _).trans ((add_le_add (h4 y).1 h7).trans ?_)
    linarith
  · refine (h5 y).2.trans ((min_le_right _ _).trans (hB3.trans ?_))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ.1)

end SeibergWitten.VortexLine
