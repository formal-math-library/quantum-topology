/-
The derivative of the spinor of a solution in the mean, for a perturbation with zeros.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Rotation
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature

/-!
# The derivative of the spinor in the mean, for a perturbation with zeros

Let `φ` be the spinor of a solution on a closed three-manifold with the perturbation `r v - b` for
large `r`, where the field `v` may vanish along curves, and let `ξ` be the vector of `φ`.  We bound
the integral of `|∇ φ|² / (|v|² + r ^ (-2/3)) ^ (3/8)` by that of `r |ξ - v|`.

## Main results

* `SeibergWitten.LargeField.exists_integral_gradientNorm_sq_div_le_family`: the bound, with one
  constant for a smooth family.
-/

open scoped ContDiff Quaternion
open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The square of the length of a spinor is the length of its vector. -/
theorem abs_norm_sq_sub_sqrt_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    |‖φ‖ ^ 2 - √(v ⬝ᵥ v)| ≤ 2 * ‖spinorVector n φ - v‖ := by
  have h1 : ‖imQ (spinorVector n φ)‖ = ‖φ‖ ^ 2 := by
    rw [imQ_spinorVector, norm_mul, norm_mul, norm_imQ hn, norm_star]
    ring
  have h2 : imQ (spinorVector n φ) - imQ v = imQ (spinorVector n φ - v) := (map_sub imQCLM _ _).symm
  rw [← h1, ← norm_imQ_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [h2]
  exact norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (spinorVector n φ - v) k

/-- The inequality behind the bound of `∇ φ` in the mean: `N`, `G` are the lengths of the spinor and
of its derivative, `w q` is the weight, `h` is the Laplacian of `N ^ 2`, and `S`, `T` are the terms
with its first derivatives. -/
theorem weight_mul_sq_le {K C D c m r w q N G v X S T h : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hw : 0 < w) (hq : 0 ≤ q) (hNw : N ^ 2 ≤ c * w) (hm : w ^ 2 * q ≤ m)
    (hh : G ^ 2 + (r * (N ^ 2 - v) - K) * N ^ 2 ≤ h) (hX : |N ^ 2 - v| ≤ 2 * X)
    (hS : |S| ≤ 6 * (C * q) * (N * G)) (hT : |T| ≤ 6 * D * (N * G)) :
    w * q * G ^ 2 ≤ 2 * (S + w * q * (h + T)) + 72 * C ^ 2 * c * q +
      (72 * D ^ 2 + 2 * K) * c * m + 4 * c * m * (r * X) := by
  have hwq : 0 ≤ w * q := by positivity
  have hX0 : 0 ≤ X := by linarith [abs_nonneg (N ^ 2 - v)]
  have hm' := mul_le_mul_of_nonneg_left hm hc
  have h0 : w * q * N ^ 2 ≤ c * m := by linarith [mul_le_mul_of_nonneg_left hNw hwq]
  have h1 : -(w * q * G ^ 2 / 4 + 36 * C ^ 2 * c * q) ≤ S := by
    have h2 : 6 * C * (N * G) ≤ w * G ^ 2 / 4 + 36 * C ^ 2 * c := by
      refine le_of_mul_le_mul_left ?_ hw
      have h3 := mul_le_mul_of_nonneg_left hNw (by positivity : 0 ≤ 36 * C ^ 2)
      nlinarith [sq_nonneg (w * G / 2 - 6 * C * N)]
    have h3 := mul_le_mul_of_nonneg_left h2 hq
    linarith [neg_le_of_abs_le hS]
  have h2 : -(w * q * G ^ 2 / 4 + 36 * D ^ 2 * (c * m)) ≤ w * q * T := by
    have h3 : 6 * D * (N * G) ≤ G ^ 2 / 4 + 36 * D ^ 2 * N ^ 2 := by
      nlinarith [sq_nonneg (G / 2 - 6 * D * N)]
    have h4 := mul_le_mul_of_nonneg_left (h3.trans' (hT.trans' (neg_le_abs T))) hwq
    have h5 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 36 * D ^ 2)
    linarith
  have h3 : w * q * G ^ 2 - 2 * (c * m) * (r * X) - K * (c * m) ≤ w * q * h := by
    have h4 : -(r * (2 * X)) ≤ r * (N ^ 2 - v) := by
      have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hX) hr
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ w * q * N ^ 2)
    have h6 := mul_le_mul_of_nonneg_left hh hwq
    have h7 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * (r * X))
    have h8 := mul_le_mul_of_nonneg_left h0 hK
    linarith
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The derivative of the spinor in the mean**, with a weight near the zeros and one constant for
a smooth family. -/
theorem exists_integral_gradientNorm_sq_div_le_family {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {Ω : Set Λ} {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
    {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
    (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
    (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
    (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)
    (hvol : ∃ C, ∀ p ∈ Ω, ∀ ε > 0,
      (frameVolume (e p)).real {y | √(v p y ⬝ᵥ v p y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x, IsPath (he p) (u p) (v p) (b p) r (fun _ => x) →
      ∫ y, gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 /
          (v p y ⬝ᵥ v p y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ) ∂frameVolume (e p) ≤
        κ * (∫ y, r * ‖spinorVector (direction (he p) (u p) y) (x.2 y) - v p y‖
          ∂frameVolume (e p) + 1) := by
  obtain ⟨A', hA'⟩ := hvol
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le_sqrt_family hE hdir hn hΩ hv hb
  obtain ⟨K, hK, h₂⟩ := exists_gradientNorm_sq_add_le (v := v) hE hdir hn hΩ hb
  obtain ⟨C, hC, hW⟩ := exists_pathLaplacian_sqrt_le hE hΩ hv he
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ =>
    (show IsSmoothFunctionFamily fun p y => imQ (v p y) from imQCLM.contMDiff.comp hv)
  obtain ⟨D, hD, hdD⟩ := exists_norm_le_of_isCompact hΩ fun i : Fin 3 =>
    (show IsSmoothFunctionFamily fun p => frameDivergence (he p) i from
      .sum fun j => hE.structureFunction he j i j)
  obtain ⟨M, hM, hMe⟩ := hE.exists_frameVolume_le he hΩ
  set A := |A'|
  have hA (p) (hp : p ∈ Ω) (ε : ℝ) (hε : 0 < ε) :
      (frameVolume (e p)).real {y | √(v p y ⬝ᵥ v p y) ≤ ε} ≤ A * ε ^ 2 :=
    (hA' p hp ε hε).trans (mul_le_mul_of_nonneg_right (le_abs_self A') (sq_nonneg ε))
  set c := 1 + κ₁
  set m := V + 2
  refine ⟨72 * C ^ 2 * c * (M + A * 7) + (72 * D ^ 2 + 2 * K) * c * m * M + 4 * c * m,
    by positivity, fun p hp r hr x hx => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume (he p)
  have hvs := hv.contMDiff p
  have hr0 : 0 < r := by linarith
  set s := r ^ (-(1 / 3) : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hs2 : s ^ 2 = r ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have hvv (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  set w : Y → ℝ := fun y => √(v p y ⬝ᵥ v p y + s ^ 2) with hw
  have hw0 (y : Y) : 0 < w y := Real.sqrt_pos.2 (by linarith [hvv y, pow_pos hs 2])
  have hw2 (y : Y) : w y ^ 2 = v p y ⬝ᵥ v p y + s ^ 2 := Real.sq_sqrt (by positivity [hvv y])
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := contMDiff_sqrt hvs hs
  set q : Y → ℝ := fun y => w y ^ (-(7 / 4) : ℝ) with hq
  have hq0 (y : Y) : 0 ≤ q y := Real.rpow_nonneg (hw0 y).le _
  have hwq (y : Y) : w y * q y = w y ^ (-(3 / 4) : ℝ) := by
    rw [hq, mul_comm, ← Real.rpow_add_one (hw0 y).ne']
    norm_num
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => w y * q y := by
    simp only [hwq]
    exact fun y => (Real.contDiffAt_rpow_const_of_ne (hw0 y).ne').contMDiffAt.comp y (hws y)
  have hm (y : Y) : w y ^ 2 * q y ≤ m := by
    have h3 : w y ^ 2 * q y = w y ^ (1 / 4 : ℝ) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_add (hw0 y)]
      norm_num
    have h4 : w y ≤ V + 1 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have h5 : √(v p y ⬝ᵥ v p y) ≤ V := norm_imQ_eq (v p y) ▸ hvV () p hp y
      have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      rw [Real.sq_sqrt (hvv y)] at h6
      rw [hw2]
      nlinarith
    rw [h3]
    rcases le_total (w y) 1 with h5 | h5
    · exact (Real.rpow_le_one (hw0 y).le h5 (by norm_num)).trans (by linarith)
    · refine (Real.rpow_le_rpow_of_exponent_le h5 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans ?_
      rw [Real.rpow_one]
      linarith
  have hψ' (i : Fin 3) (y : Y) : |frameDeriv (e p) i (fun y => w y * q y) y| ≤ C * q y := by
    have h3 := FlowAsymptotics.frameDeriv_comp_real (e := e p) i
      ((hws y).mdifferentiableAt (by simp)) (Real.hasDerivAt_rpow_const (p := -(3 / 4))
        (.inl (hw0 y).ne'))
    simp only [hwq]
    rw [h3, smul_eq_mul, abs_mul]
    refine mul_le_mul ((hW p hp s hs w rfl 0 y).1 (some i)) ?_ (abs_nonneg _) hC
    rw [abs_mul, show (-(3 / 4) - 1 : ℝ) = -(7 / 4) by norm_num, abs_of_nonneg (hq0 y)]
    refine mul_le_of_le_one_left (hq0 y) ?_
    rw [abs_neg, abs_of_pos] <;> norm_num
  obtain ⟨hxs, -, -⟩ := isPath_const_iff.1 hx
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ => hxs.2.continuous
  set f : Y → ℝ := fun y => ‖x.2 y‖ ^ 2
  have hd {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (i : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv (e p) i g) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn (he p) i) hg
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := (isSmoothFunctionFamily_norm_sq hφ).contMDiff 0
  obtain ⟨i1, i2⟩ := integral_sum_frameDeriv_mul_eq_neg (he p)
    (c := fun y i => frameDeriv (e p) i f y) (fun i => (hd hf i).of_le (by simp)) hψs
    (.of_compactSpace _)
  have ha : IsSmoothFunctionFamily fun _ : ℝ => x.1 := hx.smooth.1
  have hG : Continuous fun y => gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 :=
    ((isSmoothFunctionFamily_gradientNorm_sq (hdir p) ha hφ).contMDiff 0).continuous
  set G : Y → ℝ := gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) 0
  set ξ : Y → Fin 3 → ℝ := fun y => spinorVector (direction (he p) (u p) y) (x.2 y)
  have h3 (y : Y) : w y * q y * G y ^ 2 ≤
      2 * (∑ i, frameDeriv (e p) i (fun y => w y * q y) y * frameDeriv (e p) i f y +
        w y * q y * ∑ i, (frameDeriv (e p) i (frameDeriv (e p) i f) y +
          frameDivergence (he p) i y * frameDeriv (e p) i f y)) +
      (72 * C ^ 2 * c * q y + (72 * D ^ 2 + 2 * K) * c * m + 4 * c * m * (r * ‖ξ y - v p y‖)) := by
    have h4 := h₁ p hp r hr _ B hx (fun _ => hB ()) 0 y
    have h5 := h₂ p hp r _ hr0.le hx 0 y
    rw [pathLaplacian_const] at h5
    have h6 (i : Fin 3) : |frameDeriv (e p) i f y| ≤ 2 * (‖x.2 y‖ * G y) :=
      abs_pathDeriv_norm_sq_le (a := fun _ => x.1) (hdir p) (hn p) hφ (some i) 0 y
    have hN : ‖x.2 y‖ ^ 2 ≤ c * w y := by
      have h7 : √(v p y ⬝ᵥ v p y) ≤ w y := Real.sqrt_le_sqrt (by nlinarith)
      have h8 : κ₁ * s ≤ κ₁ * w y := by
        gcongr
        exact Real.le_sqrt_of_sq_le (by linarith [hvv y])
      linarith
    have hsum {g : Fin 3 → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i, |g i| ≤ B) :
        |∑ i, g i * frameDeriv (e p) i f y| ≤ 6 * B * (‖x.2 y‖ * G y) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        (abs_mul _ _).trans_le (mul_le_mul (hg i) (h6 i) (abs_nonneg _) hB)).trans_eq ?_)
      simp
      ring
    have h7 := weight_mul_sq_le hK (by positivity : 0 ≤ c) hr0.le (hw0 y) (hq0 y) hN (hm y) h5
      (abs_norm_sq_sub_sqrt_le (hn p y) (x.2 y) (v p y))
      (hsum (mul_nonneg hC (hq0 y)) fun i => hψ' i y) (hsum hD fun i => hdD i p hp y)
    rw [Finset.sum_add_distrib]
    linarith
  have hqc : Continuous q := hws.continuous.rpow_const fun y => .inl (hw0 y).ne'
  have hξ : Continuous ξ := continuous_pi fun k =>
    ((isSmoothFunctionFamily_spinorVector (hdir p) hφ k).contMDiff 0).continuous
  have i3 : Integrable (fun y => w y * q y * ∑ i, (frameDeriv (e p) i (frameDeriv (e p) i f) y +
      frameDivergence (he p) i y * frameDeriv (e p) i f y)) (frameVolume (e p)) :=
    integrable_frameVolume (he p) (hψs.continuous.mul (continuous_finsetSum _ fun i _ =>
      (hd (hd hf i) i).continuous.add
        ((continuous_frameDivergence (he p) i).mul (hd hf i).continuous)))
  have i4 : Integrable q (frameVolume (e p)) := integrable_frameVolume (he p) hqc
  have i5 : Integrable (fun y => r * ‖ξ y - v p y‖) (frameVolume (e p)) :=
    integrable_frameVolume (he p) ((hξ.sub hvs.continuous).norm.const_mul r)
  have i6 : ∫ y, q y ∂frameVolume (e p) ≤ M + A * 7 := by
    have h4 := integral_rpow_neg_le (hvs.continuous.dotProduct hvs.continuous).sqrt.measurable
      (hA p hp) (p := 7 / 8) (by norm_num) (by norm_num) hs
    norm_num at h4
    refine Eq.trans_le (integral_congr_ae (.of_forall fun y => ?_))
      (h4.trans (by linarith [hMe p hp]))
    simp only [hq]
    rw [Real.sq_sqrt (hvv y), ← hw2, ← Real.rpow_natCast, ← Real.rpow_mul (hw0 y).le]
    norm_num
  have h4 := integral_mono (integrable_frameVolume (he p) (hψs.continuous.mul hG))
    (((i1.fun_add i3).const_mul 2).fun_add (((i4.const_mul (72 * C ^ 2 * c)).fun_add
      (integrable_const ((72 * D ^ 2 + 2 * K) * c * m))).fun_add (i5.const_mul (4 * c * m)))) h3
  rw [integral_add ((i1.fun_add i3).const_mul 2) (((i4.const_mul (72 * C ^ 2 * c)).fun_add
      (integrable_const ((72 * D ^ 2 + 2 * K) * c * m))).fun_add (i5.const_mul (4 * c * m))),
    integral_const_mul, integral_add i1 i3, i2, neg_add_cancel, mul_zero, zero_add,
    integral_add ((i4.const_mul (72 * C ^ 2 * c)).fun_add
      (integrable_const ((72 * D ^ 2 + 2 * K) * c * m))) (i5.const_mul (4 * c * m)),
    integral_add (i4.const_mul (72 * C ^ 2 * c)) (integrable_const _),
    integral_const_mul (72 * C ^ 2 * c), integral_const_mul (4 * c * m), integral_const,
    smul_eq_mul] at h4
  refine Eq.trans_le (integral_congr_ae (.of_forall fun y => ?_)) (h4.trans ?_)
  · simp only [Pi.mul_apply]
    rw [← hs2, ← hw2, hwq, ← Real.rpow_natCast (w y), ← Real.rpow_mul (hw0 y).le, div_eq_inv_mul,
      ← Real.rpow_neg (hw0 y).le]
    norm_num
  · have h5 : 0 ≤ ∫ y, r * ‖ξ y - v p y‖ ∂frameVolume (e p) :=
      integral_nonneg fun y => by positivity
    have h6 := mul_le_mul_of_nonneg_left i6 (by positivity : 0 ≤ 72 * C ^ 2 * c)
    have h7 : 0 ≤ (72 * C ^ 2 * c * (M + A * 7) + (72 * D ^ 2 + 2 * K) * c * m * M) *
      ∫ y, r * ‖ξ y - v p y‖ ∂frameVolume (e p) := mul_nonneg (by positivity) h5
    have h8 : 0 ≤ 4 * c * m := by positivity
    have h9 := mul_le_mul_of_nonneg_left (hMe p hp)
      (by positivity : 0 ≤ (72 * D ^ 2 + 2 * K) * c * m)
    change _ ≤ _ * (∫ y, r * ‖ξ y - v p y‖ ∂frameVolume (e p) + 1)
    linarith

/-- **The derivative of the spinor in the mean**, with a weight near the zeros. -/
theorem exists_integral_gradientNorm_sq_div_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hvol : ∃ C, ∀ ε > 0, (frameVolume e).real {y | √(v y ⬝ᵥ v y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ κ, 0 < κ ∧ ∀ r, 1 ≤ r → ∀ x, IsPath he u v b r (fun _ => x) →
      ∫ y, gradientNorm he u (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 /
          (v y ⬝ᵥ v y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ) ∂frameVolume e ≤
        κ * (∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e + 1) := by
  obtain ⟨C, hC⟩ := hvol
  obtain ⟨κ, hκ, h⟩ := exists_integral_gradientNorm_sq_div_le_family (Λ := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (isSmoothFunctionFamily_const hb) ⟨C, fun _ _ => hC⟩
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField
