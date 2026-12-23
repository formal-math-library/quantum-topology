/-
Bounds for the derivatives of the spinor of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Bounds
import Canon.Lemmas.SeibergWitten.LargeField.GradientLaplacian
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bounds for the derivatives of the spinor

Let `φ = α + β` be the spinor of a solution with the perturbation `r v - b` whose curvature is
bounded by a multiple of `r`.  The maximum principle shows that `|∇ φ|² ≤ κ r (1 - |α|² + κ / r)`
and that `|∇ β|` is bounded.  The constants are the same for all structures of a smooth family with
parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_le_pathLaplacian_gradient_add`: the inequality behind the bound
  of `∇ β`, at a point.
* `SeibergWitten.LargeField.exists_gradientNorm_sq_spinor_le`: the bound of `∇ φ`.
* `SeibergWitten.LargeField.exists_gradientNorm_betaPath_le`: the bound of `∇ β`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the bound of `∇ β`: `N`, `G`, `H` are the lengths of the spinor and of its
derivatives, `s`, `B` those of `β`, and `w`, `x`, `y` are the Laplacians of `G ^ 2`, `B ^ 2`,
`s ^ 2`. -/
theorem le_of_gradient_bounds {K C D p q r N G H s A B w x y : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 1 ≤ r) (hN : 0 ≤ N) (hs : 0 ≤ s)
    (hN2 : N ^ 2 ≤ 2) (hsN : s ≤ N) (hA : A ≤ G + B) (hps : r * s ^ 2 ≤ p) (hqG : G ^ 2 / r ≤ q)
    (hw : H ^ 2 - D * r * (G ^ 2 + 1) ≤ w)
    (hx : -((H ^ 2 + G ^ 2) / r) - C * r * (B ^ 2 + 1 + (G * s) ^ 2) ≤ x)
    (hy : |y - (2 * B ^ 2 + r * (N ^ 2 + 1) * s ^ 2)| ≤ K * s * (N + A + B)) :
    r * (B ^ 2 - (q + C * (1 + p * q) + D * (q + 1) +
      (C + 1) * (2 * K + (K ^ 2 + p * q) / 2 + 2 * K ^ 2))) ≤ x + w / r + (C + 1) * (r * y) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : (G * s) ^ 2 ≤ p * q := by
    have h2 : (G * s) ^ 2 = r * s ^ 2 * (G ^ 2 / r) := by field_simp
    rw [h2]
    exact mul_le_mul hps hqG (by positivity) hp
  have h2 : H ^ 2 / r - D * (q + 1) * r ≤ w / r := by
    have h3 : (H ^ 2 - D * r * (G ^ 2 + 1)) / r ≤ w / r := div_le_div_of_nonneg_right hw hr0.le
    have h4 : (H ^ 2 - D * r * (G ^ 2 + 1)) / r = H ^ 2 / r - D * (G ^ 2 + 1) := by field_simp
    have h5 : G ^ 2 + 1 ≤ (q + 1) * r := by linarith [(div_le_iff₀ hr0).1 hqG]
    linarith [mul_le_mul_of_nonneg_left h5 hD]
  have h3 : B ^ 2 - (2 * K + (K ^ 2 + p * q) / 2 + 2 * K ^ 2) ≤ y := by
    have h4 : K * (s * N) ≤ K * 2 := by gcongr; nlinarith
    have h5 : K * (s * G) ≤ (K ^ 2 + p * q) / 2 := by linarith [sq_nonneg (K - G * s)]
    have h6 : K * (s * (2 * B)) ≤ B ^ 2 + 2 * K ^ 2 := by
      have h7 : K ^ 2 * s ^ 2 ≤ K ^ 2 * 2 := by gcongr; exact (pow_le_pow_left₀ hs hsN _).trans hN2
      linarith [sq_nonneg (B - K * s)]
    have h7 : K * s * (N + A + B) ≤ K * s * (N + (G + B) + B) := by gcongr
    have h8 : 0 ≤ r * (N ^ 2 + 1) * s ^ 2 := by positivity
    linarith [(abs_le.1 hy).1]
  have h4 : (C + 1) * (r * (B ^ 2 - (2 * K + (K ^ 2 + p * q) / 2 + 2 * K ^ 2))) ≤
      (C + 1) * (r * y) := by gcongr
  have h5 : C * r * (B ^ 2 + 1 + (G * s) ^ 2) ≤ C * r * (B ^ 2 + 1 + p * q) := by gcongr
  have h6 : q ≤ q * r := le_mul_of_one_le_right hq hr
  rw [add_div] at hx
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hM hv hv1 hb in
/-- **The bound of the derivative of the spinor.** -/
theorem exists_gradientNorm_sq_spinor_le {L : ℝ} (hL : 0 ≤ L) : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r,
    κ ≤ r → ∀ z B, IsPath (he w) (u w) (v w) (b w) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y, gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k| ≤ L * r) → ∀ t y,
      gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / r ≤
        κ * (1 - ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 + κ / r) := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨l, hl, h'⟩ := exists_norm_sq_spinor_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨C, hC, hG⟩ := exists_le_pathLaplacian_gradient_spinor hE hdir hn hM hv hb hL
  set c := 1 / (16 * (C + 1))
  have hc : 0 < c := by positivity
  have hcC : c * (C + 1) = 1 / 16 := by
    simp only [c]
    field_simp
  set k := 2 * K ^ 2 + 1
  set k' := 9 * K ^ 2 + 9 / 2 * k * K + 9 / 8 * k * K ^ 2 + 9 / 4 * k ^ 2 * K ^ 2 + k * l + 2
  have hk : 0 ≤ k := by positivity
  have hk' : 0 < k' := by positivity
  refine ⟨k / c + k' / c + l + K ^ 2 + 1, by positivity, fun w hw r hr z B hz hB hGB hF t y => ?_⟩
  have hvw := hv.contMDiff w
  have hkc : 0 ≤ k / c + k' / c := by positivity
  have hK2 := sq_nonneg K
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (hdir w) hvw hz.smooth)
  have hβ := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (hdir w) hvw hz.smooth)
  have hs (c : ℝ) {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f) :
      IsSmoothFunctionFamily fun t y => c * f t y := hf.const_smul c
  have hN (t : ℝ) (y : Y) := norm_sq_spinor_eq (z := z) (hn w) (hv1 w) t y
  have hc' : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k + k' / r := contMDiff_const
  have hg : IsSmoothFunctionFamily fun t y =>
      gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 :=
    isSmoothFunctionFamily_gradientNorm_sq (hdir w) hz.smooth.1 hz.smooth.2
  have key : r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 +
      k * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 +
      c / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 -
        (k + k' / r) ≤ 0 := by
    refine nonpos_of_le_pathLaplacian (he w)
      ((((hs r hβ).add (hs k hα)).add (hs (c / r) hg)).sub hc')
      (B := (r + k + c / r) * B ^ 2) (fun t y => ?_) (c := 1 / 2) (by norm_num)
      (fun t y h0 => ?_) t y
    · have h1 := hN t y
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB t y) 2
      have h3 := pow_le_pow_left₀ (gradientNorm_nonneg _ _) (hGB t y) 2
      have h4 : r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ r * B ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖alphaPath (he w) (u w) (v w) z t y‖])
          hr0.le
      have h5 : k * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ k * B ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖betaPath (he w) (u w) (v w) z t y‖]) hk
      have h6 := mul_le_mul_of_nonneg_left h3 (div_pos hc hr0).le
      have h7 : 0 ≤ k' / r := by positivity
      linarith
    · obtain ⟨h1, h2⟩ := h w hw r z t y (hz.isPathAt t y)
      rw [pathLaplacian_sub (he w) (((hs r hβ).add (hs k hα)).add (hs (c / r) hg)) hc',
        pathLaplacian_add (he w) ((hs r hβ).add (hs k hα)) (hs (c / r) hg),
        pathLaplacian_add (he w) (hs r hβ) (hs k hα),
        pathLaplacian_time (fun _ => k + k' / r), deriv_const', deriv_const, sub_zero,
        pathLaplacian_const_mul (he w) hβ, pathLaplacian_const_mul (he w) hα,
        pathLaplacian_const_mul (he w) hg]
      have hN1 := h' w hw r hr0 z B hz hB t y
      have hN2 : ‖(z t).2 y‖ ^ 2 ≤ 2 := by
        have : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
        linarith
      have h3 := hG w hw r hr1 z t y (hz.isPathAt t y) hN2 (hF t y)
      have h4 := gradientNorm_add_le (he := he w) (u := u w) (a := fun t => (z t).1)
        (isSmoothFunctionFamily_alphaPath (hdir w) hvw hz.smooth)
        (isSmoothFunctionFamily_betaPath (hdir w) hvw hz.smooth) t y
      simp only [alphaPath_add_betaPath] at h4
      set G := gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y
      have h0' : k * (1 - ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2) + k' / r <
          r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 + c * G ^ 2 / r := by
        rw [mul_div_right_comm]
        linarith
      have h5 := one_add_le_of_beta_bounds (k := k) (k' := k') (p := c * G ^ 2) hK hl.le hk le_rfl
        hr1 (by linarith) (by linarith) (norm_nonneg _) (norm_nonneg _) (gradientNorm_nonneg _ _)
        (gradientNorm_nonneg _ _) (by positivity) (hN t y) hN1 h1 h2 h0'
      set A := gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y
      set D := gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y
      have h6 : -(c * C * (G ^ 2 + 1)) ≤
          c / r * pathLaplacian (e w) (fun t y =>
            gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) t y := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (div_pos hc hr0).le)
        have h7 (x : ℝ) : c / r * (x - C * r * (G ^ 2 + 1)) = c / r * x - c * C * (G ^ 2 + 1) := by
          field_simp
        rw [h7]
        exact le_sub_iff_add_le'.2 (by rw [add_neg_cancel]; positivity)
      have h7 : G ^ 2 ≤ 2 * (A ^ 2 + D ^ 2) :=
        (pow_le_pow_left₀ (gradientNorm_nonneg _ _) h4 2).trans (by linarith [sq_nonneg (A - D)])
      have h8 : D ^ 2 ≤ r * D ^ 2 := le_mul_of_one_le_left (sq_nonneg D) hr1
      have h9 : (3 * c + c * C) * G ^ 2 ≤ 3 / 16 * (2 * (A ^ 2 + D ^ 2)) :=
        mul_le_mul (by linarith [mul_nonneg hc.le hC]) h7 (sq_nonneg G) (by norm_num)
      have h10 : (k - 2 * K ^ 2) * A ^ 2 = A ^ 2 := by simp [k]
      linarith [sq_nonneg A, sq_nonneg D, mul_nonneg (half_pos hr0).le (sub_pos.2 h0').le]
  refine le_mul_add_div_of_le (k := k / c) (k' := k' / c) (l := l) hr0 (by positivity)
    (by positivity) hl.le ?_ (add_le_add (le_add_of_nonneg_right hK2) (by norm_num)) ?_
  · linarith [hN t y, h' w hw r hr0 z B hz hB t y, sq_nonneg ‖betaPath (he w) (u w) (v w) z t y‖]
  · refine le_of_mul_le_mul_left ?_ hc
    have h1 : 0 ≤ r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 := by positivity
    have h2 (x : ℝ) : c * (k / c * x + k' / c / r) = k * x + k' / r := by field_simp
    rw [h2, ← mul_div_assoc, mul_div_right_comm]
    linarith

omit [T2Space Y] in
include hE hdir hn hM hv hv1 in
/-- The derivatives of the parts of the spinor are bounded by those of the spinor. -/
theorem exists_gradientNorm_parts_le : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ z,
    MonopoleFloer.IsSmoothFamily z → ∀ t y,
      gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y ≤
        gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y + K * ‖(z t).2 y‖ ∧
      gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y ≤
        gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y + K * ‖(z t).2 y‖ := by
  have hV' : IsSmoothFunctionFamily fun w y => imQ (v w y) := hv.clm_comp imQCLM
  obtain ⟨K, hK, hVK⟩ := exists_norm_le_of_isCompact hM (hE.unitDeriv he hV')
  refine ⟨4 * K, by positivity, fun w hw z hz t y => ?_⟩
  have hV := hV'.contMDiff w
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hvφ : IsSmoothFunctionFamily fun t y => imQ (v w y) * (z t).2 y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const hV) hφ
  have hvφn : IsSmoothFunctionFamily
      fun t y => imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hvφ
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir w)))
  have hG := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  have h0 {s : ℝ} (hs : |s| = 1) : gradientNorm (he w) (u w) (fun t => (z t).1) (fun t y =>
      (1 / 2 : ℝ) • (z t).2 y +
        (s / 2) • (imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y))) t y ≤
      gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y +
        4 * K * ‖(z t).2 y‖ := by
    have h1 (i : Option (Fin 3)) : ‖covariantPath (he w) (u w) (fun t => (z t).1) i (fun t y =>
        (1 / 2 : ℝ) • (z t).2 y +
          (s / 2) • (imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y))) t y‖ ≤
        ‖covariantPath (he w) (u w) (fun t => (z t).1) i (fun t => (z t).2) t y‖ +
          K * ‖(z t).2 y‖ := by
      rw [covariantPath_add i (hφ.const_smul _) (hvφn.const_smul _),
        covariantPath_const_smul _ i hφ, covariantPath_const_smul _ i hvφn,
        covariantPath_mul_direction (hdir w) (hn w) i hvφ,
        covariantPath_mul_left i hV hφ]
      refine (norm_add_le _ _).trans ?_
      have h2 := norm_add_le (unitDeriv (he w) i (fun y => imQ (v w y)) y * (z t).2 y)
        (imQ (v w y) * covariantPath (he w) (u w) (fun t => (z t).1) i (fun t => (z t).2) t y)
      rw [norm_mul, norm_mul, norm_imQ (hv1 w y), one_mul] at h2
      rw [norm_smul, norm_smul, norm_mul, norm_imQ (hn w y), mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_div s, hs, abs_two, abs_of_pos one_half_pos]
      have h3 := mul_le_mul_of_nonneg_right (hVK i w hw y) (norm_nonneg ((z t).2 y))
      have h4 := mul_nonneg hK (norm_nonneg ((z t).2 y))
      linarith
    have h2 : 0 ≤ K * ‖(z t).2 y‖ := by positivity
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [gradientNorm_sq]
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans ?_
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => norm_covariantPath_le (he := he w)
      (u := u w) (a := fun t => (z t).1) (f := fun t => (z t).2) i t y
    simp only [add_sq, Finset.sum_add_distrib, ← gradientNorm_sq, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul] at h3 ⊢
    push_cast at h3 ⊢
    nlinarith
  constructor
  · have h1 : alphaPath (he w) (u w) (v w) z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
        (-1 / 2 : ℝ) • (imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y)) := by
      funext t y
      rw [alphaPath, alphaPart]
      module
    rw [h1]
    exact h0 (by simp)
  · have h1 : betaPath (he w) (u w) (v w) z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
        (1 / 2 : ℝ) • (imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y)) := by
      funext t y
      rw [betaPath, betaPart]
      module
    rw [h1]
    exact h0 (by simp)

include hE hdir hn hM hv hv1 hb in
/-- **The inequality behind the bound of `∇ β`.**  The function `|∇ β|² + |∇ φ|² / r + C r |β|²` is
a subsolution where it is large, if `r |β|²`, `|∇ φ|² / r` and the curvature are bounded. -/
theorem exists_le_pathLaplacian_gradient_add {L p q : ℝ} (hL : 0 ≤ L) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ C Q, 0 ≤ C ∧ 0 ≤ Q ∧ ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ z t y,
      IsPathAt (he w) (u w) (v w) (b w) r z t y → ‖(z t).2 y‖ ^ 2 ≤ 2 →
      r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ p →
      1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤ q →
      (∀ k, |MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k| ≤ L * r) →
      r * (gradientNorm (he w) (u w) (fun t => (z t).1)
          (betaPath (he w) (u w) (v w) z) t y ^ 2 - Q) ≤
        pathLaplacian (e w) (fun t y =>
          gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y ^ 2 +
          1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
          C * r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2) t y := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨D, hD, hDG⟩ := exists_le_pathLaplacian_gradient_spinor hE hdir hn hM hv hb hL
  obtain ⟨C, hC, hCB⟩ := exists_le_pathLaplacian_gradient_betaPath hE hdir hn hM hv hb hv1 hL
  refine ⟨C + 1, q + C * (1 + p * q) + D * (q + 1) +
    (C + 1) * (2 * K + (K ^ 2 + p * q) / 2 + 2 * K ^ 2), by positivity, by positivity,
    fun w hw r hr z t y hz hN2 hs hg hF => ?_⟩
  have hvw := hv.contMDiff w
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hβs := isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) hvw hz.smooth
  have hβ2 := isSmoothFunctionFamily_norm_sq hβs
  have f1 := isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hβs
  have f2 := isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hφ
  have f3 : IsSmoothFunctionFamily fun t y =>
      1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 :=
    f2.const_smul (1 / r)
  have f4 : IsSmoothFunctionFamily
      fun t y => (C + 1) * r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 :=
    hβ2.const_smul ((C + 1) * r)
  rw [pathLaplacian_add (he w) (f1.add f3) f4, pathLaplacian_add (he w) f1 f3,
    pathLaplacian_const_mul (he w) f2, pathLaplacian_const_mul (he w) hβ2]
  have hsN : ‖betaPath (he w) (u w) (v w) z t y‖ ≤ ‖(z t).2 y‖ := abs_le_of_sq_le_sq' (by
    linarith [norm_sq_spinor_eq (z := z) (hn w) (hv1 w) t y,
      sq_nonneg ‖alphaPath (he w) (u w) (v w) z t y‖]) (norm_nonneg _) |>.2
  have hA := gradientNorm_sub_le (he := he w) (u := u w) (a := fun t => (z t).1) hφ hβs t y
  have hα : (fun t y => (z t).2 y - betaPath (he w) (u w) (v w) z t y) =
      alphaPath (he w) (u w) (v w) z :=
    funext fun t => funext fun y => sub_eq_of_eq_add (alphaPath_add_betaPath t y).symm
  rw [hα] at hA
  rw [one_div_mul_eq_div] at hg
  have h1 := le_of_gradient_bounds hK hC hD hp hq hr (norm_nonneg _) (norm_nonneg _) hN2 hsN hA hs
    hg (hDG w hw r hr z t y hz hN2 hF) (hCB w hw r hr z t y hz hN2 hF) (h w hw r z t y hz).2
  rwa [one_div_mul_eq_div, mul_assoc (C + 1)]

include hE hdir hn hM hv hv1 hb in
/-- **The bound of the derivative of `β`.** -/
theorem exists_gradientNorm_betaPath_le {L : ℝ} (hL : 0 ≤ L) : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r,
    κ ≤ r → ∀ z B, IsPath (he w) (u w) (v w) (b w) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y, gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k| ≤ L * r) → ∀ t y,
      gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y ^ 2 ≤ κ := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨p, hp, hβ⟩ := exists_norm_sq_betaPath_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨q, hq, hG⟩ := exists_gradientNorm_sq_spinor_le hE hdir hn hM hv hv1 hb hL
  obtain ⟨P, hP, hparts⟩ := exists_gradientNorm_parts_le hE hdir hn hM hv hv1
  obtain ⟨C, Q, hC, hQ, H⟩ := exists_le_pathLaplacian_gradient_add hE hdir hn hM hv hv1 hb hL
    (by positivity : 0 ≤ 2 * p) (by positivity : 0 ≤ 2 * q)
  refine ⟨Q + 1 + 2 * q + C * (2 * p) + l + p + q, by positivity,
    fun w hw r hr z B hz hB hGB hF t y => ?_⟩
  have hCp : 0 ≤ C * (2 * p) := by positivity
  have hvw := hv.contMDiff w
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hs (t : ℝ) (y : Y) : r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ 2 * p := by
    have h1 : p / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h2 := hβ w hw r (by linarith) z B hz hB t y
    have h3 : p * (1 - ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 + p / r) ≤ p * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖alphaPath (he w) (u w) (v w) z t y‖]) hp.le
    linarith
  have hg (t : ℝ) (y : Y) :
      1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤ 2 * q := by
    have h1 : q / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h2 := hG w hw r (by linarith) z B hz hB hGB hF t y
    have h3 : q * (1 - ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 + q / r) ≤ q * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖alphaPath (he w) (u w) (v w) z t y‖]) hq.le
    rw [one_div_mul_eq_div]
    linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hβs := isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) hvw hz.smooth
  have f1 := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hβs).add
    ((isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hφ).const_smul (1 / r))).add
      ((isSmoothFunctionFamily_norm_sq hβs).const_smul (C * r))
  have f2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => Q + 1 + 2 * q + C * (2 * p) :=
    contMDiff_const
  have hs' (t : ℝ) (y : Y) :
      C * r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ C * (2 * p) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs t y) hC
  have key := nonpos_of_le_pathLaplacian (he w) (f1.sub f2)
    (B := ((1 + P) * B) ^ 2 + 2 * q + C * (2 * p)) (fun t y => ?_) one_pos
    (fun t y h0 => ?_) t y
  · have h1 : 0 ≤
        1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 := by
      positivity
    have h2 : 0 ≤ C * r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 := by positivity
    simp only [smul_eq_mul] at key
    linarith
  · have h1 : gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y ^ 2 ≤
        ((1 + P) * B) ^ 2 := by
      refine pow_le_pow_left₀ (gradientNorm_nonneg _ _) ((hparts w hw z hz.smooth t y).2.trans ?_) 2
      linarith [hGB t y, mul_le_mul_of_nonneg_left (hB t y) hP]
    simp only [smul_eq_mul]
    linarith [hs' t y, hg t y]
  · have hN2 : ‖(z t).2 y‖ ^ 2 ≤ 2 := by
      have : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
      linarith [hN w hw r hr0 z B hz hB t y]
    rw [pathLaplacian_sub (he w) f1 f2, pathLaplacian_time (fun _ => Q + 1 + 2 * q + C * (2 * p)),
      deriv_const', deriv_const, sub_zero]
    refine le_trans ?_ (H w hw r hr1 z t y (hz.isPathAt t y) hN2 (hs t y) (hg t y) (hF t y))
    simp only [smul_eq_mul] at h0
    exact one_le_mul_of_one_le_of_one_le hr1 (by linarith [hs' t y, hg t y])

end SeibergWitten.LargeField
