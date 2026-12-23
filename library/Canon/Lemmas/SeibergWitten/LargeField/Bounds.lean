/-
Pointwise bounds of the spinor of a solution with a large perturbation.
-/
import Canon.Lemmas.SeibergWitten.LargeField.MaximumPrinciple
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# Pointwise bounds of the spinor

Let `φ = α + β` be the spinor of a solution with the perturbation `r v - b` for large `r`.  The
maximum principle shows that `|φ|² ≤ 1 + κ / r` and that `r |β|² ≤ κ (1 - |α|² + κ / r)`.  On a
cylinder the spinor has to be bounded.  For a smooth family of structures the constants are the same
for all parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_norm_sq_spinor_le`: the bound of the spinor.
* `SeibergWitten.LargeField.exists_norm_sq_betaPath_le`: the bound of the part `β`.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- The inequality behind the bound of the spinor: `N`, `m`, `s` are the lengths of the spinor and
of its parts, `A`, `B` those of the derivatives, `x`, `y` the Laplacians. -/
theorem one_le_of_spinor_bounds {K r N m s A B x y : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : N ^ 2 = m ^ 2 + s ^ 2)
    (hx : |x - (2 * A ^ 2 + r * (N ^ 2 - 1) * m ^ 2)| ≤ K * m * (N + A + B))
    (hy : |y - (2 * B ^ 2 + r * (N ^ 2 + 1) * s ^ 2)| ≤ K * s * (N + A + B))
    (h0 : 1 + (2 * K + 2 * K ^ 2 + 1) / r < N ^ 2) : 1 ≤ x + y := by
  have h1 : 2 * K + 2 * K ^ 2 + 1 < r * (N ^ 2 - 1) := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hr] at h0
    linarith
  have h2 : 1 < N ^ 2 := by
    have : 0 ≤ (2 * K + 2 * K ^ 2 + 1) / r := by positivity
    linarith
  have hmN : m ≤ N := abs_le_of_sq_le_sq' (by nlinarith) hN |>.2
  have hsN : s ≤ N := abs_le_of_sq_le_sq' (by nlinarith) hN |>.2
  have h3 : K * m * (N + A + B) + K * s * (N + A + B) ≤
      2 * K * N ^ 2 + 2 * K ^ 2 * N ^ 2 + A ^ 2 + B ^ 2 := by
    have h4 : K * (m + s) * (N + A + B) ≤ K * (2 * N) * (N + A + B) := by gcongr; linarith
    nlinarith [sq_nonneg (A - K * N), sq_nonneg (B - K * N)]
  have h5 : N ^ 2 ≤ N ^ 2 * (r * (N ^ 2 - 1) - 2 * K - 2 * K ^ 2) :=
    le_mul_of_one_le_right (sq_nonneg N) (by linarith)
  have h6 : r * N ^ 2 * (N ^ 2 - 1) ≤ r * (N ^ 2 - 1) * m ^ 2 + r * (N ^ 2 + 1) * s ^ 2 := by
    have : r * (N ^ 2 - 1) * m ^ 2 + r * (N ^ 2 + 1) * s ^ 2 =
        r * N ^ 2 * (N ^ 2 - 1) + 2 * r * s ^ 2 := by
      rw [h]
      ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have h7 := (abs_le.1 hx).1
  have h8 := (abs_le.1 hy).1
  nlinarith [sq_nonneg A, sq_nonneg B]

/-- A bound with two constants gives one with a single constant. -/
theorem le_mul_add_div_of_le {k k' l r d X κ : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hk' : 0 ≤ k')
    (hl : 0 ≤ l) (hd : -(l / r) ≤ d) (hκ : k + k' + l + 1 ≤ κ) (h : X ≤ k * d + k' / r) :
    X ≤ κ * (d + κ / r) := by
  have h1 : 0 ≤ (κ - k) * (d + l / r) := mul_nonneg (by linarith) (by linarith)
  have h2 : κ * l + k' + k * l ≤ κ ^ 2 + k * l := by
    have h3 : κ * (k + k' + l + 1) ≤ κ * κ := mul_le_mul_of_nonneg_left hκ (by linarith)
    have h4 : 0 ≤ κ * k := mul_nonneg (by linarith) hk
    have h5 : k' ≤ κ * k' := le_mul_of_one_le_left hk' (by linarith)
    nlinarith
  have h3 : (κ * l + k' + k * l) / r ≤ (κ ^ 2 + k * l) / r := div_le_div_of_nonneg_right h2 hr.le
  have h4 : 0 ≤ k * l / r := by positivity
  simp only [add_div, mul_add, sub_mul, mul_div_assoc, sq] at *
  linarith

/-- The bound of the terms of lower order behind the bound of the part `β`, in the notation of
`SeibergWitten.LargeField.one_le_of_spinor_bounds`. -/
theorem lowerOrder_le {K k r N m s A B : ℝ} (hK : 0 ≤ K) (hk : 0 ≤ k) (hr : 1 ≤ r) (hrK : K ^ 2 ≤ r)
    (hN : 0 ≤ N) (hN2 : N ≤ 3 / 2) (hmN : m ≤ N) (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    r * (K * s * (N + A + B)) + k * (K * m * (N + A + B)) ≤
      (r * s) ^ 2 / 2 + (2 * K ^ 2 + k) * A ^ 2 + 3 / 2 * (r * B ^ 2) +
        (9 / 2 * K ^ 2 + 9 / 4 * k * K + 9 / 16 * k * K ^ 2 + 9 / 8 * k ^ 2 * K ^ 2) := by
  have hr0 : 0 < r := by linarith
  have e1 : K * (r * s) * N ≤ (r * s) ^ 2 / 8 + 9 / 2 * K ^ 2 := by
    have : K * (r * s) * N ≤ K * (r * s) * (3 / 2) := by gcongr
    linarith [sq_nonneg (r * s - 6 * K)]
  have e2 : K * (r * s) * A ≤ (r * s) ^ 2 / 8 + 2 * K ^ 2 * A ^ 2 := by
    linarith [sq_nonneg (r * s - 4 * K * A)]
  have e3 : K * (r * s) * B ≤ r * B ^ 2 + (r * s) ^ 2 / 4 := by
    have h1 : r * (K * s / 2) ^ 2 ≤ (r * s) ^ 2 / 4 := by
      have : r * (K * s / 2) ^ 2 = r * s ^ 2 / 4 * K ^ 2 := by ring
      rw [this]
      calc _ ≤ r * s ^ 2 / 4 * r := by gcongr
        _ = _ := by ring
    linarith [mul_nonneg hr0.le (sq_nonneg (B - K * s / 2))]
  have e4 : k * K * m * N ≤ 9 / 4 * k * K := by
    have : m * N ≤ 3 / 2 * (3 / 2) := by gcongr; exact hmN.trans hN2
    linarith [mul_le_mul_of_nonneg_left this (mul_nonneg hk hK)]
  have e5 : k * K * m * A ≤ k * A ^ 2 + 9 / 16 * k * K ^ 2 := by
    have : k * K * m * A ≤ k * K * (3 / 2) * A := by gcongr; exact hmN.trans hN2
    linarith [mul_nonneg hk (sq_nonneg (A - 3 / 4 * K))]
  have e6 : k * K * m * B ≤ r * B ^ 2 / 2 + 9 / 8 * k ^ 2 * K ^ 2 := by
    have h1 : k * K * m * B ≤ k * K * (3 / 2) * B := by gcongr; exact hmN.trans hN2
    have h2 : B ^ 2 ≤ r * B ^ 2 := le_mul_of_one_le_left (sq_nonneg B) hr
    linarith [sq_nonneg (B - 3 / 2 * k * K)]
  linarith

/-- The inequality behind the bounds of the part `β` and of the derivatives, in the notation of
`SeibergWitten.LargeField.one_le_of_spinor_bounds`. -/
theorem one_add_le_of_beta_bounds {K k k' l r N m s A B p x y : ℝ} (hK : 0 ≤ K) (hl : 0 ≤ l)
    (hk : 0 ≤ k)
    (hk' : 9 * K ^ 2 + 9 / 2 * k * K + 9 / 8 * k * K ^ 2 + 9 / 4 * k ^ 2 * K ^ 2 + k * l + 2 ≤ k')
    (hr : 1 ≤ r) (hrl : l ≤ r) (hrK : K ^ 2 ≤ r) (hN : 0 ≤ N) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hp : 0 ≤ p) (h : N ^ 2 = m ^ 2 + s ^ 2) (hN1 : N ^ 2 ≤ 1 + l / r)
    (hx : |x - (2 * A ^ 2 + r * (N ^ 2 - 1) * m ^ 2)| ≤ K * m * (N + A + B))
    (hy : |y - (2 * B ^ 2 + r * (N ^ 2 + 1) * s ^ 2)| ≤ K * s * (N + A + B))
    (h0 : k * (1 - m ^ 2) + k' / r < r * s ^ 2 + p / r) :
    1 + (k - 2 * K ^ 2) * A ^ 2 + r * B ^ 2 / 2 +
        r / 2 * (r * s ^ 2 + p / r - (k * (1 - m ^ 2) + k' / r)) ≤ r * y + k * x + 3 * p := by
  have hr0 : 0 < r := by linarith
  have hlr : l / r ≤ 1 := (div_le_one hr0).2 hrl
  have hN2 : N ≤ 3 / 2 := by nlinarith
  have hmN : m ≤ N := abs_le_of_sq_le_sq' (by nlinarith) hN |>.2
  have e := lowerOrder_le hK hk hr hrK hN hN2 hmN hs hA hB
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hk
  have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hy).1 hr0.le
  have h3 : -l ≤ r * (1 - m ^ 2) := by
    have : N ^ 2 - 1 ≤ l / r := by linarith
    rw [le_div_iff₀ hr0] at this
    nlinarith [mul_nonneg hr0.le (sq_nonneg s)]
  set G := r * s ^ 2 + p / r - (k * (1 - m ^ 2) + k' / r) with hG
  have h4 : (m ^ 2 + 1 / 2) * (k * (r * (1 - m ^ 2)) + k') + r / 2 * G ≤
      (m ^ 2 + 1 / 2) * (r * s) ^ 2 + 3 * p := by
    have h5 : r * G = (r * s) ^ 2 + p - (k * (r * (1 - m ^ 2)) + k') := by
      rw [hG]
      field_simp
    have h6 : 1 / 2 * (r * G) ≤ (m ^ 2 + 1 / 2) * (r * G) :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg m])
        (mul_nonneg hr0.le (sub_nonneg.2 h0.le))
    rw [h5] at h6
    have h7 : (m ^ 2 + 1 / 2) * p ≤ 3 * p :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s]) hp
    linarith
  have h5 : 0 ≤ m ^ 2 * k' := mul_nonneg (sq_nonneg m) (le_trans (by positivity) hk')
  have h6 : k * (-l) ≤ k * (r * (1 - m ^ 2)) := mul_le_mul_of_nonneg_left h3 hk
  have h8 : 0 ≤ s ^ 2 * (r * s) ^ 2 := by positivity
  have h9 : 0 ≤ k * r * (s ^ 2 * m ^ 2) := by positivity
  have h11 : r * (2 * B ^ 2 + r * (N ^ 2 + 1) * s ^ 2) =
      2 * (r * B ^ 2) + (m ^ 2 + 1) * (r * s) ^ 2 + s ^ 2 * (r * s) ^ 2 := by
    rw [h]
    ring
  have h12 : k * (2 * A ^ 2 + r * (N ^ 2 - 1) * m ^ 2) =
      2 * k * A ^ 2 - m ^ 2 * (k * (r * (1 - m ^ 2))) + k * r * (s ^ 2 * m ^ 2) := by
    rw [h]
    ring
  linarith

variable [CompactSpace Y]

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hM hv hv1 hb in
/-- **The bound of the spinor**, with one constant for a smooth family of structures. -/
theorem exists_norm_sq_spinor_le_family : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, 0 < r → ∀ z B,
    IsPath (he w) (u w) (v w) (b w) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family hE hdir hn hM hv hv1 hb
  refine ⟨2 * K + 2 * K ^ 2 + 1, by positivity, fun w hw r hr z B hz hB t y => ?_⟩
  have hvw := hv.contMDiff w
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (hdir w) hvw hz.smooth)
  have hβ := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (hdir w) hvw hz.smooth)
  have hs : (fun t y => ‖(z t).2 y‖ ^ 2) = fun t y =>
      ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 + ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 :=
    funext fun t => funext fun y => norm_sq_spinor_eq (hn w) (hv1 w) t y
  set c := 1 + (2 * K + 2 * K ^ 2 + 1) / r
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => c := contMDiff_const
  refine sub_nonpos.1 (nonpos_of_le_pathLaplacian (he w)
    ((isSmoothFunctionFamily_norm_sq hφ).sub hc) (B := B ^ 2) (fun t y => ?_) one_pos
      (fun t y h0 => ?_) t y)
  · have h1 : 0 ≤ c := by positivity
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB t y) 2
    linarith
  · obtain ⟨h1, h2⟩ := h w hw r z t y (hz.isPathAt t y)
    rw [pathLaplacian_sub (he w) (isSmoothFunctionFamily_norm_sq hφ) hc, hs,
      pathLaplacian_add (he w) hα hβ, pathLaplacian_time (fun _ => c), deriv_const', deriv_const,
      sub_zero]
    exact one_le_of_spinor_bounds hK hr (norm_nonneg _) (gradientNorm_nonneg _ _)
      (gradientNorm_nonneg _ _) (norm_sq_spinor_eq (hn w) (hv1 w) t y) h1 h2 (sub_pos.1 h0)

include hE hdir hn hM hv hv1 hb in
/-- **The bound of the part `β`**, with one constant for a smooth family of structures. -/
theorem exists_norm_sq_betaPath_le_family : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ z B,
    IsPath (he w) (u w) (v w) (b w) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y,
      r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤
        κ * (1 - ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 + κ / r) := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family hE hdir hn hM hv hv1 hb
  obtain ⟨l, hl, h'⟩ := exists_norm_sq_spinor_le_family hE hdir hn hM hv hv1 hb
  set k := 2 * K ^ 2
  set k' := 9 * K ^ 2 + 9 / 2 * k * K + 9 / 8 * k * K ^ 2 + 9 / 4 * k ^ 2 * K ^ 2 + k * l + 2
  have hk : 0 ≤ k := by positivity
  have hk' : 0 < k' := by positivity
  refine ⟨k + k' + l + K ^ 2 + 1, by positivity, fun w hw r hr z B hz hB t y => ?_⟩
  have hvw := hv.contMDiff w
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
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k + k' / r := contMDiff_const
  have hg := ((hs r hβ).add (hs k hα)).sub hc
  have key : r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 +
      k * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 - (k + k' / r) ≤ 0 := by
    refine nonpos_of_le_pathLaplacian (he w) hg (B := (r + k) * B ^ 2) (fun t y => ?_) one_pos
      (fun t y h0 => ?_) t y
    · have h1 := hN t y
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB t y) 2
      have h3 : r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ r * B ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖alphaPath (he w) (u w) (v w) z t y‖])
          hr0.le
      have h4 : k * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 ≤ k * B ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖betaPath (he w) (u w) (v w) z t y‖]) hk
      have h5 : 0 ≤ k' / r := by positivity
      linarith
    · obtain ⟨h1, h2⟩ := h w hw r z t y (hz.isPathAt t y)
      rw [pathLaplacian_sub (he w) ((hs r hβ).add (hs k hα)) hc,
        pathLaplacian_add (he w) (hs r hβ) (hs k hα),
        pathLaplacian_time (fun _ => k + k' / r), deriv_const', deriv_const, sub_zero,
        pathLaplacian_const_mul (he w) hβ, pathLaplacian_const_mul (he w) hα]
      have h5 : k * (1 - ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2) + k' / r <
          r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 + 0 / r := by
        rw [zero_div, add_zero]
        linarith
      have h3 := one_add_le_of_beta_bounds (k := k) (k' := k') hK hl.le hk le_rfl hr1 (by linarith)
        (by linarith) (norm_nonneg _) (norm_nonneg _) (gradientNorm_nonneg _ _)
        (gradientNorm_nonneg _ _) le_rfl (hN t y) (h' w hw r hr0 z B hz hB t y) h1 h2 h5
      have h4 := mul_nonneg hr0.le (sq_nonneg
        (gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y))
      have h6 := mul_nonneg (half_pos hr0).le (sub_pos.2 h5).le
      simp only [k, sub_self, zero_mul] at h3 h6 ⊢
      linarith
  refine le_mul_add_div_of_le (k := k) (k' := k') (l := l) hr0 hk hk'.le hl.le ?_ (by linarith)
    (by linarith)
  linarith [hN t y, h' w hw r hr0 z B hz hB t y, sq_nonneg ‖betaPath (he w) (u w) (v w) z t y‖]

end Family

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The bound of the spinor.** -/
theorem exists_norm_sq_spinor_le : ∃ κ, 0 < κ ∧ ∀ r, 0 < r → ∀ z B, IsPath he u v b r z →
    (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_spinor_le_family (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

include hdir hn hv hv1 hb in
/-- **The bound of the part `β`.** -/
theorem exists_norm_sq_betaPath_le : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B, IsPath he u v b r z →
    (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y,
      r * ‖betaPath he u v z t y‖ ^ 2 ≤ κ * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_betaPath_le_family (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField
