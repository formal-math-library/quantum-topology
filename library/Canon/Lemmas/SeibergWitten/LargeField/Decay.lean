/-
Exponential decay of solutions with a large perturbation away from the zeros of the spinor.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.LargeField.PartsAt
import Canon.Lemmas.SeibergWitten.LargeField.ZerosLength
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Exponential decay away from the zeros

Let `α` be the part of the spinor of a solution with the perturbation `r v - b` for large `r`.
Where `|α|² ≥ 1 / 2`, a convex function of `1 - |α|²` plus a multiple of `|β|²` is a subsolution of
`Δ H = r H / 3`, up to a constant: the term `|∇ α|²` of the Laplacian of `|α|²` is compensated by
the derivative of `|α|²`, since `α` is almost holomorphic.  So `1 - |α|²` decays like
`exp (-√r h / 5)` for every function `h` with bounded derivatives that is not positive where
`|α|² < 1 / 2`.

## Main definition

* `SeibergWitten.LargeField.decayFunction he u v L z`: this function.

## Main results

* `SeibergWitten.LargeField.exists_le_pathLaplacian_decayFunction`: the inequality at a point.
* `SeibergWitten.LargeField.exists_one_sub_norm_sq_alphaPath_le_of_isCompact`: the decay near a
  compact set.
* `SeibergWitten.LargeField.exists_one_sub_norm_sq_alphaPath_le_of_unit`: the decay where the field
  that gives the perturbation is a unit field.
* `SeibergWitten.LargeField.exists_one_sub_norm_sq_alphaPath_le`: the decay for unit fields.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The main terms of the inequality behind the decay. -/
theorem decay_main_le {l r p : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1 + l / r)
    (hlr : 8 * l ≤ r) :
    r / 3 * (((2 - p) ^ 5 - 1) / 5) - 2 * l ≤ r * ((2 - p) ^ 4 * p * (1 - p)) := by
  rcases le_total p 1 with h | h
  · have h1 : 1 / 3 * (((2 - p) ^ 5 - 1) / 5) ≤ (2 - p) ^ 4 * p * (1 - p) := by
      obtain ⟨w, rfl⟩ : ∃ w, p = 1 - w := ⟨1 - p, by ring⟩
      have hw : 0 ≤ w := by linarith
      have hw2 : w ≤ 1 / 2 := by linarith
      have h2 : 0 ≤ w * (15 * (3 + 2 * w - 2 * w ^ 2 - 3 * w ^ 3 - w ^ 4) * w + 10 - 10 * w -
          10 * w ^ 2 - 5 * w ^ 3 - w ^ 4) := by
        refine mul_nonneg hw ?_
        nlinarith [mul_nonneg hw hw, mul_nonneg (mul_nonneg hw hw) hw, pow_nonneg hw 4]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hr.le
    linarith
  · have hlr' : l / r ≤ 1 / 8 := by rw [div_le_iff₀ hr]; linarith
    have h1 : (2 - p) ^ 5 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (2 - p) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 : r * (p - 1) ≤ l := by
      have : p - 1 ≤ l / r := sub_le_iff_le_add'.2 hp1
      rwa [le_div_iff₀ hr, mul_comm] at this
    have h4 : (2 - p) ^ 4 * p * (r * (p - 1)) ≤ 1 * 2 * l :=
      mul_le_mul (mul_le_mul h2 (by linarith) (zero_le_one.trans h) zero_le_one) h3
        (mul_nonneg hr.le (sub_nonneg.2 h)) (by norm_num)
    have h5 : r / 3 * (((2 - p) ^ 5 - 1) / 5) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (by norm_num))
    linarith

/-- The inequality behind the decay.  Here `N`, `m`, `s` are the lengths of the spinor and of its
parts, `A`, `B` those of the derivatives of the parts, `x`, `y` the Laplacians of `m ^ 2`, `s ^ 2`,
and `P` is the square of the length of the derivative of `m ^ 2`. -/
theorem le_laplacian_of_decay_bounds {K C l L r N m s A B x y P : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hl : 0 ≤ l) (hL : 648 * C ^ 2 + 18 * C + 14 ≤ L) (hr : 0 < r) (hlr : 8 * l ≤ r)
    (hLr : 6 * (5 * L * K ^ 2 + 1) ≤ r) (hN : 0 ≤ N) (hm0 : 0 ≤ m) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : N ^ 2 = m ^ 2 + s ^ 2) (hN1 : N ^ 2 ≤ 1 + l / r) (hm : 1 / 2 ≤ m ^ 2)
    (hx : |x - (2 * A ^ 2 + r * (N ^ 2 - 1) * m ^ 2)| ≤ K * m * (N + A + B))
    (hy : |y - (2 * B ^ 2 + r * (N ^ 2 + 1) * s ^ 2)| ≤ K * s * (N + A + B))
    (hP : 2 * m ^ 2 * A ^ 2 ≤ P + C * m ^ 2 * (A * (B + m) + (B + m) ^ 2)) :
    r / 3 * (((2 - m ^ 2) ^ 5 - 1) / 5 + L * s ^ 2) -
        (16 * K + 272 * K ^ 2 + 5184 * C ^ 2 + 144 * C + L ^ 2 * K ^ 2 + 2 * l) ≤
      -(2 - m ^ 2) ^ 4 * x + 4 * (2 - m ^ 2) ^ 3 * P + L * y := by
  set p := m ^ 2
  set c := 2 - p
  have hlr' : l / r ≤ 1 / 8 := by rw [div_le_iff₀ hr]; linarith
  have hp : p ≤ 9 / 8 := by linarith [sq_nonneg s]
  have hc1 : 7 / 8 ≤ c := by simp only [c]; linarith
  have hc2 : c ≤ 3 / 2 := by simp only [c]; linarith
  have hc0 : 0 ≤ c := by linarith
  have hc3 : c ^ 3 ≤ 4 := (pow_le_pow_left₀ hc0 hc2 3).trans (by norm_num)
  have hc4 : c ^ 4 ≤ 6 := (pow_le_pow_left₀ hc0 hc2 4).trans (by norm_num)
  have hc3' : 1 / 2 ≤ c ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc1 3)
  have hm1 : m ≤ 5 / 4 := by nlinarith
  have hN2 : N ≤ 5 / 4 := by nlinarith
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have main : r / 3 * ((c ^ 5 - 1) / 5) - 2 * l ≤ r * (c ^ 4 * p * (1 - p)) :=
    decay_main_le hl hr hm (by linarith [sq_nonneg s]) hlr
  have hx' := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 (pow_nonneg hc0 4)
  have hy' := mul_le_mul_of_nonneg_left (abs_le.1 hy).1 hL0
  have hP' := mul_le_mul_of_nonneg_left hP (pow_nonneg hc0 3)
  have hp0 : 0 ≤ p := by linarith
  have s1 : c ^ 4 * (K * m * (N + A + B)) ≤ 8 * K * (2 + A + B) := by
    have h1 : 0 ≤ K * (2 + A + B) := by positivity
    calc _ ≤ 6 * (K * (5 / 4) * (2 + A + B)) := by gcongr; linarith only [hN2]
      _ ≤ _ := by linarith only [h1]
  have s2 : c ^ 3 * (C * p * (A * (B + m) + (B + m) ^ 2)) ≤
      9 / 2 * C * (A * (B + 2) + (B + 2) ^ 2) := by
    calc _ ≤ 4 * (C * (9 / 8) * (A * (B + 2) + (B + 2) ^ 2)) := by gcongr <;> linarith only [hm1]
      _ = _ := by ring
  have s3 : L * (K * s * (N + A + B)) ≤
      s ^ 2 + L ^ 2 * K ^ 2 + (A ^ 2 / 16 + 4 * L ^ 2 * K ^ 2 * s ^ 2) +
        (B ^ 2 + L ^ 2 * K ^ 2 * s ^ 2 / 4) := by
    have h1 : 0 ≤ L * K * s * (2 - N) := mul_nonneg (by positivity) (by linarith only [hN2])
    linarith only [h1, sq_nonneg (A / 4 - 2 * L * K * s), sq_nonneg (B - L * K * s / 2),
      sq_nonneg (s - L * K)]
  have s4 : 18 * C * (A * (B + 2) + (B + 2) ^ 2) ≤
      A ^ 2 / 8 + (1296 * C ^ 2 + 36 * C) * B ^ 2 + 5184 * C ^ 2 + 144 * C := by
    linarith only [sq_nonneg (A / 4 - 36 * C * B), sq_nonneg (A / 4 - 72 * C),
      mul_nonneg hC (sq_nonneg (B - 2))]
  have s5 : 8 * K * (2 + A + B) ≤ 16 * K + A ^ 2 / 16 + B ^ 2 + 272 * K ^ 2 := by
    linarith only [sq_nonneg (A / 4 - 16 * K), sq_nonneg (B - 4 * K)]
  have s6 : (1296 * C ^ 2 + 36 * C + 2) * B ^ 2 ≤ 2 * L * B ^ 2 := by gcongr; linarith only [hL]
  have s7 : 1 / 2 * A ^ 2 ≤ c ^ 3 * (8 * p - 2 * c) * A ^ 2 := by
    have h1 : 1 ≤ 8 * p - 2 * c := by simp only [c]; linarith only [hm]
    have h2 : 1 / 2 * 1 ≤ c ^ 3 * (8 * p - 2 * c) := by gcongr
    rw [mul_one] at h2
    gcongr
  have s8 : (r / 3 * L + 5 * L ^ 2 * K ^ 2 + 1) * s ^ 2 ≤
      r * (L * (p + s ^ 2 + 1) - c ^ 4 * p) * s ^ 2 := by
    have h1 : c ^ 4 * p ≤ 6 * (9 / 8) := by gcongr
    have h2 : 0 ≤ L * (p + s ^ 2) := by positivity
    have h5 : 14 ≤ L := by linarith only [hL, sq_nonneg C, hC]
    have h3 : r * (L / 2) ≤ r * (L * (p + s ^ 2 + 1) - c ^ 4 * p) := by
      gcongr
      linarith only [h1, h2, h5]
    have h4 := mul_le_mul_of_nonneg_right hLr hL0
    gcongr
    linarith only [h3, h4, h5]
  rw [h] at hx' hy'
  linarith only [main, hx', hy', hP', s1, s2, s3, s4, s5, s6, s7, s8, sq_nonneg A,
    sq_nonneg (L * K * s)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- The Laplacian of `((2 - p) ^ 5 - 1) / 5`. -/
theorem pathLaplacian_pow_five (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {p : ℝ → Y → ℝ} (hp : IsSmoothFunctionFamily p) (t : ℝ) (y : Y) :
    pathLaplacian e (fun t y => ((2 - p t y) ^ 5 - 1) / 5) t y =
      -(2 - p t y) ^ 4 * pathLaplacian e p t y +
        4 * (2 - p t y) ^ 3 * ∑ i, pathDeriv e i p t y ^ 2 := by
  have h1 : deriv (fun x : ℝ => ((2 - x) ^ 5 - 1) / 5) = fun x => -(2 - x) ^ 4 := by
    funext x
    have h := ((((hasDerivAt_id x).const_sub 2).pow 5).sub_const 1).div_const 5
    refine h.deriv.trans ?_
    simp only [id]
    ring
  have h2 : deriv (fun x : ℝ => -(2 - x) ^ 4) = fun x => 4 * (2 - x) ^ 3 := by
    funext x
    have h := (((hasDerivAt_id x).const_sub 2).pow 4).neg
    refine h.deriv.trans ?_
    simp only [id]
    ring
  rw [pathLaplacian_comp he (φ := fun x => ((2 - x) ^ 5 - 1) / 5) (by fun_prop) hp, h1, h2]

/-- The barrier `exp (-√r h / 5)` has a small Laplacian. -/
theorem pathLaplacian_exp_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {h : ℝ → Y → ℝ} (hh : IsSmoothFunctionFamily h) {r t : ℝ} {y : Y} (hr : 0 ≤ r)
    (h1 : ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) (h2 : -√r ≤ pathLaplacian e h t y) :
    pathLaplacian e (fun t y => Real.exp (-(√r * h t y / 5))) t y ≤
      r / 4 * Real.exp (-(√r * h t y / 5)) := by
  have h3 (c : ℝ) : deriv (fun x : ℝ => c * Real.exp (-(√r * x / 5))) =
      fun x => c * (-(√r / 5)) * Real.exp (-(√r * x / 5)) := by
    funext x
    have h := ((((hasDerivAt_id x).const_mul √r).div_const 5).neg.exp).const_mul c
    refine h.deriv.trans ?_
    simp only [id, Pi.neg_apply]
    ring
  have h4 := h3 1
  have h5 := h3 (1 * (-(√r / 5)))
  simp only [one_mul] at h4 h5
  rw [pathLaplacian_comp he (φ := fun x => Real.exp (-(√r * x / 5))) (by fun_prop) hh, h4, h5]
  set E := Real.exp (-(√r * h t y / 5))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h6 := Real.mul_self_sqrt hr
  have h7 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg r) hE)
  have h8 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr hE)
  have h9 : -(√r / 5) * -(√r / 5) * E * (∑ i, pathDeriv e i h t y ^ 2) =
      r * E * (∑ i, pathDeriv e i h t y ^ 2) / 25 := by
    linear_combination E * (∑ i, pathDeriv e i h t y ^ 2) / 25 * h6
  have h10 : √r * E * -√r = -(r * E) := by linear_combination -E * h6
  rw [h9]
  have h11 : 0 ≤ r * E := mul_nonneg hr hE
  linarith

/-- The inequality for the difference of a function and the barrier. -/
theorem one_le_pathLaplacian_sub_exp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {P h : ℝ → Y → ℝ} (hP : IsSmoothFunctionFamily P) (hh : IsSmoothFunctionFamily h)
    {r κ M t : ℝ} {y : Y} (hr : 0 < r) (hM : 0 ≤ M) (h1 : ∑ i, pathDeriv e i h t y ^ 2 ≤ 1)
    (h2 : -√r ≤ pathLaplacian e h t y) (h3 : r / 3 * P t y - κ ≤ pathLaplacian e P t y)
    (h0 : 0 < P t y - M * Real.exp (-(√r * h t y / 5)) - (3 * κ + 3) / r) :
    1 ≤ pathLaplacian e
      (fun t y => P t y - M * Real.exp (-(√r * h t y / 5)) - (3 * κ + 3) / r) t y := by
  have hE : IsSmoothFunctionFamily fun t y => Real.exp (-(√r * h t y / 5)) :=
    (show ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(√r * x / 5)) by fun_prop).contMDiff.comp hh
  have hME : IsSmoothFunctionFamily fun t y => M * Real.exp (-(√r * h t y / 5)) := hE.const_smul M
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (3 * κ + 3) / r := contMDiff_const
  have h4 := pathLaplacian_exp_le he hh hr.le h1 h2
  rw [pathLaplacian_sub he (hP.sub hME) hc, pathLaplacian_sub he hP hME,
    pathLaplacian_const_mul he hE, pathLaplacian_time (fun _ => (3 * κ + 3) / r), deriv_const',
    deriv_const, sub_zero]
  have h5 := mul_le_mul_of_nonneg_left h4 hM
  have h6 : 0 ≤ M * (r * Real.exp (-(√r * h t y / 5))) := by positivity
  have h7 := mul_lt_mul_of_pos_left h0 (show 0 < r / 3 by positivity)
  have h8 : r / 3 * ((3 * κ + 3) / r) = κ + 1 := by field_simp
  simp only [mul_zero, mul_sub] at h7
  rw [h8] at h7
  linarith

variable (he u) in
/-- The function whose decay is shown: it is at least `1 - |α|²`. -/
def decayFunction (v : Y → Fin 3 → ℝ) (L : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℝ :=
  ((2 - ‖alphaPath he u v z t y‖ ^ 2) ^ 5 - 1) / 5 + L * ‖betaPath he u v z t y‖ ^ 2

theorem one_sub_norm_sq_le_decayFunction {L t : ℝ} (hL : 0 ≤ L) {z : ℝ → MonopoleFloer.Field Y}
    {y : Y} (h : ‖alphaPath he u v z t y‖ ^ 2 ≤ 3) :
    1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ decayFunction he u v L z t y := by
  have h2 := one_add_mul_le_pow (a := 1 - ‖alphaPath he u v z t y‖ ^ 2)
      (le_sub_comm.1 (h.trans (by norm_num))) 5
  have h3 : 1 + (1 - ‖alphaPath he u v z t y‖ ^ 2) = 2 - ‖alphaPath he u v z t y‖ ^ 2 := by ring
  have h4 : 0 ≤ L * ‖betaPath he u v z t y‖ ^ 2 := by positivity
  rw [h3] at h2
  push_cast at h2
  rw [decayFunction]
  linarith

theorem one_sub_norm_sq_le_of_nonpos {L M c κ r E : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hE : 0 ≤ E)
    (hM : M ≤ κ) (hc : c ≤ κ) {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (hα : ‖alphaPath he u v z t y‖ ^ 2 ≤ 3) (h : decayFunction he u v L z t y - M * E - c / r ≤ 0) :
    1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ κ * E + κ / r := by
  have h1 := one_sub_norm_sq_le_decayFunction hL hα
  have h2 := mul_le_mul_of_nonneg_right hM hE
  have h3 := div_le_div_of_nonneg_right hc hr.le
  linarith

theorem decayFunction_le {L S : ℝ} (hL : 0 ≤ L) {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (h : ‖betaPath he u v z t y‖ ^ 2 ≤ S) : decayFunction he u v L z t y ≤ 7 + L * S := by
  have h5 : (2 - ‖alphaPath he u v z t y‖ ^ 2) ^ 5 ≤ 2 ^ 5 :=
    (Odd.strictMono_pow (R := ℝ) (n := 5) (by decide)).monotone (by simp)
  have h6 : L * ‖betaPath he u v z t y‖ ^ 2 ≤ L * S := by gcongr
  rw [decayFunction]
  linarith

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)

include hdir hv in
theorem isSmoothFunctionFamily_decayFunction {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) (L : ℝ) :
    IsSmoothFunctionFamily (decayFunction he u v L z) := by
  have hα := isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz)
  have hβ := isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_betaPath (he := he) hdir hv hz)
  exact ((show ContDiff ℝ ∞ fun x : ℝ => ((2 - x) ^ 5 - 1) / 5 by fun_prop).contMDiff.comp hα).add
    (hβ.const_smul L)

variable [CompactSpace Y]

include hdir hn hv in
/-- **The inequality behind the decay**, near a point where `|α|² ≥ 1 / 2`. -/
theorem exists_le_pathLaplacian_decayFunction (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ L, 0 ≤ L ∧ ∀ l, 0 ≤ l → ∃ κ, 0 ≤ κ ∧ ∀ r, κ ≤ r → ∀ z t y, IsPathAt he u v b r z t y →
      (∀ᶠ x in nhds y, v x ⬝ᵥ v x = 1) → ‖(z t).2 y‖ ^ 2 ≤ 1 + l / r →
      1 / 2 ≤ ‖alphaPath he u v z t y‖ ^ 2 →
        r / 3 * decayFunction he u v L z t y - κ ≤
          pathLaplacian e (decayFunction he u v L z) t y := by
  obtain ⟨K, hK, hpart⟩ : ∃ K, 0 ≤ K ∧ ∀ r z t y, IsPathAt he u v b r z t y → v y ⬝ᵥ v y = 1 →
      |pathLaplacian e (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath he u v z t y‖ ^ 2)| ≤
        K * ‖alphaPath he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) ∧
      |pathLaplacian e (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + 1) * ‖betaPath he u v z t y‖ ^ 2)| ≤
        K * ‖betaPath he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) := by
    obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_at hdir hn hb (v := v)
    have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
    obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_continuous
      fun i => (contMDiff_unitDeriv (he := he) i hV).continuous
    obtain ⟨Q', hQ0', hQ'⟩ := exists_norm_le_of_continuous
      fun i => (contMDiff_unitDeriv (he := he) i (contMDiff_unitDeriv (he := he) i hV)).continuous
    set ρ := 1 + Q + Q'
    have hρ : 1 ≤ ρ := by simp only [ρ]; linarith
    have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
    refine ⟨K * ρ ^ 2, by positivity, fun r z t y hz hy => ?_⟩
    have h1 := h r z t y hz v hv 1 ρ hy (one_smul _ _).symm hρ
      (fun i => (hQ i y).trans (by simp only [ρ]; linarith))
      fun i => (hQ' i y).trans (le_trans (by simp only [ρ]; linarith) hρ2)
    have h2 {m N A B : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B) :
        K * m * (ρ ^ 2 * N + ρ * (A + B)) ≤ K * ρ ^ 2 * m * (N + A + B) := by
      have h3 : ρ * (A + B) ≤ ρ ^ 2 * (A + B) := by gcongr
      calc _ ≤ K * m * (ρ ^ 2 * N + ρ ^ 2 * (A + B)) := by gcongr
        _ = _ := by ring
    exact ⟨h1.1.trans (h2 (norm_nonneg _) (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _)),
      h1.2.trans (h2 (norm_nonneg _) (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _))⟩
  obtain ⟨C, hC, hhol⟩ := exists_two_mul_gradientNorm_sq_le_of_eventually (b := b) hdir hn hv
  refine ⟨648 * C ^ 2 + 18 * C + 14, by positivity, fun l hl => ?_⟩
  set L := 648 * C ^ 2 + 18 * C + 14
  have hL : 0 ≤ L := by positivity
  refine ⟨1 + 8 * l + 6 * (5 * L * K ^ 2 + 1) + (16 * K + 272 * K ^ 2 + 5184 * C ^ 2 + 144 * C +
    L ^ 2 * K ^ 2 + 2 * l), by positivity, fun r hr z t y hz hu hN1 hm => ?_⟩
  have hLK : 0 ≤ 6 * (5 * L * K ^ 2 + 1) := by positivity
  have hC' : 0 ≤ 16 * K + 272 * K ^ 2 + 5184 * C ^ 2 + 144 * C + L ^ 2 * K ^ 2 + 2 * l := by
    positivity
  obtain ⟨h1, h2⟩ := hpart r z t y hz hu.self_of_nhds
  have h3 := le_laplacian_of_decay_bounds (L := L) (m := ‖alphaPath he u v z t y‖)
    (s := ‖betaPath he u v z t y‖) hK hC hl le_rfl (by linarith) (by linarith) (by linarith)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (gradientNorm_nonneg _ _)
    (gradientNorm_nonneg _ _) (norm_sq_eq hu.self_of_nhds (hn y)) hN1 hm h1 h2 (hhol r z t y hz hu)
  have hα := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_alphaPath (he := he) hdir hv hz.smooth)
  have hβ := isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_betaPath (he := he) hdir hv hz.smooth)
  have hF : IsSmoothFunctionFamily fun t y => ((2 - ‖alphaPath he u v z t y‖ ^ 2) ^ 5 - 1) / 5 :=
    (show ContDiff ℝ ∞ fun x : ℝ => ((2 - x) ^ 5 - 1) / 5 by fun_prop).contMDiff.comp hα
  have h4 : pathLaplacian e (decayFunction he u v L z) t y = _ :=
    pathLaplacian_add he hF (show IsSmoothFunctionFamily fun t y =>
      L * ‖betaPath he u v z t y‖ ^ 2 from hβ.const_smul L) t y
  rw [h4, pathLaplacian_pow_five he hα, pathLaplacian_const_mul he hβ, decayFunction]
  linarith

include hdir hn hv in
/-- **Exponential decay near a compact set.**  Let `h` be a smooth function with derivative of
length at most `1` and Laplacian at least `-√r`, which is not positive off the compact set `A`.  On
`A` let `v` be a unit field, `z` a solution and `|α|² ≥ 1 / 2`.  Then `|α|²` is exponentially close
to `1` in terms of `√r h`, up to `κ / r`. -/
theorem exists_one_sub_norm_sq_alphaPath_le_of_isCompact
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {l : ℝ} (hl : 0 ≤ l) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z,
    MonopoleFloer.IsSmoothFamily z → ∀ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h →
    (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) → (∀ t y, -√r ≤ pathLaplacian e h t y) →
    ∀ A : Set (ℝ × Y), IsCompact A → (∀ t y, 0 < h t y → (t, y) ∈ A) →
    (∀ t y, (t, y) ∈ A → IsPathAt he u v b r z t y ∧ (∀ᶠ x in nhds y, v x ⬝ᵥ v x = 1) ∧
      ‖(z t).2 y‖ ^ 2 ≤ 1 + l / r ∧ 1 / 2 ≤ ‖alphaPath he u v z t y‖ ^ 2) → ∀ t y, 0 < h t y →
      1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ κ * Real.exp (-(√r * h t y / 5)) + κ / r := by
  obtain ⟨L, hL, H⟩ := exists_le_pathLaplacian_decayFunction hdir hn hv hb
  obtain ⟨k, hk, H⟩ := H l hl
  set M := 7 + L * 2
  have hM : 0 ≤ M := by positivity
  refine ⟨1 + l + M + (3 * k + 3), by positivity,
    fun r hr z hz h hh hh1 hh2 A hA hhA hA1 t y hty => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hlr : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hN (t : ℝ) (y : Y) (hy : (t, y) ∈ A) : ‖(z t).2 y‖ ^ 2 =
      ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 :=
    norm_sq_eq (hA1 t y hy).2.1.self_of_nhds (hn y)
  have hP := isSmoothFunctionFamily_decayFunction (he := he) hdir hv hz L
  have hE : IsSmoothFunctionFamily fun t y => Real.exp (-(√r * h t y / 5)) :=
    (show ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(√r * x / 5)) by fun_prop).contMDiff.comp hh
  have hG : IsSmoothFunctionFamily fun t y => decayFunction he u v L z t y -
      M * Real.exp (-(√r * h t y / 5)) - (3 * k + 3) / r :=
    (hP.sub (hE.const_smul M)).sub contMDiff_const
  have key := nonpos_of_pathLaplacian_pos he hG hA (W := {p | 0 < h p.1 p.2})
    (isOpen_lt continuous_const hh.continuous) (fun p hp => hhA p.1 p.2 hp) (fun p hp hp' => ?_)
    (fun p hp hp' => ?_) (hhA t y hty)
  · exact one_sub_norm_sq_le_of_nonpos hL hr0 (Real.exp_pos _).le (by linarith) (by linarith)
      (by linarith [hN t y (hhA t y hty), (hA1 t y (hhA t y hty)).2.2.1,
        sq_nonneg ‖betaPath he u v z t y‖]) key
  · have h1 := decayFunction_le (he := he) (u := u) (v := v) (z := z) (t := p.1) (y := p.2) hL
      (S := 2) (by
        linarith [hN p.1 p.2 hp, (hA1 p.1 p.2 hp).2.2.1, sq_nonneg ‖alphaPath he u v z p.1 p.2‖])
    have h2 : 1 ≤ Real.exp (-(√r * h p.1 p.2 / 5)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg r) (not_lt.1 hp')
      exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg this (by norm_num))
    have h3 : M ≤ M * Real.exp (-(√r * h p.1 p.2 / 5)) := le_mul_of_one_le_right hM h2
    have h4 : 0 ≤ (3 * k + 3) / r := by positivity
    linarith
  · obtain ⟨a1, a2, a3, a4⟩ := hA1 p.1 p.2 (hhA p.1 p.2 hp)
    exact one_pos.trans_le (one_le_pathLaplacian_sub_exp he hP hh hr0 hM (hh1 _ _) (hh2 _ _)
      (H r (by linarith) z p.1 p.2 a1 a2 a3 a4) hp')

include hdir hn hv in
/-- **Exponential decay where the field is a unit field.**  Let `h` be a smooth function with
derivative of length at most `1` and Laplacian at least `-√r`.  If `v` is a unit field and
`|α|² ≥ 1 / 2` wherever `h` is positive, then `|α|²` is exponentially close to `1` there in terms of
`√r h`, up to `κ / r`. -/
theorem exists_one_sub_norm_sq_alphaPath_le_of_unit
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h →
    (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) → (∀ t y, -√r ≤ pathLaplacian e h t y) →
    (∀ t y, 0 < h t y → (∀ᶠ x in nhds y, v x ⬝ᵥ v x = 1) ∧
      1 / 2 ≤ ‖alphaPath he u v z t y‖ ^ 2) → ∀ t y, 0 < h t y →
      1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ κ * Real.exp (-(√r * h t y / 5)) + κ / r := by
  obtain ⟨l, hl, hsp⟩ : ∃ l, 0 < l ∧ ∀ r, 0 < r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y, v y ⬝ᵥ v y = 1 → ‖(z t).2 y‖ ^ 2 ≤ 1 + l / r := by
    obtain ⟨l, hl, h⟩ := exists_norm_sq_spinor_le_of_ne_zero hdir hn hv hb
    refine ⟨l, hl, fun r hr z B hz hB t y hy => ?_⟩
    have h1 := h r hr z B hz hB t y 1 (by rw [hy, Real.sqrt_one]) one_pos
    rwa [one_pow, mul_one] at h1
  obtain ⟨S, hS, hbeta⟩ : ∃ S, 0 ≤ S ∧ ∀ r, 1 ≤ r → ∀ z B, IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y, ‖betaPath he u v z t y‖ ^ 2 ≤ S := by
    obtain ⟨κ, hκ, h⟩ := exists_norm_sq_spinor_le_sqrt hdir hn hv hb
    obtain ⟨D, hD, hvD⟩ := exists_norm_le_of_continuous (ι := Unit)
      fun _ => (imQCLM.contMDiff.comp hv).continuous
    refine ⟨(1 + D) ^ 2 * (D + κ), by positivity, fun r hr z B hz hB t y => ?_⟩
    have h1 := h r hr z B hz hB t y
    have h2 : κ * r ^ (-(1 / 3) : ℝ) ≤ κ * 1 := by
      gcongr
      exact Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
    have h3 : ‖imQ (v y)‖ ≤ D := hvD () y
    have h4 : ‖betaPath he u v z t y‖ ≤ (1 + D) * ‖(z t).2 y‖ := by
      have h5 := norm_add_le ((z t).2 y) (imQ (v y) * (z t).2 y * imQ (direction he u y))
      rw [norm_mul, norm_mul, norm_imQ (hn y), mul_one] at h5
      rw [betaPath, betaPart, norm_smul]
      have h6 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      have h7 : ‖imQ (v y)‖ * ‖(z t).2 y‖ ≤ D * ‖(z t).2 y‖ := by gcongr
      have h8 : 0 ≤ D * ‖(z t).2 y‖ := by positivity
      rw [h6]
      linarith [norm_nonneg ((z t).2 y)]
    rw [← norm_imQ_eq] at h1
    calc _ ≤ ((1 + D) * ‖(z t).2 y‖) ^ 2 := by gcongr
      _ = (1 + D) ^ 2 * ‖(z t).2 y‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith
  obtain ⟨L, hL, H⟩ := exists_le_pathLaplacian_decayFunction hdir hn hv hb
  obtain ⟨k, hk, H⟩ := H l hl.le
  set M := 7 + L * S
  have hM : 0 ≤ M := by positivity
  refine ⟨1 + l + M + (3 * k + 3), by positivity,
    fun r hr z B hz hB h hh hh1 hh2 hh3 t y hty => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hP := isSmoothFunctionFamily_decayFunction (he := he) hdir hv hz.smooth L
  have hE : IsSmoothFunctionFamily fun t y => Real.exp (-(√r * h t y / 5)) :=
    (show ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(√r * x / 5)) by fun_prop).contMDiff.comp hh
  have hG : IsSmoothFunctionFamily fun t y => decayFunction he u v L z t y -
      M * Real.exp (-(√r * h t y / 5)) - (3 * k + 3) / r :=
    (hP.sub (hE.const_smul M)).sub contMDiff_const
  have hPM (t : ℝ) (y : Y) := decayFunction_le (he := he) (u := u) (v := v) hL
    (hbeta r hr1 z B hz hB t y)
  have key := nonpos_of_le_pathLaplacian he hG (B := M) (fun t y => ?_) one_pos
    (fun t y h0 => ?_) t y
  · have hu := (hh3 t y hty).1.self_of_nhds
    have hN : ‖(z t).2 y‖ ^ 2 = ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 :=
      norm_sq_eq hu (hn y)
    have hlr : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    exact one_sub_norm_sq_le_of_nonpos hL hr0 (Real.exp_pos _).le (by linarith) (by linarith)
      (by linarith [hsp r hr0 z B hz hB t y hu, sq_nonneg ‖betaPath he u v z t y‖]) key
  · have h1 : 0 ≤ M * Real.exp (-(√r * h t y / 5)) := by positivity
    have h2 : 0 ≤ (3 * k + 3) / r := by positivity
    linarith [hPM t y]
  · have hpos : 0 < h t y := by
      by_contra h1
      have h2 : 1 ≤ Real.exp (-(√r * h t y / 5)) := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg r) (not_lt.1 h1)
        exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg this (by norm_num))
      have h3 : M ≤ M * Real.exp (-(√r * h t y / 5)) := le_mul_of_one_le_right hM h2
      have h4 : 0 ≤ (3 * k + 3) / r := by positivity
      linarith [hPM t y]
    obtain ⟨hu, hm⟩ := hh3 t y hpos
    exact one_le_pathLaplacian_sub_exp he hP hh hr0 hM (hh1 t y) (hh2 t y)
      (H r (by linarith) z t y (hz.isPathAt t y) hu (hsp r hr0 z B hz hB t y hu.self_of_nhds) hm) h0

include hdir hn hv in
/-- **Exponential decay.**  If `|α|² ≥ 1 / 2` wherever the function `h` is positive, then `|α|²` is
exponentially close to `1` in terms of `√r h`, up to `κ / r`.  Here `h` is any smooth function with
derivative of length at most `1` and Laplacian at least `-√r`. -/
theorem exists_one_sub_norm_sq_alphaPath_le (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h →
    (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) → (∀ t y, -√r ≤ pathLaplacian e h t y) →
    (∀ t y, ‖alphaPath he u v z t y‖ ^ 2 < 1 / 2 → h t y ≤ 0) → ∀ t y,
      1 - ‖alphaPath he u v z t y‖ ^ 2 ≤ κ * Real.exp (-(√r * h t y / 5)) + κ / r := by
  obtain ⟨κ, hκ, H⟩ := exists_one_sub_norm_sq_alphaPath_le_of_unit hdir hn hv hb
  refine ⟨κ + 1, by positivity, fun r hr z B hz hB h hh hh1 hh2 hh3 t y => ?_⟩
  have hr0 : 0 < r := (add_pos hκ zero_lt_one).trans_le hr
  rcases lt_or_ge 0 (h t y) with h0 | h0
  · have h1 := H r ((le_add_of_nonneg_right zero_le_one).trans hr) z B hz hB h hh hh1 hh2
      (fun t y h0 =>
      ⟨.of_forall hv1, not_lt.1 fun hm => h0.not_ge (hh3 t y hm)⟩) t y h0
    refine h1.trans ?_
    gcongr <;> linarith
  · have h1 : 1 ≤ Real.exp (-(√r * h t y / 5)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg r) h0
      exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg this (by norm_num))
    have h2 : 0 ≤ κ * Real.exp (-(√r * h t y / 5)) := by positivity
    have h3 : 0 ≤ (κ + 1) / r := by positivity
    linarith [sq_nonneg ‖alphaPath he u v z t y‖]

end SeibergWitten.LargeField
