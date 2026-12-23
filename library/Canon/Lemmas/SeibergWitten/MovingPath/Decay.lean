/-
Exponential decay of solutions for a large field that changes in time, away from their zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Decay
import Canon.Lemmas.SeibergWitten.LargeField.GradientLaplacian
import Canon.Lemmas.SeibergWitten.LargeField.VacuumMeans
import Canon.Lemmas.SeibergWitten.MovingPath.PartLengths
import Canon.Lemmas.SeibergWitten.MovingPath.PointBounds

/-!
# Exponential decay away from the zeros

Let `α` and `β` be the parts of the spinor of a solution along the vacuum and across it, for the
perturbation `r l v` with large `r`, where the direction `v` and the length `l` of the field change
in time. Where `2 |α|² ≥ l` a convex function of `1 - |α|² / l` plus a multiple of `|β|² / l` is a
subsolution of `3 Δ P = r l P`, up to a constant. So it decays exponentially.

## Main results

* `SeibergWitten.MovingPath.exists_one_sub_norm_sq_alphaField_le`: the decay.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- The change of the Laplacian of `m ^ 2` under multiplication with the function `q ^ 2`. Here `a`
is the Laplacian of that function and `S` is the scalar product of the derivatives. -/
theorem abs_laplacian_mul_sub_le {K D E l q r m G T c x a S : ℝ} (hq : q ^ 2 * l = 1) (hl : l ≤ D)
    (hm : 0 ≤ m) (hG : 0 ≤ G) (hT : m + G ≤ T) (hx : |x - (2 * G ^ 2 + r * c * m ^ 2)| ≤ K * m * T)
    (ha : |a| ≤ E) (hS : |S| ≤ 2 * m * G * E) :
    |m ^ 2 * a + x * q ^ 2 + 2 * S - (2 * (q * G) ^ 2 + r * l * (q ^ 2 * c) * (q * m) ^ 2)| ≤
      (K + 4 * D * E) * (q * m) * (q * T) := by
  have hE : 0 ≤ E := (abs_nonneg a).trans ha
  have h1 : m ^ 2 * a + x * q ^ 2 + 2 * S -
      (2 * (q * G) ^ 2 + r * l * (q ^ 2 * c) * (q * m) ^ 2) =
        q ^ 2 * (x - (2 * G ^ 2 + r * c * m ^ 2)) + m ^ 2 * a + 2 * S := by
    linear_combination (-r * c * q ^ 2 * m ^ 2) * hq
  have h2 : |q ^ 2 * (x - (2 * G ^ 2 + r * c * m ^ 2))| ≤ q ^ 2 * (K * m * T) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg q)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg q)
  have h3 : |m ^ 2 * a| ≤ m ^ 2 * E := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg m)
  have h4 : |2 * S| ≤ 2 * (2 * m * G * E) := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left hS zero_le_two
  have h5 : m ^ 2 * E + 2 * (2 * m * G * E) ≤ 4 * E * m * T := by
    have : 4 * E * m * (m + G) ≤ 4 * E * m * T := by gcongr
    linarith [mul_nonneg (sq_nonneg m) hE]
  have h6 : 4 * E * m * T * (q ^ 2 * l) ≤ 4 * E * m * T * (q ^ 2 * D) := by
    have : 0 ≤ T := (add_nonneg hm hG).trans hT
    gcongr
  rw [hq, mul_one] at h6
  rw [h1]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The change of the square `P` of the length of the derivative of `m ^ 2` under multiplication
with the function `q ^ 2`. Here `Q` is the square of the length of the new derivative, `S` is the
scalar product of the derivatives of `m ^ 2` and `q ^ 2`, and `R` is the square of the length of
that of `q ^ 2`. -/
theorem two_mul_scaled_sq_le {C D E l q m A B P Q R S : ℝ} (hq0 : 0 ≤ q) (hq : q ^ 2 * l = 1)
    (hl : l ≤ D) (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hP : 2 * m ^ 2 * A ^ 2 ≤ P + C * m ^ 2 * (A * (B + m) + (B + m) ^ 2))
    (hQ : Q = q ^ 4 * P + 2 * q ^ 2 * m ^ 2 * S + m ^ 4 * R) (hS : |S| ≤ 2 * m * A * E) :
    2 * (q * m) ^ 2 * (q * A) ^ 2 ≤ Q + (C + 4 * D * E) * (q * m) ^ 2 *
      (q * A * (q * B + q * m) + (q * B + q * m) ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_left hP (pow_nonneg hq0 4)
  have h2 : -(2 * q ^ 2 * m ^ 2 * S) ≤ 2 * q ^ 2 * m ^ 2 * (2 * m * A * E) := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hS)
      (show 0 ≤ 2 * q ^ 2 * m ^ 2 by positivity)
    linarith
  have h3 : 4 * q ^ 2 * m ^ 3 * A * E * (q ^ 2 * l) ≤ 4 * q ^ 2 * m ^ 3 * A * E * (q ^ 2 * D) := by
    gcongr
  rw [hq, mul_one] at h3
  have hD : 0 ≤ D := by
    by_contra h
    have : q ^ 2 * l ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (by linarith)
    linarith
  have h4 : 4 * D * E * q ^ 4 * m ^ 2 * (A * m) ≤
      4 * D * E * q ^ 4 * m ^ 2 * (A * (B + m) + (B + m) ^ 2) := by
    gcongr
    nlinarith [mul_nonneg hA hB, sq_nonneg (B + m)]
  have h5 : 0 ≤ m ^ 4 * R := by positivity
  rw [hQ]
  linarith

/-- The inequality behind the decay, for the quotients of the lengths by that of the field. -/
theorem le_laplacian_of_scaled_bounds {K C D E L κ l r N m s A B a x y P Q R S S' : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 1 ≤ D * l) (hlD : l ≤ D) (hl : 0 < l) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hL : 648 * (C + 4 * D * E) ^ 2 + 18 * (C + 4 * D * E) + 14 ≤ L) (hκ : 0 ≤ κ)
    (hr : (8 * κ + 6 * (5 * L * (K + 4 * D * E) ^ 2 + 1)) * D ≤ r) (hN : 0 ≤ N) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : N ^ 2 = m ^ 2 + s ^ 2) (hN1 : N ^ 2 ≤ l + κ / r)
    (hml : l ≤ 2 * m ^ 2)
    (hx : |x - (2 * A ^ 2 + r * (N ^ 2 - l) * m ^ 2)| ≤ K * m * (N + A + B))
    (hy : |y - (2 * B ^ 2 + r * (N ^ 2 + l) * s ^ 2)| ≤ K * s * (N + A + B)) (ha : |a| ≤ E)
    (hP : 2 * m ^ 2 * A ^ 2 ≤ P + C * m ^ 2 * (A * (B + m) + (B + m) ^ 2))
    (hQ : Q = l⁻¹ ^ 2 * P + 2 * l⁻¹ * m ^ 2 * S + m ^ 4 * R) (hS : |S| ≤ 2 * m * A * E)
    (hS' : |S'| ≤ 2 * s * B * E) :
    m ^ 2 * l⁻¹ + s ^ 2 * l⁻¹ ≤ 2 ∧
    r * l / 3 * (((2 - m ^ 2 * l⁻¹) ^ 5 - 1) / 5 + L * (s ^ 2 * l⁻¹)) -
        (16 * (K + 4 * D * E) + 272 * (K + 4 * D * E) ^ 2 + 5184 * (C + 4 * D * E) ^ 2 +
          144 * (C + 4 * D * E) + L ^ 2 * (K + 4 * D * E) ^ 2 + 2 * κ) ≤
      -(2 - m ^ 2 * l⁻¹) ^ 4 * (m ^ 2 * a + x * l⁻¹ + 2 * S) + 4 * (2 - m ^ 2 * l⁻¹) ^ 3 * Q +
        L * (s ^ 2 * a + y * l⁻¹ + 2 * S') := by
  obtain ⟨q, hq0, hq⟩ : ∃ q, 0 < q ∧ q ^ 2 = l⁻¹ :=
    ⟨√l⁻¹, Real.sqrt_pos.2 (inv_pos.2 hl), Real.sq_sqrt (inv_nonneg.2 hl.le)⟩
  have hql : q ^ 2 * l = 1 := by rw [hq, inv_mul_cancel₀ hl.ne']
  have hD0 : 0 < D := hl.trans_le hlD
  have hmN : m ≤ N := (sq_le_sq₀ hm hN).1 (by linarith [sq_nonneg s])
  have hsN : s ≤ N := (sq_le_sq₀ hs hN).1 (by linarith [sq_nonneg m])
  rw [← hq] at hQ ⊢
  have h1 := abs_laplacian_mul_sub_le hql hlD hm hA (by linarith) hx ha hS
  have h2 := abs_laplacian_mul_sub_le hql hlD hs hB (by linarith) hy ha hS'
  have h3 := two_mul_scaled_sq_le (Q := Q) hq0.le hql hlD hm hA hB hE hR hP
    (by linear_combination hQ) hS
  set K' := K + 4 * D * E
  set C' := C + 4 * D * E
  have hK' : 0 ≤ K' := by positivity
  have hC' : 0 ≤ C' := by positivity
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hLK : 0 ≤ 5 * L * K' ^ 2 := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have h4 : 8 * κ + 6 * (5 * L * K' ^ 2 + 1) ≤ r * l := by
    calc _ ≤ (8 * κ + 6 * (5 * L * K' ^ 2 + 1)) * (D * l) :=
          le_mul_of_one_le_right (by positivity) hD
      _ ≤ r * l := by rw [← mul_assoc]; gcongr
  have h5 : (q * N) ^ 2 ≤ 1 + κ / (r * l) := by
    have h9 := mul_le_mul_of_nonneg_left hN1 (sq_nonneg q)
    rw [mul_add, hql, hq] at h9
    rw [mul_pow, hq]
    refine h9.trans_eq ?_
    field_simp
  have h6 : κ / (r * l) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h7 : m ^ 2 * q ^ 2 = (q * m) ^ 2 := by ring
  have h8 : s ^ 2 * q ^ 2 = (q * s) ^ 2 := by ring
  have h9 : (q * N) ^ 2 = (q * m) ^ 2 + (q * s) ^ 2 := by linear_combination q ^ 2 * h
  rw [h7, h8]
  refine ⟨by linarith, le_laplacian_of_decay_bounds (N := q * N) (A := q * A) (B := q * B) hK' hC'
    hκ hL (by positivity) (by linarith) (by linarith) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) h9 h5
    (by linarith [mul_le_mul_of_nonneg_left hml (sq_nonneg q)]) ?_ ?_ h3⟩
  · have h10 : (q * N) ^ 2 - 1 = q ^ 2 * (N ^ 2 - l) := by linear_combination hql
    rw [h10, ← mul_add, ← mul_add]
    exact h1
  · have h10 : (q * N) ^ 2 + 1 = q ^ 2 * (N ^ 2 + l) := by linear_combination -hql
    rw [h10, ← mul_add, ← mul_add]
    exact h2

/-- Bounds for the function whose decay is shown. -/
theorem one_sub_le_of_add_le {L p s : ℝ} (hL : 0 ≤ L) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : p + s ≤ 2) :
    1 - p ≤ ((2 - p) ^ 5 - 1) / 5 + L * s ∧ ((2 - p) ^ 5 - 1) / 5 + L * s ≤ 7 + 2 * L := by
  constructor
  · have h1 := one_add_mul_le_pow (a := 1 - p) (by linarith) 5
    have h2 : 1 + (1 - p) = 2 - p := by ring
    rw [h2] at h1
    push_cast at h1
    linarith [mul_nonneg hL hs]
  · have h1 : (2 - p) ^ 5 ≤ 2 ^ 5 :=
      (Odd.strictMono_pow (R := ℝ) (n := 5) (by decide)).monotone (by linarith)
    have h2 : L * s ≤ L * 2 := by gcongr; linarith
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The inverse of the length of a field has bounded derivatives. -/
theorem exists_inv_length (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : ℝ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∃ E, 0 ≤ E ∧ ∀ l v t y, IsFieldAt e D l v t y →
      k (l t y) = (l t y)⁻¹ ∧ ∑ i, |pathDeriv e i (fun t y => k (l t y)) t y| ≤ E ∧
        |pathLaplacian e (fun t y => k (l t y)) t y| ≤ E := by
  obtain ⟨k, hk, hk1⟩ : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ x, (|D| + 1)⁻¹ ≤ x → k x = x⁻¹ := by
    have hc : 0 < (|D| + 1)⁻¹ := by positivity
    obtain ⟨ρ, hρ, h⟩ := exists_contDiff_eq_inv_sqrt hc
    exact ⟨fun x => ρ x ^ 2, hρ.pow 2, fun x hx => by
      simp only [h x hx, inv_pow, Real.sq_sqrt (hc.le.trans hx)]⟩
  have hk' : ContDiff ℝ ∞ (deriv k) := hk.iterate_deriv 1
  have hk'' : ContDiff ℝ ∞ (deriv (deriv k)) := hk.iterate_deriv 2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := D)).exists_bound_of_continuousOn
    hk'.continuous.continuousOn
  obtain ⟨C', hC'⟩ := (isCompact_Icc (a := 0) (b := D)).exists_bound_of_continuousOn
    hk''.continuous.continuousOn
  refine ⟨k, hk, |C| * |D| + |C'| * D ^ 2, by positivity, fun l v t y h => ?_⟩
  obtain ⟨hD1, hl0, hlD⟩ := h.length_bounds
  have hD : 0 ≤ D := by linarith
  have hl : l t y ∈ Icc 0 D := ⟨hl0.le, hlD⟩
  have h1 : ∑ i, |pathDeriv e i l t y| ≤ D :=
    ((Finset.sum_le_sum fun i _ => norm_le_derivSize 2 (pathDeriv e i l) t y).trans
      (sum_derivSize_pathDeriv_le 2 l t y)).trans h.derivSize_length_le
  have h2 : ∑ i, |pathDeriv e i (pathDeriv e i l) t y| ≤ D :=
    ((Finset.sum_le_sum fun i _ => derivSize_pathDeriv_le 0 (pathDeriv e i l) i t y).trans
      (sum_derivSize_pathDeriv_le 1 l t y)).trans ((derivSize_mono (by simp) l t y).trans
        h.derivSize_length_le)
  have h3 : |deriv k (l t y)| ≤ |C| := (hC _ hl).trans (le_abs_self C)
  have h4 : |deriv (deriv k) (l t y)| ≤ |C'| := (hC' _ hl).trans (le_abs_self C')
  refine ⟨hk1 _ ?_, ?_, ?_⟩
  · rw [inv_le_iff_one_le_mul₀' (by positivity)]
    exact h.one_le.trans (by gcongr; linarith [le_abs_self D])
  · simp only [pathDeriv_comp hk h.smooth_length, abs_mul, ← Finset.mul_sum]
    calc _ ≤ |C| * D := by gcongr
      _ ≤ _ := by rw [abs_of_nonneg hD]; linarith [mul_nonneg (abs_nonneg C') (sq_nonneg D)]
  · have h5 : |∑ i, pathDeriv e i l t y ^ 2| ≤ D ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [← sq_abs (pathDeriv e _ l t y)]
      exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _).trans (by gcongr)
    rw [pathLaplacian_comp he hk h.smooth_length, pathLaplacian]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hD]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans h2

/-- **A subsolution decays.** Let `h` be a function with derivative of length at most `1` and
Laplacian at least `-√r` that is not positive off the compact set `A`. On `A` let `P ≤ M`, and let
`3 D Δ P ≥ r P - 3 D κ` where `P` is positive. Then `P` is exponentially small in terms of `√r h`,
up to a multiple of `1 / r`. -/
theorem le_exp_add_of_le_pathLaplacian
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {P h : ℝ → Y → ℝ}
    (hP : IsSmoothFunctionFamily P) (hh : IsSmoothFunctionFamily h) {D M κ r : ℝ} (hD : 1 ≤ D)
    (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hr : 0 < r) (h1 : ∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1)
    (h2 : ∀ t y, -√r ≤ pathLaplacian e h t y) {A : Set (ℝ × Y)} (hA : IsCompact A)
    (hhA : ∀ t y, 0 < h t y → (t, y) ∈ A) (hPA : ∀ p ∈ A, P p.1 p.2 ≤ M ∧
      (0 < P p.1 p.2 → r / D / 3 * P p.1 p.2 - κ ≤ pathLaplacian e P p.1 p.2)) {t : ℝ} {y : Y}
    (hty : 0 < h t y) :
    P t y ≤ M * Real.exp (-(√r * h t y / (5 * D))) + (3 * κ + 3) * D / r := by
  have hD0 : 0 < D := by linarith
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 ≤ c ∧ c ^ 2 = D⁻¹ :=
    ⟨√D⁻¹, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hc1 : c ^ 2 ≤ 1 := hc.trans_le (inv_le_one_of_one_le₀ hD)
  have hrc : √(r / D) = √r * c := by
    rw [div_eq_mul_inv, ← hc, Real.sqrt_mul hr.le, Real.sqrt_sq hc0]
  have hch : IsSmoothFunctionFamily fun t y => c * h t y := hh.const_smul c
  have h3 (t : ℝ) (y : Y) : ∑ i, pathDeriv e i (fun t y => c * h t y) t y ^ 2 ≤ 1 := by
    simp only [pathDeriv_const_mul c hh, mul_pow, ← Finset.mul_sum]
    exact mul_le_one₀ hc1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (h1 t y)
  have h4 (t : ℝ) (y : Y) : -√(r / D) ≤ pathLaplacian e (fun t y => c * h t y) t y := by
    rw [pathLaplacian_const_mul he hh, hrc]
    linarith [mul_le_mul_of_nonneg_left (h2 t y) hc0]
  have h5 (t : ℝ) (y : Y) : √(r / D) * (c * h t y) / 5 = √r * h t y / (5 * D) := by
    rw [hrc]
    have : √r * c * (c * h t y) / 5 = c ^ 2 * (√r * h t y / 5) := by ring
    rw [this, hc]
    field_simp
  have hE : IsSmoothFunctionFamily fun t y => Real.exp (-(√(r / D) * (c * h t y) / 5)) :=
    (show ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(√(r / D) * x / 5)) by fun_prop).contMDiff.comp hch
  have hG : IsSmoothFunctionFamily fun t y => P t y -
      M * Real.exp (-(√(r / D) * (c * h t y) / 5)) - (3 * κ + 3) / (r / D) :=
    (hP.sub (hE.const_smul M)).sub contMDiff_const
  have h6 : 0 ≤ (3 * κ + 3) / (r / D) := by positivity
  have key := nonpos_of_pathLaplacian_pos he hG hA (W := {p | 0 < h p.1 p.2})
    (isOpen_lt continuous_const hh.continuous) (fun p hp => hhA p.1 p.2 hp) (fun p hp hp' => ?_)
    (fun p hp hp' => ?_) (hhA t y hty)
  · simp only [h5] at key
    have h7 : (3 * κ + 3) / (r / D) = (3 * κ + 3) * D / r := by field_simp
    linarith
  · have h7 : 1 ≤ Real.exp (-(√(r / D) * (c * h p.1 p.2) / 5)) := by
      rw [← Real.exp_zero, Real.exp_le_exp, h5]
      have : √r * h p.1 p.2 / (5 * D) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg r) (not_lt.1 hp')) (by positivity)
      linarith
    linarith [le_mul_of_one_le_right hM h7, (hPA p hp).1]
  · have h7 : 0 ≤ M * Real.exp (-(√(r / D) * (c * h p.1 p.2) / 5)) := by positivity
    exact one_pos.trans_le (one_le_pathLaplacian_sub_exp he hP hch (div_pos hr hD0) hM (h3 _ _)
      (h4 _ _) ((hPA p (hhA p.1 p.2 hp)).2 (by linarith)) hp')

variable [CompactSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The inequality behind the decay**, for a function `P` that is at least `1 - |α|² / l`. -/
theorem exists_le_pathLaplacian (D κ : ℝ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ l v z,
    IsSmoothFunctionFamily l → IsSmoothFunctionFamily v → MonopoleFloer.IsSmoothFamily z →
    ∃ P : ℝ → Y → ℝ, IsSmoothFunctionFamily P ∧ ∀ t y, IsFieldAt e D l v t y →
      IsBoundedAt he u l v κ r z t y → l t y ≤ 2 * ‖alphaField he u v z t y‖ ^ 2 →
      1 - ‖alphaField he u v z t y‖ ^ 2 / l t y ≤ P t y ∧ P t y ≤ C ∧
        r * l t y / 3 * P t y - C ≤ pathLaplacian e P t y := by
  obtain ⟨k, hk, E, hE, hkE⟩ := exists_inv_length he D
  obtain ⟨K, hK, hpart⟩ := exists_abs_pathLaplacian_parts_le hdir hn D
  obtain ⟨C, hC, hhol⟩ := exists_two_mul_gradientNorm_sq_le hdir hn D
  obtain ⟨L, hL⟩ : ∃ L, 648 * (C + 4 * |D| * E) ^ 2 + 18 * (C + 4 * |D| * E) + 14 = L := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, 16 * (K + 4 * |D| * E) + 272 * (K + 4 * |D| * E) ^ 2 +
    5184 * (C + 4 * |D| * E) ^ 2 + 144 * (C + 4 * |D| * E) + L ^ 2 * (K + 4 * |D| * E) ^ 2 +
      2 * |κ| = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (8 * |κ| + 6 * (5 * L * (K + 4 * |D| * E) ^ 2 + 1)) * |D| = R := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [← hL]; positivity
  have hB0 : 0 ≤ B := by rw [← hB]; positivity
  have hR0 : 0 ≤ R := by rw [← hR]; positivity
  refine ⟨B + (7 + 2 * L) + R, by positivity, fun r hr l v z hl hv hz => ?_⟩
  have hα₀ := isSmoothFunctionFamily_alphaField (he := he) hdir hv hz
  have hβ₀ := isSmoothFunctionFamily_betaField (he := he) hdir hv hz
  have hα := isSmoothFunctionFamily_norm_sq hα₀
  have hβ := isSmoothFunctionFamily_norm_sq hβ₀
  have hkl : IsSmoothFunctionFamily fun t y => k (l t y) := hk.contMDiff.comp hl
  have hp : IsSmoothFunctionFamily fun t y => ‖alphaField he u v z t y‖ ^ 2 * k (l t y) :=
    ContMDiff.mul hα hkl
  have hs : IsSmoothFunctionFamily fun t y => ‖betaField he u v z t y‖ ^ 2 * k (l t y) :=
    ContMDiff.mul hβ hkl
  have hF : IsSmoothFunctionFamily fun t y =>
      ((2 - ‖alphaField he u v z t y‖ ^ 2 * k (l t y)) ^ 5 - 1) / 5 :=
    (show ContDiff ℝ ∞ fun x : ℝ => ((2 - x) ^ 5 - 1) / 5 by fun_prop).contMDiff.comp hp
  refine ⟨fun t y => ((2 - ‖alphaField he u v z t y‖ ^ 2 * k (l t y)) ^ 5 - 1) / 5 +
    L * (‖betaField he u v z t y‖ ^ 2 * k (l t y)), hF.add (hs.const_smul L),
    fun t y hy hzy h2 => ?_⟩
  beta_reduce
  have hN : ‖(z t).2 y‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2 :=
    norm_sq_eq hy.eventually_dotProduct_self.self_of_nhds (hn y)
  obtain ⟨-, hl0, hlD⟩ := hy.length_bounds
  obtain ⟨hk1, hk2, hk3⟩ := hkE l v t y hy
  have hS {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f) :
      |∑ i, pathDeriv e i (fun t y => ‖f t y‖ ^ 2) t y *
        pathDeriv e i (fun t y => k (l t y)) t y| ≤
          2 * ‖f t y‖ * gradientNorm he u (fun t => (z t).1) f t y * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    calc _ ≤ ∑ i, 2 * (‖f t y‖ * gradientNorm he u (fun t => (z t).1) f t y) *
          |pathDeriv e i (fun t y => k (l t y)) t y| := by
            gcongr with i
            exact abs_pathDeriv_norm_sq_le hdir hn hf i t y
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← mul_assoc]
        have := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1) (f := f) t y
        gcongr
  have hQ : ∑ i, pathDeriv e i (fun t y => ‖alphaField he u v z t y‖ ^ 2 * k (l t y)) t y ^ 2 =
      (l t y)⁻¹ ^ 2 * ∑ i, pathDeriv e i (fun t y => ‖alphaField he u v z t y‖ ^ 2) t y ^ 2 +
        2 * (l t y)⁻¹ * ‖alphaField he u v z t y‖ ^ 2 *
          ∑ i, pathDeriv e i (fun t y => ‖alphaField he u v z t y‖ ^ 2) t y *
            pathDeriv e i (fun t y => k (l t y)) t y +
        ‖alphaField he u v z t y‖ ^ 4 * ∑ i, pathDeriv e i (fun t y => k (l t y)) t y ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := congrFun (congrFun (pathDeriv_smul (e := e) hα hkl i) t) y
    simp only [smul_eq_mul, hk1] at h5
    rw [h5]
    ring
  have hN1 : ‖(z t).2 y‖ ^ 2 ≤ l t y + |κ| / r := by
    have h3 := hzy.defect_nonneg
    rw [defect] at h3
    have h4 : κ / r ≤ |κ| / r := by
      have : 0 ≤ r := by linarith
      gcongr
      exact le_abs_self κ
    linarith
  obtain ⟨hx, hy'⟩ := hpart l v r z t y hy hzy.toIsPathAt
  obtain ⟨h3, h4⟩ := le_laplacian_of_scaled_bounds hK hC
    (hy.one_le.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hl0.le))
    (hlD.trans (le_abs_self D)) hl0 hE (Finset.sum_nonneg fun _ _ => sq_nonneg _) hL.le
    (abs_nonneg κ) (hR.trans_le (by linarith)) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _) hN hN1 h2 hx hy' hk3
    (hhol l v r z t y hy hzy.toIsPathAt) hQ (hS hα₀) (hS hβ₀)
  obtain ⟨h5, h6⟩ := one_sub_le_of_add_le hL0 (by positivity) (by positivity) h3
  have h7 : pathLaplacian e (fun t y =>
      ((2 - ‖alphaField he u v z t y‖ ^ 2 * k (l t y)) ^ 5 - 1) / 5 +
        L * (‖betaField he u v z t y‖ ^ 2 * k (l t y))) t y = _ :=
    pathLaplacian_add he hF (hs.const_smul L) t y
  simp only [smul_eq_mul] at h7
  rw [h7, pathLaplacian_pow_five he hp, pathLaplacian_const_mul he hs, pathLaplacian_mul he hα hkl,
    pathLaplacian_mul he hβ hkl, hk1, div_eq_mul_inv]
  exact ⟨h5, by linarith, le_trans (by linarith) h4⟩

include hdir hn in
/-- **Exponential decay away from the zeros.** Let `h` be a smooth function with derivative of
length at most `1` and Laplacian at least `-√r` that is not positive off the compact set `A`. On `A`
let the field have bounded derivatives, let the solution have the expected size, and let
`2 |α|² ≥ l`. Then `|α|²` is exponentially close to `l` in terms of `√r h`, up to a multiple of
`1 / r`. -/
theorem exists_one_sub_norm_sq_alphaField_le (D κ : ℝ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ l v z,
    IsSmoothFunctionFamily l → IsSmoothFunctionFamily v → MonopoleFloer.IsSmoothFamily z →
    ∀ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h → (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) →
    (∀ t y, -√r ≤ pathLaplacian e h t y) → ∀ A : Set (ℝ × Y), IsCompact A →
    (∀ t y, 0 < h t y → (t, y) ∈ A) →
    (∀ p ∈ A, IsFieldAt e D l v p.1 p.2 ∧ IsBoundedAt he u l v κ r z p.1 p.2 ∧
      l p.1 p.2 ≤ 2 * ‖alphaField he u v z p.1 p.2‖ ^ 2) → ∀ t y, 0 < h t y →
      1 - ‖alphaField he u v z t y‖ ^ 2 / l t y ≤ C * Real.exp (-(√r * h t y / C)) + C / r := by
  obtain ⟨C, hC, H⟩ := exists_le_pathLaplacian hdir hn D κ
  refine ⟨5 * (|D| + 1) + C + (3 * C + 3) * (|D| + 1), by positivity,
    fun r hr l v z hl hv hz h hh h1 h2 A hA hhA hA1 t y hty => ?_⟩
  have hD : 0 ≤ |D| := abs_nonneg D
  have hCD : 0 ≤ (3 * C + 3) * (|D| + 1) := by positivity
  have hr0 : C ≤ r := by linarith
  obtain ⟨P, hP, hPA⟩ := H r hr0 l v z hl hv hz
  have hA2 (p : ℝ × Y) (hp : p ∈ A) := hPA p.1 p.2 (hA1 p hp).1 (hA1 p hp).2.1 (hA1 p hp).2.2
  have h3 := le_exp_add_of_le_pathLaplacian he hP hh (D := |D| + 1) (by linarith)
    hC.le hC.le (hC.trans_le hr0) h1 h2 hA hhA (fun p hp => ⟨(hA2 p hp).2.1, fun h0 => ?_⟩) hty
  · refine (hA2 _ (hhA t y hty)).1.trans (h3.trans (add_le_add (mul_le_mul (by linarith)
      (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith)))) (Real.exp_pos _).le (by positivity))
          (div_le_div_of_nonneg_right (by linarith) (hC.le.trans hr0))))
  · refine le_trans ?_ (hA2 p hp).2.2
    have h4 := (hA1 p hp).1
    have h5 : (|D| + 1)⁻¹ ≤ l p.1 p.2 := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have := h4.length_bounds.2.1
      exact h4.one_le.trans (by gcongr; linarith [le_abs_self D])
    rw [div_eq_mul_inv r]
    gcongr
    exact hC.le.trans hr0

end SeibergWitten.MovingPath
