/-
Exponential decay of the excess of the curvature of a solution for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorExcess

/-!
# The excess of the curvature away from the zeros

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. Inside the region where `2 |α|² ≥ l` the excess of the length of the
anti-self-dual curvature over `r (l - |φ|²)` is bounded: its Laplacian is at least a multiple of `r`
times the excess, so what the boundary contributes decays exponentially.

## Main results

* `SeibergWitten.MovingPath.exists_le_exp_of_le_metricLaplacian`: subsolutions decay exponentially.
* `SeibergWitten.MovingPath.exists_excess_le`: the bound of the excess.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **Subsolutions decay.** Let `h` be a function with derivative of length at most `1` and
Laplacian at least `-√r` that is not positive off the compact set `A`. On `A` let `E ≤ T`, and where
`E` is positive let its Laplacian be at least `m r E - B r`. Then `E` is exponentially small in
terms of `√r h`, up to the constant `B / m + 1`. -/
theorem exists_le_exp_of_le_metricLaplacian {m : ℝ} (hm : 0 < m) : ∃ C, 1 ≤ C ∧ ∀ r, C ≤ r →
    ∀ T, 0 ≤ T → ∀ B (E h : ℝ → Y → ℝ), IsSmoothFunctionFamily E → IsSmoothFunctionFamily h →
    (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) → (∀ t y, -√r ≤ pathLaplacian e h t y) →
    ∀ A : Set (ℝ × Y), IsCompact A → (∀ t y, 0 < h t y → (t, y) ∈ A) →
    (∀ p ∈ A, E p.1 p.2 ≤ T) → 0 ≤ B → (∀ t y, 0 < h t y → 0 < E t y →
      m * r * E t y - B * r ≤ metricLaplacian he E t y) → ∀ t y, 0 < h t y →
      E t y ≤ T * Real.exp (-(√r * h t y / C)) + (B / m + 1) := by
  obtain ⟨K, hK, hdiv⟩ := exists_norm_le_of_continuous
    fun j => (contMDiff_frameDivergence he j).continuous
  obtain ⟨C, hC, hCm, hCK⟩ : ∃ C : ℝ, 1 ≤ C ∧ 3 / C ≤ m ∧ (3 * K) ^ 2 ≤ C := by
    have h1 := div_pos three_pos hm
    have h2 := sq_nonneg (3 * K)
    refine ⟨1 + 3 / m + (3 * K) ^ 2, by linarith, ?_, by linarith⟩
    rw [div_le_iff₀ (by linarith), ← div_le_iff₀' hm]
    linarith
  refine ⟨C, hC, fun r hr T hT B E h hE hh h1 h2 A hA hhA hET hB hEΔ t y ht => ?_⟩
  have hr0 : 0 < r := by linarith
  have hq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hqK : 3 * K ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  set φ : ℝ → ℝ := fun x => T * Real.exp (-(√r * x / C)) with hφ
  have hφs : ContDiff ℝ ∞ φ := by fun_prop
  have hφ0 (x : ℝ) : 0 ≤ φ x := by positivity
  have hφ' (x : ℝ) : HasDerivAt φ (-(√r / C) * φ x) x := by
    refine ((((hasDerivAt_id' x).const_mul √r).div_const C).fun_neg.exp.const_mul T).congr_deriv ?_
    simp only [φ]
    ring
  have hφ1 (x : ℝ) : deriv φ x = -(√r / C) * φ x := (hφ' x).deriv
  have hφ2 (x : ℝ) : deriv (deriv φ) x = r / C ^ 2 * φ x := by
    rw [funext hφ1, ((hφ' x).const_mul _).deriv]
    linear_combination φ x / C ^ 2 * hq
  have hφT {x : ℝ} (hx : x ≤ 0) : T ≤ φ x := le_mul_of_one_le_right hT (Real.one_le_exp
    (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (Real.sqrt_nonneg r) hx) (by linarith))))
  clear_value φ
  have hX : IsSmoothFunctionFamily fun t y => φ (h t y) := hφs.contMDiff.comp hh
  have hXΔ (t : ℝ) (y : Y) : metricLaplacian he (fun t y => φ (h t y)) t y ≤
      m * r * φ (h t y) := by
    have h3 (j : Fin 3) : -K ≤ frameDivergence he j y * frameDeriv e j (h t) y := by
      have h4 : frameDeriv e j (h t) y ^ 2 ≤ 1 := (Finset.single_le_sum
        (f := fun i => pathDeriv e i h t y ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ (some j))).trans (h1 t y)
      have h5 := mul_le_mul (hdiv j y) (abs_le_one_iff_mul_self_le_one.2 (by linarith))
        (abs_nonneg _) hK
      rw [Real.norm_eq_abs, ← abs_mul, mul_one] at h5
      exact (abs_le.1 h5).1
    have h4 : -(2 * √r) ≤ metricLaplacian he h t y := by
      have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      push_cast at h5
      rw [metricLaplacian]
      linarith [h2 t y]
    rw [metricLaplacian_comp he hφs hh, hφ2, hφ1]
    have h5 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (by positivity : 0 ≤ √r / C) (hφ0 (h t y)))
    have h6 := mul_le_mul_of_nonneg_left (h1 t y)
      (mul_nonneg (by positivity : 0 ≤ r / C ^ 2) (hφ0 (h t y)))
    have h7 : r / C ^ 2 ≤ r / C := div_le_div_of_nonneg_left hr0.le (by linarith) (by nlinarith)
    have h8 := mul_le_mul_of_nonneg_right h7 (hφ0 (h t y))
    have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm hr0.le) (hφ0 (h t y))
    have h10 : √r / C * φ (h t y) * -(2 * √r) = -(2 * (r / C * φ (h t y))) := by
      linear_combination -2 * φ (h t y) / C * hq
    have h11 : r * (3 / C) * φ (h t y) = 3 * (r / C * φ (h t y)) := by ring
    linarith
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => B / m + 1 := contMDiff_const
  have key := nonpos_of_metricLaplacian_pos he ((hE.sub hX).sub hc) hA (V := {p | 0 < h p.1 p.2})
    (isOpen_lt continuous_const hh.continuous) (fun p hp => hhA p.1 p.2 hp) (fun p hp hp' => ?_)
    (fun p hp h0 => ?_) (hhA t y ht)
  · rw [hφ] at key
    linarith
  · linarith [hET p hp, hφT (not_lt.1 hp'), div_nonneg hB hm.le]
  · have h3 := hEΔ p.1 p.2 hp (by linarith [hφ0 (h p.1 p.2), div_nonneg hB hm.le])
    rw [metricLaplacian_sub he (hE.sub hX) hc, metricLaplacian_sub he hE hX,
      metricLaplacian_const, sub_zero]
    have h4 := mul_pos (mul_pos hm hr0) h0
    have h5 : m * r * (B / m + 1) = B * r + m * r := by field_simp
    linarith [hXΔ p.1 p.2, mul_pos hm hr0]

variable [T2Space Y] {he} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The excess away from the zeros.** Let `h` be a function with derivative of length at most `1`
and Laplacian at least `-√r` that is not positive off the compact set `A`. On `A` let the field have
bounded derivatives, let the solution have the expected size, and let `2 |α|² ≥ l`. Then the excess
is bounded, up to a multiple of `√r` that is exponentially small in terms of `√r h`. -/
theorem exists_excess_le (D κ : ℝ) : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ l v z (h : ℝ → Y → ℝ),
    IsSmoothFunctionFamily h → (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) →
    (∀ t y, -√r ≤ pathLaplacian e h t y) → ∀ A : Set (ℝ × Y), IsCompact A →
    (∀ t y, 0 < h t y → (t, y) ∈ A) →
    (∀ p ∈ A, IsFieldAt e D l v p.1 p.2 ∧ IsBoundedAt he u l v κ r z p.1 p.2 ∧
      l p.1 p.2 ≤ 2 * ‖alphaField he u v z p.1 p.2‖ ^ 2) → ∀ t y, 0 < h t y →
      excess he u l r z t y ≤ C * (√r * Real.exp (-(√r * h t y / C)) + 1) := by
  obtain ⟨K, hK, hΔ⟩ := exists_le_metricLaplacian_excess hdir hn D
  set N := |D| + 1
  have hN : 0 < N := by positivity
  obtain ⟨C, hC, hdecay⟩ := exists_le_exp_of_le_metricLaplacian he (m := 1 / (4 * N))
    (by positivity)
  set B := K * (1 + (N + |κ|))
  have hB : 0 ≤ B := by positivity
  have hκ := abs_nonneg κ
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ : ∃ M, C ≤ M ∧ 4 * N * K ≤ M ∧ |κ| ≤ M ∧
      B / (1 / (4 * N)) + 1 ≤ M := by
    have h1 : 0 ≤ B / (1 / (4 * N)) := by positivity
    have h2 : 0 ≤ 4 * N * K := by positivity
    exact ⟨C + 4 * N * K + |κ| + (B / (1 / (4 * N)) + 1), by linarith, by linarith, by linarith,
      by linarith⟩
  refine ⟨M, by linarith, fun r hr l v z h hh h1 h2 A hA hhA H t y ht => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hq {p : ℝ × Y} (hp : p ∈ A) : 1 ≤ 2 * N * ‖(z p.1).2 p.2‖ ^ 2 ∧
      ‖(z p.1).2 p.2‖ ^ 2 ≤ N + |κ| := by
    obtain ⟨h3, h4, h5⟩ := H p hp
    obtain ⟨-, h8, h6⟩ := h3.length_bounds
    have h9 := norm_sq_eq (φ := (z p.1).2 p.2) h3.eventually_dotProduct_self.self_of_nhds (hn p.2)
    have h10 : 0 ≤ l p.1 p.2 - ‖(z p.1).2 p.2‖ ^ 2 + κ / r := h4.defect_nonneg
    have h11 : κ / r ≤ |κ| := (div_le_div_of_nonneg_right (le_abs_self κ) hr0.le).trans
      (div_le_self hκ hr1)
    have h12 : D ≤ N := by linarith [le_abs_self D]
    have h13 : l p.1 p.2 ≤ 2 * ‖(z p.1).2 p.2‖ ^ 2 := by
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      rw [h9]
      exact le_add_of_nonneg_right (sq_nonneg _)
    constructor
    · linarith [mul_le_mul_of_nonneg_right h12 h8.le, mul_le_mul_of_nonneg_left h13 hN.le,
        h3.one_le]
    · linarith
  obtain ⟨h3, h4, -⟩ := H _ (hhA t y ht)
  have hE : IsSmoothFunctionFamily (excess he u l r z) :=
    isSmoothFunctionFamily_excess hdir h3.smooth_length h4.smooth
  refine (hdecay r (by linarith) (|κ| * √r) (by positivity) B _ h hE hh h1 h2 A hA hhA
    (fun p hp => ?_) hB (fun s x hs h0 => ?_) t y ht).trans ?_
  · exact (H p hp).2.1.excess_le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self κ) (Real.sqrt_nonneg r))
  · obtain ⟨h5, h6, -⟩ := H _ (hhA s x hs)
    obtain ⟨h7, h8⟩ := hq (hhA s x hs)
    have h9 := hΔ l v r z s x hr1 h5 h6.toIsPathAt
    rw [abs_of_pos h0] at h9
    have h10 : 1 / (4 * N) * r + K ≤ r * ‖(z s).2 x‖ ^ 2 := by
      have h11 : 1 / (2 * N) ≤ ‖(z s).2 x‖ ^ 2 := (div_le_iff₀' (by positivity)).2 h7
      have h12 : K ≤ r / (4 * N) := (le_div_iff₀' (by positivity)).2 (by linarith)
      have h13 : 1 / (4 * N) * r + r / (4 * N) = r * (1 / (2 * N)) := by
        field_simp
        norm_num
      linarith [mul_le_mul_of_nonneg_left h11 hr0.le]
    have h11 := mul_le_mul_of_nonneg_right h10 h0.le
    have h12 := mul_le_mul_of_nonneg_left (add_le_add_right h8 1) (mul_nonneg hK hr0.le)
    linarith [show B * r = K * r * (1 + (N + |κ|)) from mul_right_comm _ _ _]
  · have h5 : Real.exp (-(√r * h t y / C)) ≤ Real.exp (-(√r * h t y / M)) :=
      Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by linarith)
        (by linarith)))
    have h6 : |κ| * √r * Real.exp (-(√r * h t y / C)) ≤
        M * √r * Real.exp (-(√r * h t y / M)) := by
      have h6 : 0 ≤ M * √r := mul_nonneg (by linarith) (Real.sqrt_nonneg r)
      gcongr
    linarith

end SeibergWitten.MovingPath
