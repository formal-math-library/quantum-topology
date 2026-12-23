/-
Almost eigenvectors of a regular operator subconverge to eigenvectors in a scale of norms.
-/
import Canon.Lemmas.SpectralFlow.RegularOperator
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Seminorm

/-!
# Almost eigenvectors

Let the inverse of a regular operator gain one step in a scale of norms.  Unit vectors which satisfy
the equation of an eigenvector up to a small multiple of themselves, in the norms from the second
one on, subconverge to an eigenvector in all norms.

## Main result

* `SpectralFlow.RegularOperator.exists_subseq_tendsto_eigenvector`.
-/

open Filter Module Asymptotics
open scoped Topology RealInnerProductSpace

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- **Almost eigenvectors subconverge** to eigenvectors. -/
theorem RegularOperator.exists_subseq_tendsto_eigenvector (hT : RegularOperator T)
    {N : ℕ → Seminorm ℝ S} (hN : Monotone N) (hN0 : ∀ v, N 0 v = ‖v‖)
    (hTN : ∀ k, ∃ C : ℝ, ∀ v, N (k + 1) v ≤ C * N k (T v)) {v : ℕ → S} (hv : ∀ n, ‖v n‖ = 1)
    {μ : ℕ → ℝ} {μ₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀))
    (h : ∀ k, 2 ≤ k → (fun n => N k (T (v n) - μ n • v n)) =o[atTop] fun n => N k (v n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, T w = μ₀ • w ∧
      ∀ k, Tendsto (fun n => N k (v (φ n) - w)) atTop (𝓝 0) := by
  have hTN' (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, N (k + 1) v ≤ C * N k (T v) :=
    (hTN k).elim fun C hC => ⟨|C|, abs_nonneg C, fun v => (hC v).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _))⟩
  choose C hC0 hC using hTN'
  obtain ⟨M, hM⟩ := hμ.abs.bddAbove_range
  have hM' (n : ℕ) : |μ n| ≤ M := hM (Set.mem_range_self n)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have hN' {j k : ℕ} (hjk : j ≤ k) (v : S) : N j v ≤ N k v := hN hjk v
  have hn (k : ℕ) (v : S) : ‖N k v‖ = N k v := Real.norm_of_nonneg (apply_nonneg _ _)
  have h1 (k n : ℕ) : N (k + 1) (v n) ≤ C k * (N k (T (v n) - μ n • v n) + M * N k (v n)) := by
    have h2 := map_add_le_add (N k) (T (v n) - μ n • v n) (μ n • v n)
    rw [sub_add_cancel, map_smul_eq_mul, Real.norm_eq_abs] at h2
    exact (hC k (v n)).trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hM' n) (apply_nonneg _ _)))) (hC0 k))
  -- the vectors are bounded in all norms
  have h2 (k : ℕ) : (fun n => N (k + 2) (v n)) =O[atTop] fun _ => (1 : ℝ) := by
    induction k with
    | zero =>
      set D := C 1 * (1 + M * C 0)
      have hD : 0 ≤ D := mul_nonneg (hC0 1) (by have := hC0 0; positivity)
      refine .of_bound (2 * (C 1 * (M * (C 0 * M))))
        (((h 2 le_rfl).bound (c := 1 / (2 * (D + 1))) (by positivity)).mono fun n hR => ?_)
      rw [hn, hn] at hR
      rw [hn, norm_one, mul_one]
      have h3 : N 1 (v n) ≤ C 0 * (N 2 (T (v n) - μ n • v n) + M) := by
        refine (h1 0 n).trans (mul_le_mul_of_nonneg_left ?_ (hC0 0))
        rw [hN0 (v n), hv, mul_one]
        exact add_le_add (hN' (Nat.zero_le 2) _) le_rfl
      have h4 : N 2 (v n) ≤ C 1 * (N 2 (T (v n) - μ n • v n) + M * N 1 (v n)) :=
        (h1 1 n).trans (mul_le_mul_of_nonneg_left (add_le_add (hN' one_le_two _) le_rfl) (hC0 1))
      have h5 : D * N 2 (T (v n) - μ n • v n) ≤ N 2 (v n) / 2 := by
        refine (mul_le_mul_of_nonneg_left hR hD).trans ?_
        rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [apply_nonneg (N 2) (v n)]
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hM0) (hC0 1)
      simp only [D] at h5
      rw [zero_add]
      nlinarith
    | succ k ih =>
      refine (IsBigO.of_bound (C (k + 2)) (.of_forall fun n => ?_)).trans
        (((h (k + 2) (by lia)).isBigO.trans ih).add (ih.const_mul_left M))
      rw [hn, Real.norm_of_nonneg (add_nonneg (apply_nonneg _ _)
        (mul_nonneg hM0 (apply_nonneg _ _)))]
      exact h1 (k + 2) n
  -- the equation holds in the limit
  have h3 (k : ℕ) : Tendsto (fun n => N k (T (v n) - μ₀ • v n)) atTop (𝓝 0) := by
    have h4 := ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hμ)).norm_left.mul_isBigO
      (h2 k)
    simp only [mul_one] at h4
    refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_) ((isLittleO_one_iff ℝ).1
      (((h (k + 2) (by lia)).trans_isBigO (h2 k)).add h4))
    have h5 := map_add_le_add (N (k + 2)) (T (v n) - μ n • v n) ((μ n - μ₀) • v n)
    rw [map_smul_eq_mul, sub_smul, sub_add_sub_cancel] at h5
    exact (hN' (k.le_add_right 2) _).trans h5
  have h4 := h3 0
  simp only [hN0] at h4
  obtain ⟨K, hK⟩ := h4.bddAbove_range
  obtain ⟨φ, hφ, hφ'⟩ := hT.exists_cauchySeq_subseq (max 1 (K + |μ₀|)) v
    (fun n => (hv n).trans_le (le_max_left _ _)) fun n => by
      have h5 := norm_add_le (T (v n) - μ₀ • v n) (μ₀ • v n)
      rw [sub_add_cancel, norm_smul, hv, mul_one, Real.norm_eq_abs] at h5
      exact h5.trans ((add_le_add (hK (Set.mem_range_self n)) le_rfl).trans (le_max_right _ _))
  have hs (y z : S) : ⟪y, T z - μ₀ • z⟫ = ⟪T y - μ₀ • y, z⟫ := by
    rw [inner_sub_left, inner_sub_right, hT.isSymmetric, real_inner_smul_left,
      real_inner_smul_right]
  have h5 (z : S) : Tendsto (fun n => ⟪v (φ n), T z - μ₀ • z⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa using (h4.comp hφ.tendsto_atTop).mul_const ‖z‖)
    rw [hs]
    exact norm_inner_le_norm _ _
  obtain ⟨w, hw⟩ := hT.exists_tendsto μ₀ _ hφ' h5
  have hTw : T w = μ₀ • w := by
    refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rw [← hs]
    exact tendsto_nhds_unique (hw.inner tendsto_const_nhds) (h5 (T w - μ₀ • w))
  refine ⟨φ, hφ, w, hTw, fun k => ?_⟩
  induction k with
  | zero =>
    simp only [hN0]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hw
  | succ k ih =>
    have h6 := (((h3 k).comp hφ.tendsto_atTop).add (ih.const_mul |μ₀|)).const_mul (C k)
    simp only [mul_zero, add_zero] at h6
    refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => (hC k _).trans
      (mul_le_mul_of_nonneg_left ?_ (hC0 k))) h6
    have h7 := map_add_le_add (N k) (T (v (φ n)) - μ₀ • v (φ n)) (μ₀ • (v (φ n) - w))
    rw [map_smul_eq_mul, Real.norm_eq_abs, smul_sub, sub_add_sub_cancel, ← hTw, ← map_sub] at h7
    exact h7

end SpectralFlow
