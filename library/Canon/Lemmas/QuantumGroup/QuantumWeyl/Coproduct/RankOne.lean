/-
The coproduct of the quantum Weyl element of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.AlternatingSum
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Intertwining
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# `Δ w = (w ⊗ w) R` for quantum `sl₂`

Let `V`, `W` be integrable modules of quantum `sl₂` at `v = r ^ 4` with string reversals `w₁`,
`w₂`, and let `wM` be a string reversal of `V ⊗ W` for the coproduct.  Then
`wM = (w₁ ⊗ w₂) R`.

Both sides satisfy the same commutation rules with `EM` and `FM`, so that it suffices to compare
them on `t = u ⊗ F^(s) z` for highest weight vectors `u`, `z` of weights `m`, `n`, and by
induction on `s` the difference `D t` is killed by `FM`.  It vanishes as soon as it lies in the
image of `EM`, and modulo this image `wM t` is `r ^ (l ^ 2) FM^(l) t`, `l = m + n - 2 s`, a
multiple of `F^(m) u ⊗ F^(n-s) z` by the alternating sum
`∑ d, (-1)^d v^d [s choose d] [n-s+d choose s] = (-1)^s v^(s (n-s+1))`.

* `Crystal.IsTensorRMatrix.eq_map_comp`: the theorem.
-/

namespace Crystal

open QuantumGroup
open scoped TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- `[n + 1 - k] [n+1 choose k] = [n + 1] [n choose k]` for `k ≤ n`. -/
theorem qInt_mul_qBinomial_succ_left {v : Kˣ} (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) {n k : ℕ}
    (hk : k ≤ n) :
    qInt v ((n : ℤ) + 1 - k) * qBinomial v (n + 1) k = qInt v ((n : ℤ) + 1) * qBinomial v n k := by
  have h1 := qBinomial_mul_qFactorial v (show k ≤ n + 1 by omega)
  have h2 := qBinomial_mul_qFactorial v hk
  rw [show n + 1 - k = n - k + 1 by omega, qFactorial_succ, qFactorial_succ,
    show ((n - k : ℕ) : ℤ) + 1 = (n : ℤ) + 1 - k by omega] at h1
  refine mul_right_cancel₀
    (mul_ne_zero (qFactorial_ne_zero_of_not_root hv k)
      (qFactorial_ne_zero_of_not_root hv (n - k))) ?_
  linear_combination h1 - qInt v ((n : ℤ) + 1) * h2

/-- Modulo the image of `E`, a string reversal agrees on the vectors of weight `l ≥ 0` with
`r ^ (l ^ 2) F^(l)`. -/
theorem IsStringReversal.sub_mem_range_raise {r : Kˣ} {E F T w : Module.End K V}
    (hw : IsStringReversal r E F T w) (h : IsSl2 (r ^ 4) E F T) {l : ℕ} {x : V}
    (hx : T x = (((r ^ 4) ^ (l : ℤ) : Kˣ) : K) • x) :
    w x - ((r ^ (l ^ 2) : Kˣ) : K) • dividedPowerInt (r ^ 4) F (l : ℤ) x ∈ LinearMap.range E := by
  have hmem := mem_stringSpan_of_weight h.not_root h.weight_raise h.weight_lower h.comm
    h.nilpotent_raise h.nilpotent_lower hx
  refine Submodule.span_induction (p := fun x _ =>
    w x - ((r ^ (l ^ 2) : Kˣ) : K) • dividedPowerInt (r ^ 4) F (l : ℤ) x ∈ LinearMap.range E)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨j, M, u, hjM, hlM, hEu, hTu, rfl⟩
    rcases j with _ | j
    · obtain rfl : M = l := by omega
      have h1 := hw M 0 u (Nat.zero_le M) hEu hTu
      simp only [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, pow_zero, one_mul,
        mul_zero, zero_add, Nat.sub_zero] at h1
      rw [pow_zero, Module.End.one_apply, h1, sub_self]
      exact Submodule.zero_mem _
    · have e : (F ^ (j + 1)) u =
          qFactorial (r ^ 4) (j + 1) • dividedPowerInt (r ^ 4) F ((j + 1 : ℕ) : ℤ) u := by
        rw [dividedPowerInt_natCast, LinearMap.smul_apply, smul_smul,
          mul_inv_cancel₀ (qFactorial_ne_zero_of_not_root h.not_root _), one_smul]
      have hr : dividedPowerInt (r ^ 4) F ((M - (j + 1) : ℕ) : ℤ) u ∈ LinearMap.range E := by
        have h1 := h.raise_dividedPowerInt_succ hEu hTu (M - (j + 1))
        rw [show (M : ℤ) - ((M - (j + 1) : ℕ) : ℤ) = (j : ℤ) + 1 by omega] at h1
        refine ⟨(qInt (r ^ 4) ((j : ℤ) + 1))⁻¹ •
          dividedPowerInt (r ^ 4) F ((M - (j + 1) + 1 : ℕ) : ℤ) u, ?_⟩
        rw [map_smul, h1, smul_smul,
          inv_mul_cancel₀ (qInt_ne_zero_of_not_root h.not_root (by omega)), one_smul]
      have hpow : (F ^ l) ((F ^ (j + 1)) u) =
          qFactorial (r ^ 4) (M - (j + 1)) • dividedPowerInt (r ^ 4) F ((M - (j + 1) : ℕ) : ℤ) u := by
        rw [← Module.End.mul_apply, ← pow_add, show l + (j + 1) = M - (j + 1) by omega,
          dividedPowerInt_natCast, LinearMap.smul_apply, smul_smul,
          mul_inv_cancel₀ (qFactorial_ne_zero_of_not_root h.not_root _), one_smul]
      rw [dividedPowerInt_natCast, LinearMap.smul_apply, hpow, e, map_smul,
        hw M (j + 1) u hjM hEu hTu]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hr))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hr)))
  · simp
  · intro x y _ _ hx hy
    have h1 := Submodule.add_mem _ hx hy
    rw [map_add, map_add, smul_add]
    rwa [add_sub_add_comm]
  · intro a x _ hx
    rw [map_smul, map_smul, smul_comm ((r ^ (l ^ 2) : Kˣ) : K) a, ← smul_sub]
    exact Submodule.smul_mem _ _ hx

variable {r : Kˣ} {E₁ F₁ T₁ w₁ : Module.End K V} {E₂ F₂ T₂ w₂ : Module.End K W}
  {EM FM TM R wM : Module.End K (V ⊗[K] W)} {m n : ℕ} {u : V} {z : W}

namespace IsTensorRMatrix

variable (hR : IsTensorRMatrix r E₁ F₁ T₁ E₂ F₂ T₂ EM FM TM R)
  (h₁ : IsSl2 (r ^ 4) E₁ F₁ T₁) (h₂ : IsSl2 (r ^ 4) E₂ F₂ T₂)
  (hu : E₁ u = 0) (hTu : T₁ u = (((r ^ 4) ^ (m : ℤ) : Kˣ) : K) • u)
  (hz : E₂ z = 0) (hTz : T₂ z = (((r ^ 4) ^ (n : ℤ) : Kˣ) : K) • z)

include hR h₁ h₂ hu hTu hz hTz

omit h₂ hu hz hTz in
/-- `FM` on `F^(a) u ⊗ F^(b) z`. -/
theorem lower_tensorString (a b : ℕ) :
    FM (tensorString (r ^ 4) F₁ F₂ u z (a, b)) =
      qInt (r ^ 4) ((a : ℤ) + 1) • tensorString (r ^ 4) F₁ F₂ u z (a + 1, b) +
        ((((r ^ 4) ^ (-((m : ℤ) - 2 * a)) : Kˣ) : K) * qInt (r ^ 4) ((b : ℤ) + 1)) •
          tensorString (r ^ 4) F₁ F₂ u z (a, b + 1) := by
  unfold tensorString
  rw [hR.lower_tmul _ _ _ (torus_dividedPowerInt h₁ hTu a), lower_dividedPowerInt h₁.not_root,
    lower_dividedPowerInt h₁.not_root, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul]

/-- `EM` on `F^(a+1) u ⊗ F^(b+1) z`. -/
theorem raise_tensorString (a b : ℕ) :
    EM (tensorString (r ^ 4) F₁ F₂ u z (a + 1, b + 1)) =
      ((((r ^ 4) ^ ((n : ℤ) - 2 * b - 2) : Kˣ) : K) * qInt (r ^ 4) ((m : ℤ) - a)) •
          tensorString (r ^ 4) F₁ F₂ u z (a, b + 1) +
        qInt (r ^ 4) ((n : ℤ) - b) • tensorString (r ^ 4) F₁ F₂ u z (a + 1, b) := by
  unfold tensorString
  rw [hR.raise_tmul _ _ _ (torus_dividedPowerInt h₂ hTz (b + 1)),
    h₁.raise_dividedPowerInt_succ hu hTu a, h₂.raise_dividedPowerInt_succ hz hTz b,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    show (n : ℤ) - 2 * ((b + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * b - 2 by push_cast; ring]

omit h₁ hTu in
/-- `EM` on `u ⊗ F^(b+1) z`. -/
theorem raise_tensorString_zero (b : ℕ) :
    EM (tensorString (r ^ 4) F₁ F₂ u z (0, b + 1)) =
      qInt (r ^ 4) ((n : ℤ) - b) • tensorString (r ^ 4) F₁ F₂ u z (0, b) := by
  unfold tensorString
  rw [hR.raise_tmul _ _ _ (torus_dividedPowerInt h₂ hTz (b + 1)),
    h₂.raise_dividedPowerInt_succ hz hTz b, Nat.cast_zero, dividedPowerInt_zero,
    Module.End.one_apply, hu, TensorProduct.zero_tmul, smul_zero, zero_add,
    TensorProduct.tmul_smul]

omit hu hz in
/-- The weight of `F^(a) u ⊗ F^(b) z`. -/
theorem torus_tensorString (a b : ℕ) :
    TM (tensorString (r ^ 4) F₁ F₂ u z (a, b)) =
      (((r ^ 4) ^ ((m : ℤ) + n - 2 * a - 2 * b) : Kˣ) : K) •
        tensorString (r ^ 4) F₁ F₂ u z (a, b) := by
  unfold tensorString
  rw [hR.torus_tmul, torus_dividedPowerInt h₁ hTu a, torus_dividedPowerInt h₂ hTz b,
    TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

omit hu hz h₂ hTz in
/-- The expansion of `FM^(j) (u ⊗ F^(s) z)`. -/
theorem dividedPowerInt_lower_tensorString (s j : ℕ) :
    dividedPowerInt (r ^ 4) FM (j : ℤ) (tensorString (r ^ 4) F₁ F₂ u z (0, s)) =
      ∑ i ∈ Finset.range (j + 1),
        ((((r ^ 4) ^ (((i : ℤ) - m) * ((j - i : ℕ) : ℤ)) : Kˣ) : K) *
            qBinomial (r ^ 4) (s + (j - i)) s) •
          tensorString (r ^ 4) F₁ F₂ u z (i, s + (j - i)) := by
  set v : Kˣ := r ^ 4 with hv
  induction j with
  | zero => simp [qBinomial_self, dividedPowerInt_zero]
  | succ j ih =>
    have hne : qInt v ((j : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root h₁.not_root (by omega)
    refine smul_right_injective _ hne ?_
    simp only
    rw [← lower_dividedPowerInt h₁.not_root, ih, map_sum]
    let A : ℕ → V ⊗[K] W := fun i =>
      (qInt v (i : ℤ) * ((v ^ (((i : ℤ) - 1 - m) * ((j + 1 - i : ℕ) : ℤ)) : Kˣ) : K) *
        qBinomial v (s + (j + 1 - i)) s) • tensorString v F₁ F₂ u z (i, s + (j + 1 - i))
    have hsum : ∑ i ∈ Finset.range (j + 1), A (i + 1) =
        ∑ i ∈ Finset.range (j + 1), A i +
          qInt v ((j : ℤ) + 1) • tensorString v F₁ F₂ u z (j + 1, s) := by
      have h0 := Finset.sum_range_succ A (j + 1)
      rw [Finset.sum_range_succ'] at h0
      simpa [A, qBinomial_self, qInt_zero] using h0
    have hL : ∀ i ∈ Finset.range (j + 1),
        FM (((((v ^ (((i : ℤ) - m) * ((j - i : ℕ) : ℤ)) : Kˣ) : K) *
            qBinomial v (s + (j - i)) s)) • tensorString v F₁ F₂ u z (i, s + (j - i))) =
          A (i + 1) + (((v ^ (((i : ℤ) - m) * ((j - i : ℕ) : ℤ)) : Kˣ) : K) *
              qBinomial v (s + (j - i)) s *
              (((v ^ (-((m : ℤ) - 2 * i)) : Kˣ) : K) *
                qInt v (((s + (j - i) : ℕ) : ℤ) + 1))) •
            tensorString v F₁ F₂ u z (i, s + (j + 1 - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [map_smul, hR.lower_tensorString h₁ hTu, smul_add, smul_smul, smul_smul,
        show s + (j - i) + 1 = s + (j + 1 - i) by omega]
      simp only [A, Nat.add_sub_add_right]
      congr 2
      rw [show ((i + 1 : ℕ) : ℤ) - 1 - m = (i : ℤ) - m by push_cast; ring]
      push_cast
      ring
    rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib, hsum,
      Finset.sum_range_succ _ (j + 1), smul_add, Finset.smul_sum, add_right_comm,
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [A]
      rw [← add_smul, smul_smul]
      congr 1
      obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
      rw [show i + t + 1 - i = t + 1 by omega, show i + t - i = t by omega]
      have hb := qInt_mul_qBinomial_succ_left h₁.not_root (n := s + t) (k := s) (by omega)
      rw [show s + t + 1 = s + (t + 1) by omega,
        show ((s + t : ℕ) : ℤ) + 1 - s = (t : ℤ) + 1 by push_cast; ring] at hb
      have ha := qInt_add' v (i : ℤ) ((t : ℤ) + 1)
      have e1 := val_zpow_mul_val_zpow v
        (show -((t : ℤ) + 1) + ((i : ℤ) - m) * ((t : ℤ) + 1) = ((i : ℤ) - 1 - m) * ((t : ℤ) + 1) by
          ring)
      have e2 := val_zpow_mul_val_zpow v
        (show (i : ℤ) + ((i : ℤ) - m) * ((t : ℤ) + 1) =
          ((i : ℤ) - m) * (t : ℤ) + -((m : ℤ) - 2 * i) by ring)
      rw [zpow_add, Units.val_mul] at e2
      rw [show ((i + t : ℕ) : ℤ) + 1 = (i : ℤ) + ((t : ℤ) + 1) by push_cast; ring, ha]
      simp only [Nat.cast_add, Nat.cast_one] at hb ⊢
      linear_combination -(qInt v (i : ℤ) * qBinomial v (s + (t + 1)) s) * e1
        - (qInt v ((t : ℤ) + 1) * qBinomial v (s + (t + 1)) s) * e2
        - (((v ^ (((i : ℤ) - m) * (t : ℤ)) : Kˣ) : K) *
            ((v ^ (-((m : ℤ) - 2 * i)) : Kˣ) : K)) * hb
    · simp [qBinomial_self]

/-- The classes of the vectors `F^(m-d) u ⊗ F^(n-s+d) z` modulo the image of `EM`. -/
theorem mkQ_tensorString (s : ℕ) (hsm : s ≤ m) (hsn : s ≤ n) (d : ℕ) (hd : d ≤ s) :
    (LinearMap.range EM).mkQ (tensorString (r ^ 4) F₁ F₂ u z (m - d, n - s + d)) =
      ((-1) ^ d * (((r ^ 4) ^ ((d : ℤ) * ((n : ℤ) - 2 * s) + (d : ℤ) ^ 2 + d) : Kˣ) : K) *
          qBinomial (r ^ 4) s d) •
        (LinearMap.range EM).mkQ (tensorString (r ^ 4) F₁ F₂ u z (m, n - s)) := by
  set v : Kˣ := r ^ 4 with hv
  induction d with
  | zero => simp
  | succ d ih =>
    have h0 : (LinearMap.range EM).mkQ
        (EM (tensorString v F₁ F₂ u z (m - (d + 1) + 1, n - s + d + 1))) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ _
    rw [hR.raise_tensorString h₁ h₂ hu hTu hz hTz, map_add, map_smul, map_smul,
      show m - (d + 1) + 1 = m - d by omega, ih (by omega), smul_smul,
      show (m : ℤ) - ((m - (d + 1) : ℕ) : ℤ) = (d : ℤ) + 1 by omega,
      show (n : ℤ) - ((n - s + d : ℕ) : ℤ) = (s : ℤ) - d by omega,
      show (n : ℤ) - 2 * ((n - s + d : ℕ) : ℤ) - 2 = -((n : ℤ) - 2 * s + 2 * d + 2) by omega,
      add_eq_zero_iff_eq_neg, ← neg_smul] at h0
    have hne : ((v ^ (-((n : ℤ) - 2 * s + 2 * d + 2)) : Kˣ) : K) * qInt v ((d : ℤ) + 1) ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (qInt_ne_zero_of_not_root h₁.not_root (by omega))
    rw [show n - s + (d + 1) = n - s + d + 1 by omega]
    refine smul_right_injective _ hne ?_
    simp only
    rw [h0, smul_smul]
    congr 1
    have hb := qInt_mul_qBinomial_succ v s d
    have e := val_zpow_mul_val_zpow v
      (show -((n : ℤ) - 2 * s + 2 * d + 2) +
          (((d + 1 : ℕ) : ℤ) * ((n : ℤ) - 2 * s) + ((d + 1 : ℕ) : ℤ) ^ 2 + ((d + 1 : ℕ) : ℤ)) =
        (d : ℤ) * ((n : ℤ) - 2 * s) + (d : ℤ) ^ 2 + d by push_cast; ring)
    rw [pow_succ (-1 : K)]
    linear_combination ((-1 : K) ^ d * qInt v ((d : ℤ) + 1) * qBinomial v s (d + 1)) * e
      + ((-1 : K) ^ d *
        ((v ^ ((d : ℤ) * ((n : ℤ) - 2 * s) + (d : ℤ) ^ 2 + d) : Kˣ) : K)) * hb

/-- The class of `FM^(m+n-2s) (u ⊗ F^(s) z)` modulo the image of `EM`. -/
theorem mkQ_dividedPowerInt_lower (s : ℕ) (hsm : s ≤ m) (hsn : s ≤ n) :
    (LinearMap.range EM).mkQ (dividedPowerInt (r ^ 4) FM ((m + n - 2 * s : ℕ) : ℤ)
        (tensorString (r ^ 4) F₁ F₂ u z (0, s))) =
      ((-1) ^ s * (((r ^ 4) ^ ((s : ℤ) * (((n - s : ℕ) : ℤ) + 1)) : Kˣ) : K)) •
        (LinearMap.range EM).mkQ (tensorString (r ^ 4) F₁ F₂ u z (m, n - s)) := by
  set v : Kˣ := r ^ 4 with hv
  rw [← sum_alternating_qBinomial_mul_self v
      (fun j => qFactorial_ne_zero_of_not_root h₁.not_root j) s (n - s),
    hR.dividedPowerInt_lower_tensorString h₁ hTu s, map_sum, alternatingQSum, Finset.sum_smul]
  simp only [map_smul]
  set l := m + n - 2 * s with hl
  set π := (LinearMap.range EM).mkQ with hπ
  refine Eq.trans (Finset.sum_filter_of_ne (p := fun i => m ≤ i + s ∧ i ≤ m)
    fun i hi hne => ?_).symm (Eq.trans ?_ (Finset.sum_filter_of_ne
      (p := fun d => m ≤ l + d) fun d hd hne => ?_))
  · rw [Finset.mem_range] at hi
    by_contra hcon
    refine hne ?_
    rw [show tensorString v F₁ F₂ u z (i, s + (l - i)) = 0 from
      tensorString_eq_zero h₁ h₂ hu hTu hz hTz (by simp only; omega), map_zero, smul_zero]
  swap
  · rw [Finset.mem_range] at hd
    by_contra hcon
    refine hne ?_
    rw [qBinomial_eq_zero_of_lt v (show n - s + d < s by omega), mul_zero, zero_smul]
  refine Finset.sum_nbij' (fun i => m - i) (fun d => m - d) (fun i hi => ?_) (fun d hd => ?_)
    (fun i hi => ?_) (fun d hd => ?_) (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hd
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨d, hd, rfl⟩ : ∃ d, d ≤ m ∧ i = m - d := ⟨m - i, Nat.sub_le m i, by omega⟩
    simp only [show m - (m - d) = d by omega]
    rw [show s + (l - (m - d)) = n - s + d by omega,
      hπ, hR.mkQ_tensorString h₁ h₂ hu hTu hz hTz s hsm hsn d (by omega), smul_smul]
    congr 1
    have e := val_zpow_mul_val_zpow v
      (show (((m - d : ℕ) : ℤ) - m) * ((l - (m - d) : ℕ) : ℤ) +
          ((d : ℤ) * ((n : ℤ) - 2 * s) + (d : ℤ) ^ 2 + d) = 1 * (d : ℤ) by
        rw [show ((l - (m - d) : ℕ) : ℤ) = (n : ℤ) - 2 * s + d by omega,
          show (((m - d : ℕ) : ℤ) - m) = -(d : ℤ) by omega]
        ring)
    linear_combination ((-1 : K) ^ d * qBinomial v s d * qBinomial v (n - s + d) s) * e

variable (hw₁ : IsStringReversal r E₁ F₁ T₁ w₁) (hw₂ : IsStringReversal r E₂ F₂ T₂ w₂)
  (hM : IsSl2 (r ^ 4) EM FM TM) (hwM : IsStringReversal r EM FM TM wM)

include hw₁ hw₂ hM hwM

/-- The two sides agree on every `F^(a) u ⊗ F^(b) z`. -/
theorem apply_tensorString_eq (a b : ℕ) :
    (TensorProduct.map w₁ w₂ ∘ₗ R - wM) (tensorString (r ^ 4) F₁ F₂ u z (a, b)) = 0 := by
  set v : Kˣ := r ^ 4 with hv
  obtain ⟨D, hD⟩ : ∃ D, D = TensorProduct.map w₁ w₂ ∘ₗ R - wM := ⟨_, rfl⟩
  rw [← hD]
  have hDF : ∀ y, D (FM y) = -((v : K) • EM (D y)) := fun y => by
    simp only [hD, LinearMap.sub_apply, LinearMap.comp_apply,
      hR.apply_lower h₁ h₂ hw₁ hw₂, hwM.apply_lower hM, map_sub, smul_sub]
    abel
  have hDE : ∀ y, D (EM y) = -(((v⁻¹ : Kˣ) : K) • FM (D y)) := fun y => by
    simp only [hD, LinearMap.sub_apply, LinearMap.comp_apply,
      hR.apply_raise h₁ h₂ hw₁ hw₂, hwM.apply_raise hM, map_sub, smul_sub, hv]
    abel
  obtain ⟨S, hS⟩ : ∃ S, a + b = S := ⟨_, rfl⟩
  induction S using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    subst hS
    -- the vectors of total degree `s` differ from `u ⊗ F^(s) z` by images of `FM`
    have step : ∀ i j : ℕ, i + j + 1 = a + b →
        qInt v ((i : ℤ) + 1) • D (tensorString v F₁ F₂ u z (i + 1, j)) +
          (((v ^ (-((m : ℤ) - 2 * i)) : Kˣ) : K) * qInt v ((j : ℤ) + 1)) •
            D (tensorString v F₁ F₂ u z (i, j + 1)) = 0 := by
      intro i j hij
      rw [← map_smul, ← map_smul, ← map_add, ← hR.lower_tensorString h₁ hTu, hDF,
        ih (i + j) (by omega) i j rfl, map_zero, smul_zero, neg_zero]
    suffices h0 : D (tensorString v F₁ F₂ u z (0, a + b)) = 0 by
      have hall : ∀ i, i ≤ a + b → D (tensorString v F₁ F₂ u z (i, a + b - i)) = 0 := by
        intro i hi
        induction i with
        | zero => simpa using h0
        | succ i ihi =>
          have h1 := step i (a + b - (i + 1)) (by omega)
          rw [show a + b - (i + 1) + 1 = a + b - i by omega, ihi (by omega), smul_zero,
            add_zero] at h1
          exact (smul_eq_zero.mp h1).resolve_left
            (qInt_ne_zero_of_not_root h₁.not_root (by omega))
      simpa using hall a (Nat.le_add_right a b)
    obtain ⟨s, hs⟩ : ∃ s, a + b = s := ⟨_, rfl⟩
    rw [hs]
    by_cases hsn : n < s
    · rw [tensorString_eq_zero h₁ h₂ hu hTu hz hTz (Or.inr hsn), map_zero]
    by_cases hsm : m < s
    · have hdown : ∀ d, d ≤ m + 1 →
          D (tensorString v F₁ F₂ u z (m + 1 - d, s - (m + 1 - d))) = 0 := by
        intro d hd
        induction d with
        | zero => rw [tensorString_eq_zero h₁ h₂ hu hTu hz hTz (Or.inl (by simp)), map_zero]
        | succ d ihd =>
          have h1 := step (m + 1 - (d + 1)) (s - (m + 1 - (d + 1)) - 1) (by omega)
          rw [show m + 1 - (d + 1) + 1 = m + 1 - d by omega,
            show s - (m + 1 - (d + 1)) - 1 + 1 = s - (m + 1 - (d + 1)) by omega,
            show s - (m + 1 - (d + 1)) - 1 = s - (m + 1 - d) by omega, ihd (by omega), smul_zero,
            zero_add] at h1
          exact (smul_eq_zero.mp h1).resolve_left
            (mul_ne_zero (Units.ne_zero _) (qInt_ne_zero_of_not_root h₁.not_root (by omega)))
      simpa using hdown (m + 1) le_rfl
    rw [not_lt] at hsn hsm
    set x := tensorString v F₁ F₂ u z (0, s) with hx
    set y := tensorString v F₁ F₂ u z (m, n - s) with hy
    set l := m + n - 2 * s with hl
    have hTx : TM x = ((v ^ (l : ℤ) : Kˣ) : K) • x := by
      rw [hx, hR.torus_tensorString h₁ h₂ hTu hTz]
      congr 3
      omega
    have hTy : TM y = ((v ^ (-(l : ℤ)) : Kˣ) : K) • y := by
      rw [hy, hR.torus_tensorString h₁ h₂ hTu hTz]
      congr 3
      omega
    -- `FM (D x) = 0`
    have hFD : FM (D x) = 0 := by
      have h1 : D (EM x) = 0 := by
        rcases s with _ | s
        · have hEx : EM x = 0 := by
            rw [hx, tensorString, hR.raise_tmul _ _ _ (torus_dividedPowerInt h₂ hTz 0)]
            simp [hu, hz, dividedPowerInt_zero]
          rw [hEx, map_zero]
        · rw [hx, hR.raise_tensorString_zero h₂ hu hz hTz, map_smul,
            ih s (by omega) 0 s (by omega), smul_zero]
      rw [hDE, neg_eq_zero, smul_eq_zero] at h1
      exact h1.resolve_left (Units.ne_zero _)
    -- the value of `(w₁ ⊗ w₂) R` on `x`
    have hX : TensorProduct.map w₁ w₂ (R x) =
        (((r ^ (2 * (m : ℤ) * ((n : ℤ) - 2 * s)) : Kˣ) : K) * ((r ^ (m ^ 2) : Kˣ) : K) *
          ((-1) ^ s * ((r ^ (4 * s + n ^ 2) : Kˣ) : K))) • y := by
      have h0u : T₁ (dividedPowerInt v F₁ ((0 : ℕ) : ℤ) u) =
          ((v ^ (m : ℤ) : Kˣ) : K) • dividedPowerInt v F₁ ((0 : ℕ) : ℤ) u := by
        simpa [dividedPowerInt_zero] using hTu
      have hR1 := hR.rmatrix_tmul _ _ _ _ 1 h0u (torus_dividedPowerInt h₂ hTz s)
        (by simpa [dividedPowerInt_zero] using hu)
      have hw0 := hw₁ m 0 u (Nat.zero_le m) hu hTu
      have hws := hw₂ n s z hsn hz hTz
      simp only [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply, pow_zero, one_mul,
        Nat.sub_zero, mul_zero, zero_add] at hw0
      rw [← hv] at hw0 hws
      rw [hx, tensorString, hR1, Finset.sum_range_one, map_smul]
      simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, dividedPowerInt_zero,
        TensorProduct.map_tmul, hw0, hws, TensorProduct.smul_tmul_smul, smul_smul, mul_zero,
        add_zero, sub_zero, thetaCoeff, Nat.choose_zero_succ, qFactorial_zero, inv_one,
        Units.val_one, one_mul, hy, tensorString]
      congr 1
      ring
    have hTD : TM (D x) = ((v ^ (-(l : ℤ)) : Kˣ) : K) • D x := by
      rw [hD, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, smul_sub,
        hwM.weight_apply hM hTx, hX, map_smul, hTy, smul_comm]
    -- `D x` lies in the image of `EM`
    have hrange : D x ∈ LinearMap.range EM := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hD, LinearMap.sub_apply,
        LinearMap.comp_apply, hX, map_sub, map_smul, sub_eq_zero]
      have h1 := hwM.sub_mem_range_raise hM hTx
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul,
        sub_eq_zero, hl, hx, hR.mkQ_dividedPowerInt_lower h₁ h₂ hu hTu hz hTz s hsm hsn] at h1
      rw [← hx, ← hl] at h1
      rw [h1, smul_smul, hy]
      congr 1
      have e : r ^ (l ^ 2) * v ^ ((s : ℤ) * (((n - s : ℕ) : ℤ) + 1)) =
          r ^ (2 * (m : ℤ) * ((n : ℤ) - 2 * s)) * r ^ (m ^ 2) * r ^ (4 * s + n ^ 2) := by
        simp only [hv, ← zpow_natCast r, ← zpow_mul, ← zpow_add]
        congr 1
        push_cast [hl, Nat.cast_sub hsn, Nat.cast_sub (show 2 * s ≤ m + n by omega)]
        ring
      have e' := congrArg Units.val e
      simp only [Units.val_mul] at e'
      linear_combination -((-1 : K) ^ s) * e'
    -- hence it vanishes
    have hwD : wM (D x) = 0 := by
      refine hM.eq_zero_of_raise_eq_zero_of_mem_range_lower (l := l) ?_ ?_ ?_
      · have h1 := hwM.apply_lower hM (D x)
        rw [hFD, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at h1
        exact h1.resolve_left (Units.ne_zero _)
      · rw [hwM.weight_apply hM hTD, neg_neg]
      · obtain ⟨x', hx'⟩ := hrange
        rw [← hx', hwM.apply_raise hM]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
    exact hwM.eq_zero_of_apply_eq_zero hM hTD hwD

omit hu hTu hz hTz in
/-- **The coproduct of the quantum Weyl element of quantum `sl₂`**: a string reversal of a tensor
product is `(w₁ ⊗ w₂) R`. -/
theorem eq_map_comp : wM = TensorProduct.map w₁ w₂ ∘ₗ R := by
  refine (sub_eq_zero.mp (TensorProduct.ext (h₁.ext_strings fun m a u _ hu hTu =>
    h₂.ext_strings fun n b z _ hz hTz => ?_))).symm
  exact hR.apply_tensorString_eq h₁ h₂ hu hTu hz hTz hw₁ hw₂ hM hwM a b

end IsTensorRMatrix

end Crystal
