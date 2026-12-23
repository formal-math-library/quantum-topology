import Canon.Lemmas.QuantumSl2.HabiroPSeparated
import Canon.RepresentationTheory.QuantumGroup.Habiro.PCompletion

/-!
# The completion of Habiro's algebra as a module of series

Every element of the completion `P̂` of Habiro's algebra `P` is the sum of exactly one series
`∑ cₙ P̃ₙ'` with coefficients in `ℤ[q, q⁻¹]`, and all these series have a sum in `P̂`.

## Main results

* `QuantumSl2.mem_pCompletion_iff_existsUnique_sum`
-/

noncomputable section

open Polynomial Finset

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜] {v : 𝕜ˣ}

/-- A combination of the `P̃ₙ'` with `n ≥ k` is in `P_k`. -/
theorem sum_Ico_smul_habiroPTilde_mem (c : ℕ → qLaurentSubalgebra v) (k l : ℕ) :
    ∑ n ∈ Ico k l, c n • habiroPTilde v n ∈ pFiltration v k :=
  Submodule.sum_mem _ fun n hn =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, (mem_Ico.1 hn).1, rfl⟩)

/-- A combination of the `P̃ₙ'` with `n < k` that is in `P_k` has no coefficient but `0`. -/
theorem eq_zero_of_sum_range_mem_pFiltration (hv : ¬IsOfFinOrder v) {k : ℕ}
    {c : ℕ → qLaurentSubalgebra v}
    (h : ∑ n ∈ range k, c n • habiroPTilde v n ∈ pFiltration v k) (m : ℕ) (hm : m < k) :
    c m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h₀ : ∑ n ∈ range m, c n • habiroPTilde v n = 0 := sum_eq_zero fun n hn => by
      rw [ih n (mem_range.1 hn) ((mem_range.1 hn).trans hm), zero_smul]
    have h₁ := sum_range_add_sum_Ico (fun n => c n • habiroPTilde v n) (Nat.succ_le_of_lt hm)
    rw [sum_range_succ, h₀, zero_add] at h₁
    have h₂ : c m • habiroPTilde v m ∈ pFiltration v (m + 1) := by
      rw [eq_sub_of_add_eq h₁]
      exact sub_mem (pFiltration_antitone v hm h) (sum_Ico_smul_habiroPTilde_mem c _ _)
    have h₃ := eq_zero_of_mem_pFiltration_of_natDegree_lt v hv h₂ (Nat.lt_succ_of_le
      ((natDegree_smul_le (c m : 𝕜) _).trans (natDegree_habiroPTilde_le v m)))
    exact (smul_eq_zero.1 h₃).resolve_right (habiroPTilde_ne_zero v hv m)

/-- Modulo `P_k` every element of `P` is a combination of the `P̃ₙ'` with `n < k`. -/
theorem exists_sub_sum_mem_pFiltration {p : 𝕜[X]} (hp : p ∈ pSubmodule v) (k : ℕ) :
    ∃ c : ℕ → qLaurentSubalgebra v,
      p - ∑ n ∈ range k, c n • habiroPTilde v n ∈ pFiltration v k := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    refine ⟨Pi.single m 1, ?_⟩
    by_cases hm : m < k
    · rw [sum_eq_single m (fun n _ hn => by rw [Pi.single_eq_of_ne hn, zero_smul])
        fun h => absurd (mem_range.2 hm) h, Pi.single_eq_same, one_smul, sub_self]
      exact zero_mem _
    · rw [sum_eq_zero fun n hn => by
        rw [Pi.single_eq_of_ne ((mem_range.1 hn).trans_le (not_lt.1 hm)).ne, zero_smul], sub_zero]
      exact Submodule.subset_span ⟨m, not_lt.1 hm, rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib, add_sub_add_comm]
    exact add_mem hc hd
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨fun n => a * c n, ?_⟩
    simp only [mul_smul, ← smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ a hc

/-- **The elements of `P̂` are the infinite sums.**  A family of classes in the quotients `P/P_k` is
in the completion `P̂` exactly when it is the sum of one series `∑ cₙ P̃ₙ'` with coefficients in
`ℤ[q, q⁻¹]`, and the series is then unique. -/
theorem mem_pCompletion_iff_existsUnique_sum (hv : ¬IsOfFinOrder v) (x : ∀ k, pQuotient v hv k) :
    x ∈ pCompletion v hv ↔ ∃! c : ℕ → qLaurentSubalgebra v, ∀ k,
      x k = Ideal.Quotient.mk (pIdeal v hv k) (∑ n ∈ range k, c n •
        (⟨habiroPTilde v n, Submodule.subset_span ⟨n, rfl⟩⟩ : pSubalgebra v hv)) := by
  let s (c : ℕ → qLaurentSubalgebra v) (t : Finset ℕ) : pSubalgebra v hv :=
    ∑ n ∈ t, c n • ⟨habiroPTilde v n, Submodule.subset_span ⟨n, rfl⟩⟩
  have hs (c t) : (s c t : 𝕜[X]) = ∑ n ∈ t, c n • habiroPTilde v n :=
    AddSubmonoidClass.coe_finsetSum _ _
  have hmk {k : ℕ} {p q : pSubalgebra v hv} : Ideal.Quotient.mk (pIdeal v hv k) p =
      Ideal.Quotient.mk (pIdeal v hv k) q ↔ (p : 𝕜[X]) - q ∈ pFiltration v k := Ideal.Quotient.eq
  have huniq {c d : ℕ → qLaurentSubalgebra v} {k : ℕ}
      (h : (s c (range k) : 𝕜[X]) - s d (range k) ∈ pFiltration v k) {n : ℕ} (hn : n < k) :
      c n = d n := by
    rw [hs, hs, ← sum_sub_distrib] at h
    simp only [← sub_smul] at h
    exact sub_eq_zero.1 (eq_zero_of_sum_range_mem_pFiltration hv
      (c := fun n => c n - d n) h n hn)
  have htail (c : ℕ → qLaurentSubalgebra v) {j k : ℕ} (h : j ≤ k) :
      (s c (range k) : 𝕜[X]) - s c (range j) ∈ pFiltration v j := by
    rw [hs, hs, ← sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    exact sum_Ico_smul_habiroPTilde_mem c j k
  constructor
  · intro hx
    choose p hp using fun k => Ideal.Quotient.mk_surjective (x k)
    choose c hc using fun k => exists_sub_sum_mem_pFiltration (p k).2 k
    have hc' (k : ℕ) : (p k : 𝕜[X]) - s (c k) (range k) ∈ pFiltration v k := by
      rw [hs]; exact hc k
    have hcoef {j k n : ℕ} (h : j ≤ k) (hn : n < j) : c k n = c j n := by
      have h₁ : (p k : 𝕜[X]) - p j ∈ pFiltration v j := hmk.1 (by
        rw [hp j, ← hx j k h, ← hp k]; rfl)
      refine huniq (k := j) ?_ hn
      have h₂ := sub_mem (add_mem h₁ (hc' j)) (add_mem (pFiltration_antitone v h (hc' k))
        (htail (c k) h))
      convert h₂ using 1
      ring
    have hdiag (k : ℕ) : s (fun n => c (n + 1) n) (range k) = s (c k) (range k) :=
      sum_congr rfl fun n hn => by rw [hcoef (mem_range.1 hn) (Nat.lt_succ_self n)]
    refine ⟨fun n => c (n + 1) n, fun k => (hp k).symm.trans (hmk.2 ?_), fun d hd => ?_⟩
    · show (p k : 𝕜[X]) - s (fun n => c (n + 1) n) (range k) ∈ pFiltration v k
      rw [hdiag]
      exact hc' k
    · refine funext fun n => huniq (k := n + 1) ?_ (Nat.lt_succ_self n)
      have h := add_mem (hmk.1 ((hd (n + 1)).symm.trans (hp (n + 1)).symm)) (hc' (n + 1))
      rwa [sub_add_sub_cancel] at h
  · rintro ⟨c, hc, -⟩ j k h
    rw [hc j, hc k]
    exact hmk.2 (htail c h)

end QuantumSl2

end
