import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Verma

/-!
# The rank-one identity on the integrable quotient

The divided powers of one colour act on `VermaQuotient C R l` as those of the hyperalgebra of
`sl₂`, and every vector is killed by the large ones. So the product of operators
`exp (t f) exp (-e / t) t ^ (-h)` has no positive power of `t`: on a vector of weight `μ` its
coefficient of `t ^ (k - μ)` is `∑ (-1) ^ m f ^ (k + m) e ^ (m)`, and this vanishes for `k > μ`.

## Main statements

* `Canon.DividedPresentation.sum_x_mul_raising_mem_integrableKernel`: the identity.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace DividedPresentation

/-- The term `(-1) ^ m f ^ (k + m) e ^ (m) u` of the rank-one identity, without its sign. -/
private def stringTerm (l : I → ℕ) (i : I) (k : ℤ) (u : DividedPresentation C R) (m : ℕ) :
    DividedPresentation C R :=
  if 0 ≤ k + m then x i (k + m).toNat * raising (fun j => (l j : ℤ)) i m u else 0

/-- The weighted sums of the terms lie in the kernel, for all large upper exponents. -/
private lemma exists_sum_choose_smul_mem (l : I → ℕ) (i : I) {ν : I →₀ ℕ} (k : ℤ)
    {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) :
    ∃ M₀, ∀ M, M₀ ≤ M → ν i ≤ M ∧
      ∑ m ∈ range (ν i + 1), Ring.choose (stringWeight C (fun j => (l j : ℤ)) i ν - k) (M - m) •
        stringTerm l i k u m ∈ integrableKernel C R l := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_x_smul_eq_zero l i (Submodule.Quotient.mk u))
  refine ⟨N + k.natAbs + ν i, fun M hM => ⟨by omega, ?_⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = M + k := ⟨((M : ℤ) + k).toNat, by omega⟩
  have h0 : x i n * u ∈ integrableKernel C R l := by
    have := hN n (by omega)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at this
  have h1 := raising_mem_integrableKernel l i M h0
  rw [raising_x_mul_self _ i n M hu] at h1
  have h2 : ∑ t ∈ range (min n M + 1),
      Ring.choose (stringWeight C (fun j => (l j : ℤ)) i ν + M - n) t •
        (x i (n - t) * raising (fun j => (l j : ℤ)) i (M - t) u) =
      ∑ t ∈ range (M + 1), Ring.choose (stringWeight C (fun j => (l j : ℤ)) i ν - k) t •
        stringTerm l i k u (M - t) := by
    refine (sum_congr rfl fun t ht => ?_).trans
      (sum_subset (range_subset_range.2 (by omega)) fun t ht ht' => ?_)
    · have := mem_range.1 ht
      rw [stringTerm, if_pos (by omega), show (k + ((M - t : ℕ) : ℤ)).toNat = n - t by omega,
        show stringWeight C (fun j => (l j : ℤ)) i ν + M - n =
          stringWeight C (fun j => (l j : ℤ)) i ν - k by omega]
    · rw [mem_range] at ht ht'
      rw [stringTerm, if_neg (by omega), smul_zero]
  rw [h2, ← sum_range_reflect] at h1
  rwa [← sum_subset (range_subset_range.2 (show ν i + 1 ≤ M + 1 by omega))
    (fun m hm hm' => ?_), sum_congr rfl fun m hm => ?_] at h1
  · have := mem_range.1 hm
    rw [show M + 1 - 1 - m = M - m by omega, show M - (M - m) = m by omega]
  · rw [mem_range] at hm hm'
    rw [show M + 1 - 1 - m = M - m by omega, show M - (M - m) = m by omega, stringTerm,
      raising_eq_zero_of_lt _ (by omega) hu, mul_zero, ite_self, smul_zero]

/-- On a vector of weight `μ`, the coefficient of a power of `t` above `-μ + k`, `k > μ`, of
`exp (t f) exp (-e / t) t ^ (-h)` vanishes. -/
theorem sum_x_mul_raising_mem_integrableKernel (l : I → ℕ) (i : I) {ν : I →₀ ℕ}
    {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) {k : ℤ}
    (hk : stringWeight C (fun j => (l j : ℤ)) i ν < k) :
    ∑ m ∈ range (ν i + 1), (-1 : ℤ) ^ m • (if 0 ≤ k + m then
      x i (k + m).toNat * raising (fun j => (l j : ℤ)) i m u else 0) ∈
        integrableKernel C R l := by
  obtain ⟨M₀, hM₀⟩ := exists_sum_choose_smul_mem l i k hu
  obtain ⟨d, hd⟩ : ∃ d : ℕ, stringWeight C (fun j => (l j : ℤ)) i ν - k = -((d + 1 : ℕ) : ℤ) :=
    ⟨(k - stringWeight C (fun j => (l j : ℤ)) i ν).toNat - 1, by omega⟩
  let T : ℕ → DividedPresentation C R := fun m => (-1 : ℤ) ^ m • stringTerm l i k u m
  let F : ℕ → ℕ → DividedPresentation C R := fun e M =>
    ∑ m ∈ range (ν i + 1), Ring.multichoose (((e + 1 : ℕ)) : ℤ) (M - m) • T m
  suffices H : ∀ j e, e + j = d → ∀ M, M₀ + j ≤ M → F e M ∈ integrableKernel C R l by
    simpa [F, T, stringTerm] using H d 0 (zero_add d) _ le_rfl
  intro j
  induction j with
  | zero =>
    intro e he M hM
    obtain rfl : e = d := he
    have h := hM₀ M (by omega)
    rw [hd] at h
    suffices hF : F e M = (-1 : ℤ) ^ M • ∑ m ∈ range (ν i + 1),
        Ring.choose (-((e + 1 : ℕ) : ℤ)) (M - m) • stringTerm l i k u m from
      hF ▸ zsmul_mem h.2 _
    rw [smul_sum]
    refine sum_congr rfl fun m hm => ?_
    have := mem_range.1 hm
    rw [Ring.choose_neg', Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
    simp only [smul_smul, T]
    rw [← mul_assoc, ← pow_add, show M + (M - m) = 2 * (M - m) + m by omega, pow_add,
      pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]
  | succ j ih =>
    intro e he M hM
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    have hN : ν i ≤ N := le_trans (hM₀ M₀ le_rfl).1 (by omega)
    have hF : F e (N + 1) = F (e + 1) (N + 1) - F (e + 1) N := by
      simp only [F, ← sum_sub_distrib, ← sub_smul]
      refine sum_congr rfl fun m hm => ?_
      have := mem_range.1 hm
      rw [show N + 1 - m = (N - m) + 1 by omega,
        show ((e + 1 + 1 : ℕ) : ℤ) = ((e + 1 : ℕ) : ℤ) + 1 by push_cast; rfl,
        Ring.multichoose_succ_succ, add_sub_cancel_right]
    rw [hF]
    exact sub_mem (ih _ (by omega) _ (by omega)) (ih _ (by omega) _ (by omega))

end DividedPresentation

end Canon

end
