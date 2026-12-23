import Canon.Lemmas.ZPlusRing.Examples
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The quotient of `ℤ[X]` by a Chebyshev polynomial `S_{k+1}`

The rescaled Chebyshev polynomials of the second kind `S_n` (`S_0 = 1`, `S_1 = X`,
`S_{n+1} = X S_n - S_{n-1}`) multiply by the Clebsch–Gordan rule `ClebschGordanRing.S_mul_S`.
In the quotient of `ℤ[X]` by `S_{k+1}` the classes of `S_0, …, S_k` are a basis, and they
multiply by the rule cut off at `k`.

## Main results

* `Polynomial.Chebyshev.S_mul_C`: `S_n C_m = S_{n+m} + S_{n-m}`.
* `Polynomial.Chebyshev.mk_S_add_eq_neg`: modulo `S_{k+1}`, the class of `S_{k+1+m}` is minus the
  class of `S_{k+1-m}`.
* `Polynomial.Chebyshev.mk_S_mul_mk_S`: modulo `S_{k+1}` and for `i, j ≤ k`, the product of the
  classes of `S_i` and `S_j` is the sum of the classes of `S_{i+j-2l}` for
  `i + j - k ≤ l ≤ min i j`.
* `Polynomial.Chebyshev.exists_basis_mk_S`: the classes of `S_0, …, S_k` are a basis over `ℤ` of
  the quotient by `S_{k+1}`.
-/

namespace Polynomial.Chebyshev

open Polynomial

section Product

variable (R : Type*) [CommRing R]

/-- The product of a Chebyshev polynomial `S` and a Chebyshev polynomial `C` is the sum of two
Chebyshev polynomials `S`: `S_n C_m = S_{n+m} + S_{n-m}`. -/
theorem S_mul_C (n m : ℤ) : S R n * C R m = S R (n + m) + S R (n - m) := by
  induction m using Polynomial.Chebyshev.induct with
  | zero => simp [mul_two]
  | one => rw [S_add_one, C_one]; ring
  | add_two m ih1 ih2 =>
    have h₁ := S_add_two R (n + m)
    have h₂ := S_sub_two R (n - m)
    have h₃ := C_add_two R m
    linear_combination (norm := ring_nf) S R n * h₃ - h₂ - h₁ - ih2 + (X : R[X]) * ih1
  | neg_add_one m ih1 ih2 =>
    have h₁ := S_add_two R (n + (-m - 1))
    have h₂ := S_sub_two R (n - (-m - 1))
    have h₃ := C_add_two R (-m - 1)
    linear_combination (norm := ring_nf) S R n * h₃ - h₂ - h₁ - ih2 + (X : R[X]) * ih1

end Product

section Quotient

variable (k : ℕ)

/-- Modulo `S_{k+1}` the classes of the Chebyshev polynomials `S` are odd under the reflection of
the index about `k + 1`: the class of `S_{k+1+m}` is minus the class of `S_{k+1-m}`. -/
theorem mk_S_add_eq_neg (m : ℤ) :
    AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((k : ℤ) + 1 + m)) =
      -AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((k : ℤ) + 1 - m)) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, ← S_mul_C, map_mul, AdjoinRoot.mk_self, zero_mul]

/-- Modulo `S_{k+1}`, the sum of the classes of `S_{k+n}`, `S_{k+n-2}`, …, `S_{k-n+2}` vanishes:
the indices are placed symmetrically about `k + 1`. -/
theorem sum_range_mk_S_eq_zero (n : ℕ) :
    ∑ l ∈ Finset.range n,
      AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((k : ℤ) + (n : ℤ) - 2 * (l : ℤ))) = 0 := by
  refine Finset.sum_involution (fun l _ => n - 1 - l) (fun l hl => ?_) (fun l hl hne heq => hne ?_)
    (fun l hl => ?_) (fun l hl => ?_)
  · have hl' := Finset.mem_range.1 hl
    have e₁ : (k : ℤ) + (n : ℤ) - 2 * (l : ℤ) = (k : ℤ) + 1 + ((n : ℤ) - 1 - 2 * (l : ℤ)) := by
      omega
    have e₂ : (k : ℤ) + (n : ℤ) - 2 * ((n - 1 - l : ℕ) : ℤ) =
        (k : ℤ) + 1 - ((n : ℤ) - 1 - 2 * (l : ℤ)) := by omega
    rw [e₁, e₂, mk_S_add_eq_neg, neg_add_cancel]
  · have hl' := Finset.mem_range.1 hl
    have e : (k : ℤ) + (n : ℤ) - 2 * (l : ℤ) = (k : ℤ) + 1 := by omega
    rw [e, AdjoinRoot.mk_self]
  · have hl' := Finset.mem_range.1 hl
    exact Finset.mem_range.2 (by omega)
  · have hl' := Finset.mem_range.1 hl
    omega

/-- The truncated Clebsch–Gordan rule modulo `S_{k+1}`: for `i, j ≤ k` the product of the classes
of `S_i` and `S_j` is the sum of the classes of `S_{i+j-2l}` over `i + j - k ≤ l ≤ min i j`. -/
theorem mk_S_mul_mk_S {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ (i : ℤ)) *
        AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ (j : ℤ)) =
      ∑ l ∈ Finset.Icc (i + j - k) (min i j),
        AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((i + j - 2 * l : ℕ) : ℤ)) := by
  wlog hji : j ≤ i generalizing i j
  · rw [mul_comm, this hj hi (by omega), Nat.add_comm j i, Nat.min_comm j i]
  have h₀ : ∑ l ∈ Finset.range (i + j - k),
      AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((i : ℤ) + (j : ℤ) - 2 * (l : ℤ))) = 0 := by
    rw [← sum_range_mk_S_eq_zero k (i + j - k)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    congr 2
    omega
  rw [mul_comm, ← map_mul, ClebschGordanRing.S_mul_S, map_sum, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (i + j - k)) (by omega : i + j - k ≤ j + 1),
    ← Finset.range_eq_Ico, h₀, zero_add, Nat.min_eq_right hji]
  refine Finset.sum_congr (by ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    fun l hl => ?_
  have hl' := (Finset.mem_Icc.1 hl).2
  congr 2
  omega

/-- The classes of `S_{-1}`, `S_0`, …, `S_{k+1}` modulo `S_{k+1}` lie in the span of the classes
of `S_0`, …, `S_k`: the first and the last class vanish. -/
theorem mk_S_mem_span {n : ℤ} (h₀ : -1 ≤ n) (h₁ : n ≤ (k : ℤ) + 1) :
    AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ n) ∈ Submodule.span ℤ (Set.range
      fun i : Fin (k + 1) => AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((i : ℕ) : ℤ))) := by
  obtain rfl | h₀ := h₀.eq_or_lt
  · simp
  obtain rfl | h₁ := h₁.eq_or_lt
  · simp
  lift n to ℕ using by omega
  exact Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩

/-- The classes of `S_0`, …, `S_k` span the quotient of `ℤ[X]` by `S_{k+1}`. -/
theorem top_le_span_mk_S :
    ⊤ ≤ Submodule.span ℤ (Set.range
      fun i : Fin (k + 1) => AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((i : ℕ) : ℤ))) := by
  set M := Submodule.span ℤ (Set.range
    fun i : Fin (k + 1) => AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((i : ℕ) : ℤ))) with hM
  have hroot : ∀ w ∈ M, AdjoinRoot.root (S ℤ ((k : ℤ) + 1)) * w ∈ M := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have h : AdjoinRoot.root (S ℤ ((k : ℤ) + 1)) * AdjoinRoot.mk (S ℤ ((k : ℤ) + 1))
            (S ℤ ((i : ℕ) : ℤ)) =
          AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ (((i : ℕ) : ℤ) + 1)) +
            AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ (((i : ℕ) : ℤ) - 1)) := by
        rw [← AdjoinRoot.mk_X, ← map_mul, ← map_add]
        congr 1
        rw [S_add_one]
        ring
      rw [h]
      have hi := i.2
      exact M.add_mem (mk_S_mem_span k (by omega) (by omega))
        (mk_S_mem_span k (by omega) (by omega))
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ => rw [mul_add]; exact M.add_mem h₁ h₂
    | smul c w _ h => rw [mul_smul_comm]; exact M.smul_mem c h
  have hmul : ∀ y : AdjoinRoot (S ℤ ((k : ℤ) + 1)), ∀ w ∈ M, y * w ∈ M := by
    intro y
    have hy : y ∈ Algebra.adjoin ℤ {AdjoinRoot.root (S ℤ ((k : ℤ) + 1))} := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    induction hy using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hroot
    | algebraMap c => intro w hw; rw [← Algebra.smul_def]; exact M.smul_mem c hw
    | add y₁ y₂ _ _ h₁ h₂ => intro w hw; rw [add_mul]; exact M.add_mem (h₁ w hw) (h₂ w hw)
    | mul y₁ y₂ _ _ h₁ h₂ => intro w hw; rw [mul_assoc]; exact h₁ _ (h₂ w hw)
  intro y _
  have h1 : (1 : AdjoinRoot (S ℤ ((k : ℤ) + 1))) ∈ M := by
    simpa using mk_S_mem_span k (n := 0) (by omega) (by omega)
  simpa using hmul y 1 h1

/-- The classes of the Chebyshev polynomials `S_0`, …, `S_k` are a basis over `ℤ` of the
quotient of `ℤ[X]` by `S_{k+1}`. -/
theorem exists_basis_mk_S :
    ∃ b : Module.Basis (Fin (k + 1)) ℤ (AdjoinRoot (S ℤ ((k : ℤ) + 1))),
      ∀ i, b i = AdjoinRoot.mk (S ℤ ((k : ℤ) + 1)) (S ℤ ((i : ℕ) : ℤ)) := by
  have hmonic : (S ℤ ((k : ℤ) + 1)).Monic := mod_cast ClebschGordanRing.monic_S (k + 1)
  have hdeg : (S ℤ ((k : ℤ) + 1)).natDegree = k + 1 :=
    mod_cast ClebschGordanRing.natDegree_S (k + 1)
  have := hmonic.free_adjoinRoot
  have := hmonic.finite_adjoinRoot
  have hcard : Fintype.card (Fin (k + 1)) = Module.finrank ℤ (AdjoinRoot (S ℤ ((k : ℤ) + 1))) := by
    rw [Fintype.card_fin, (AdjoinRoot.powerBasis' hmonic).finrank, AdjoinRoot.powerBasis'_dim, hdeg]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ (top_le_span_mk_S k) hcard,
    fun i => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩

end Quotient

end Polynomial.Chebyshev
