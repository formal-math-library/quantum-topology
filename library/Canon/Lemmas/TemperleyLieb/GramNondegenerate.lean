/-
The Gram matrices of the monic Temperley–Lieb diagrams: block form at a generic loop value from
the Jones–Wenzl elements, and non-degeneracy on the critical line at a root of unity.
-/
import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.GramBlock

/-!
# Non-degeneracy of the Gram form on the critical line

* `ptrace_jonesWenzl`: the partial trace of the Jones–Wenzl element on `t + 2` strands is a
  multiple of the Jones–Wenzl element on `t + 1` strands;
* `markovTrace_jonesWenzl`: the Markov trace of the Jones–Wenzl element on `n` strands is
  `S_n (δ)`;
* `gram_block_of_ne_zero`: at a loop value `δ` where `S_0, …, S_(t+2)` do not vanish, the Gram
  matrix of the monic diagrams from `t + 1` to `n + 1` points is congruent, by a unitriangular
  matrix, to the block diagonal matrix of the Gram matrix from `t` to `n` points and
  `S_(t+2) (δ) / S_(t+1) (δ)` times the Gram matrix from `t + 2` to `n` points;
* `det_gram_ne_zero`: at `δ = q + q⁻¹` with `q ^ 2` a primitive `m`-th root of unity, the Gram
  matrix of the monic diagrams from `m - 1` to `m - 1 + 2 * p` points is non-degenerate.
-/

namespace TemperleyLiebB

section jonesWenzl

variable {k : Type*} [CommRing k] {δ : k} {t : ℕ}

/-- The partial trace of the Jones–Wenzl element on `t + 2` strands is a multiple of the
Jones–Wenzl element on `t + 1` strands. -/
theorem ptrace_jonesWenzl
    (hΔ : ∀ j : ℕ, j < t + 1 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    ptrace δ (t + 1) (jonesWenzl k δ (t + 2)) =
      (δ - (Polynomial.Chebyshev.S k t).eval δ *
        Ring.inverse ((Polynomial.Chebyshev.S k (t + 1)).eval δ)) • jonesWenzl k δ (t + 1) := by
  have hJ : compose δ (jonesWenzl k δ (t + 1)) (jonesWenzl k δ (t + 1)) = jonesWenzl k δ (t + 1) :=
    jonesWenzl_mul_self hΔ
  exact ptrace_wenzl δ _ (jonesWenzl k δ (t + 1)) hJ

/-- The Markov trace of the Jones–Wenzl element on `n` strands is the value at the loop value of
the `n`-th Chebyshev polynomial `S`, when the values of `S_0, …, S_(n-1)` are units. -/
theorem markovTrace_jonesWenzl : ∀ (n : ℕ),
    (∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) →
    markovTrace k δ n (jonesWenzl k δ n) = (Polynomial.Chebyshev.S k n).eval δ := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro _
    rw [jonesWenzl_zero, markovTrace_one, pow_zero]
    simp
  | one =>
    intro _
    rw [jonesWenzl_one, markovTrace_one, pow_one]
    simp
  | more n _ ih =>
    intro hΔ
    have hΔ1 : ∀ j : ℕ, j < n + 1 → IsUnit ((Polynomial.Chebyshev.S k j).eval δ) :=
      fun j hj => hΔ j (by omega)
    have hu := hΔ (n + 1) (by omega)
    have h1 := markovTrace_ptrace δ (jonesWenzl k δ (n + 2))
    rw [ptrace_jonesWenzl hΔ1] at h1
    have h2 : markovTrace k δ (n + 1)
        ((δ - (Polynomial.Chebyshev.S k n).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) • jonesWenzl k δ (n + 1)) =
        (δ - (Polynomial.Chebyshev.S k n).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) *
            (Polynomial.Chebyshev.S k (n + 1 : ℕ)).eval δ := by
      rw [map_smul, ih hΔ1, smul_eq_mul]
    rw [← h1, h2]
    push_cast at hu ⊢
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, sub_mul, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

end jonesWenzl

section generic

open Matrix Polynomial

variable {K : Type*} [Field K]

/-- The values of the Gram matrix over the polynomial ring with loop value `X`. -/
theorem gram_X_map_eval (x : K) (t n : ℕ) :
    (gram (X : K[X]) t n).map (eval x) = gram x t n := by
  have h := gram_map (evalRingHom x) (X : K[X]) t n
  rwa [coe_evalRingHom, eval_X] at h

/-- **The block form of the Gram matrix at a generic loop value.** If the values at `δ` of the
Chebyshev polynomials `S_0, …, S_(t+2)` do not vanish, then a unitriangular change of basis
brings the Gram matrix of the monic diagrams from `t + 1` to `n + 1` points to block diagonal
form, with blocks the Gram matrix of the monic diagrams from `t` to `n` points and
`S_(t+2) (δ) / S_(t+1) (δ)` times that of the monic diagrams from `t + 2` to `n` points. -/
theorem gram_block_of_ne_zero (δ : K) (t n : ℕ)
    (h : ∀ j : ℕ, j ≤ t + 2 → (Chebyshev.S K (j : ℤ)).eval δ ≠ 0) :
    ∃ M : Matrix (MonicDiagram t n) (MonicDiagram (t + 2) n) K,
      (fromBlocks 1 M 0 1)ᵀ *
          reindex (MonicDiagram.split t n).symm (MonicDiagram.split t n).symm
            (gram δ (t + 1) (n + 1)) *
          fromBlocks 1 M 0 1 =
        fromBlocks (gram δ t n) 0 0
          (((Chebyshev.S K ((t + 2 : ℕ) : ℤ)).eval δ / (Chebyshev.S K ((t + 1 : ℕ) : ℤ)).eval δ) •
            gram δ (t + 2) n) := by
  have hΔ2 : ∀ j : ℕ, j < t + 2 → IsUnit ((Chebyshev.S K j).eval δ) :=
    fun j hj => (h j (by omega)).isUnit
  have hΔ1 : ∀ j : ℕ, j < t + 1 → IsUnit ((Chebyshev.S K j).eval δ) :=
    fun j hj => (h j (by omega)).isUnit
  have hδ : IsUnit δ := by
    have h1 := h 1 (by omega)
    rw [Nat.cast_one, Chebyshev.S_one, eval_X] at h1
    exact h1.isUnit
  have h1 := h (t + 1) (by omega)
  have h2 : (Chebyshev.S K ((t + 2 : ℕ) : ℤ)).eval δ =
      δ * (Chebyshev.S K ((t + 1 : ℕ) : ℤ)).eval δ - (Chebyshev.S K (t : ℤ)).eval δ := by
    push_cast
    rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
  have key : ∀ (f : Diagram (t + 2) (t + 2) →₀ K) (J : Diagram (t + 1) (t + 1) →₀ K),
      f (Diagram.id (t + 2)) = 1 →
      (∀ (l : ℕ) (D : Diagram (t + 2) l), ¬ D.IsMonic →
        compose δ f (Finsupp.single D 1) = 0) →
      ptrace δ (t + 1) f = (δ - (Chebyshev.S K t).eval δ *
        Ring.inverse ((Chebyshev.S K (t + 1)).eval δ)) • J →
      J (Diagram.id (t + 1)) = 1 →
      ∃ M : Matrix (MonicDiagram t n) (MonicDiagram (t + 2) n) K,
        (fromBlocks 1 M 0 1)ᵀ *
            reindex (MonicDiagram.split t n).symm (MonicDiagram.split t n).symm
              (gram δ (t + 1) (n + 1)) *
            fromBlocks 1 M 0 1 =
          fromBlocks (gram δ t n) 0 0
            (((Chebyshev.S K ((t + 2 : ℕ) : ℤ)).eval δ /
              (Chebyshev.S K ((t + 1 : ℕ) : ℤ)).eval δ) • gram δ (t + 2) n) := by
    intro f J hf hkill hpt hJ
    refine gram_block δ t n f _ hf hkill ?_
    rw [← ptrace_apply, hpt, Finsupp.smul_apply, hJ, smul_eq_mul, mul_one,
      Ring.inverse_eq_inv', h2]
    push_cast at h1 ⊢
    field_simp
  exact key (jonesWenzl K δ (t + 2)) (jonesWenzl K δ (t + 1)) (eps_jonesWenzl δ (t + 2))
    (fun l D hD => compose_single_eq_zero_of_not_isMonic hδ
      (fun i hi => ⟨gen_mul_jonesWenzl hΔ2 i hi, jonesWenzl_mul_gen hΔ2 i hi⟩) hD 1)
    (ptrace_jonesWenzl hΔ1) (eps_jonesWenzl δ (t + 1))

/-- **Non-degeneracy on the critical line.** In characteristic zero, if `q * q' = 1` and `q ^ 2`
is a primitive `m`-th root of unity with `2 ≤ m`, then at the loop value `q + q'` the Gram matrix
of the monic diagrams from `m - 1` to `m - 1 + 2 * p` points has nonzero determinant. -/
theorem det_gram_ne_zero [CharZero K] {q q' : K} (h : q * q' = 1) {m : ℕ}
    (hm : IsPrimitiveRoot (q ^ 2) m) (h2 : 2 ≤ m) (p : ℕ) :
    (gram (q + q') (m - 1) (m - 1 + 2 * p)).det ≠ 0 := by
  have key := GramBlock.det_map_eval_ne_zero_of_through_block (K := K) MonicDiagram
    (fun t n => gram (X : K[X]) t n) MonicDiagram.card_self (fun n => det_gram_self _ n)
    (fun n x => ⟨(MonicDiagram.splitZero n).symm, by
      rw [gram_X_map_eval, gram_X_map_eval]
      exact gram_reindex_splitZero x n⟩)
    (fun t n x hx => by
      obtain ⟨M, hM⟩ := gram_block_of_ne_zero x t n hx
      refine ⟨(MonicDiagram.split t n).symm, M, ?_⟩
      rw [gram_X_map_eval, gram_X_map_eval, gram_X_map_eval]
      exact hM) h hm h2 p
  rwa [gram_X_map_eval] at key

end generic

end TemperleyLiebB
