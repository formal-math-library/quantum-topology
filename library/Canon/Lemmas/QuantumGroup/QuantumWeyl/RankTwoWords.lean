/-
Alternating words in two letters of the Weyl group of a Cartan datum.
-/
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# Alternating reduced words in two letters

Let `i ≠ j` be two indices of a Cartan datum with `a i j * a j i = 0, 1, 2, 3`, so that the
product `s_i s_j` has the order `m = 2, 3, 4, 6` in the Weyl group.  The alternating word
`b = [i, j, i, …]` of length `m - 1` sends the simple root of the next letter `l` to the simple
root of `j`, and `b ++ [l]` is reduced:

* `CartanDatum.wordProd_alternating_two`: `m = 2`, `b = [i]`, `l = j`;
* `CartanDatum.wordProd_alternating_three`: `m = 3`, `b = [i, j]`, `l = i`;
* `CartanDatum.wordProd_alternating_four`: `m = 4`, `b = [i, j, i]`, `l = j`;
* `CartanDatum.wordProd_alternating_six`: `m = 6`, `b = [i, j, i, j, i]`, `l = j`.

These are the identities behind the braid relations of the quantum Weyl group: the two
alternating words of length `m` are `b ++ [l]` and `j :: b`.
-/

namespace QuantumGroup

namespace CartanDatum

open Finsupp

variable {I : Type*} (C : CartanDatum I)

/-- A simple reflection on a combination of its own simple root and another one:
`s_i (x α_i + y α_j) = (-a i j * y - x) α_i + y α_j`. -/
theorem rootLatticeReflection_pair_left (i j : I) (x y : ℤ) :
    C.rootLatticeReflection i (single i x + single j y) =
      single i (-C.cartan i j * y - x) + single j y := by
  rw [map_add, rootLatticeReflection_single_self, rootLatticeReflection_single,
    sub_eq_add_neg (single j y), ← single_neg, add_left_comm, ← single_add, add_comm]
  congr 2
  ring

/-- A simple reflection on a combination of another simple root and its own:
`s_j (x α_i + y α_j) = x α_i + (-a j i * x - y) α_j`. -/
theorem rootLatticeReflection_pair_right (i j : I) (x y : ℤ) :
    C.rootLatticeReflection j (single i x + single j y) =
      single i x + single j (-C.cartan j i * x - y) := by
  rw [add_comm, rootLatticeReflection_pair_left, add_comm]

/-- A reduced word followed by a letter whose simple root it sends to a combination of two
simple roots with coefficients `≥ 0` is reduced. -/
theorem IsReducedWord.append_singleton_of_pair {u : List I} (hu : C.IsReducedWord u) {l i j : I}
    {x y : ℤ} (h : C.wordProd u (single l 1) = single i x + single j y) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : C.IsReducedWord (u ++ [l]) := by
  refine IsReducedWord.append_singleton C hu l ?_
  rw [h]
  exact add_nonneg (single_nonneg.mpr hx) (single_nonneg.mpr hy)

variable {i j : I}

/-- `m = 2`: when `a i j = 0` the word `[i]` fixes `α_j` and `[i, j]` is reduced. -/
theorem wordProd_alternating_two (h : C.cartan i j = 0) :
    C.wordProd [i] (single j 1) = single j 1 ∧ C.IsReducedWord [i, j] := by
  have e : C.wordProd [i] (single j 1) = single i 0 + single j 1 := by
    simp [wordProd_cons, rootLatticeReflection_single, h]
  refine ⟨by simpa using e, ?_⟩
  exact IsReducedWord.append_singleton_of_pair C (C.isReducedWord_singleton i) e le_rfl
    zero_le_one

/-- `s_i α_j` as a combination of the two simple roots. -/
theorem wordProd_singleton_single (i j : I) :
    C.wordProd [i] (single j 1) = single i (-C.cartan i j) + single j 1 := by
  have e : (single j 1 : I →₀ ℤ) = single i 0 + single j 1 := by simp
  conv_lhs => rw [e]
  rw [wordProd_cons, wordProd_nil, AddMonoidHom.comp_id, rootLatticeReflection_pair_left]
  simp

/-- `s_i s_j α_i` as a combination of the two simple roots. -/
theorem wordProd_pair_single (i j : I) :
    C.wordProd [i, j] (single i 1) =
      single i (C.cartan i j * C.cartan j i - 1) + single j (-C.cartan j i) := by
  rw [wordProd_cons, AddMonoidHom.comp_apply, wordProd_singleton_single, add_comm,
    rootLatticeReflection_pair_left]
  congr 2
  ring

/-- `s_i s_j s_i α_j` as a combination of the two simple roots. -/
theorem wordProd_triple_single (i j : I) :
    C.wordProd [i, j, i] (single j 1) =
      single i (-C.cartan i j * (C.cartan i j * C.cartan j i - 2)) +
        single j (C.cartan i j * C.cartan j i - 1) := by
  rw [wordProd_cons, AddMonoidHom.comp_apply, wordProd_pair_single, add_comm,
    rootLatticeReflection_pair_left]
  congr 2 <;> ring

/-- `s_i s_j s_i s_j α_i` as a combination of the two simple roots. -/
theorem wordProd_quad_single (i j : I) :
    C.wordProd [i, j, i, j] (single i 1) =
      single i (C.cartan i j * C.cartan j i * (C.cartan i j * C.cartan j i - 3) + 1) +
        single j (-C.cartan j i * (C.cartan i j * C.cartan j i - 2)) := by
  rw [wordProd_cons, AddMonoidHom.comp_apply, wordProd_triple_single, add_comm,
    rootLatticeReflection_pair_left]
  congr 2 <;> ring

/-- `s_i s_j s_i s_j s_i α_j` as a combination of the two simple roots. -/
theorem wordProd_quint_single (i j : I) :
    C.wordProd [i, j, i, j, i] (single j 1) =
      single i (-C.cartan i j *
          ((C.cartan i j * C.cartan j i) ^ 2 - 4 * (C.cartan i j * C.cartan j i) + 3)) +
        single j (C.cartan i j * C.cartan j i * (C.cartan i j * C.cartan j i - 3) + 1) := by
  rw [wordProd_cons, AddMonoidHom.comp_apply, wordProd_quad_single, add_comm,
    rootLatticeReflection_pair_left]
  congr 2 <;> ring

/-- The alternating word `[i, j]` is reduced for `i ≠ j`. -/
theorem isReducedWord_pair (hij : i ≠ j) : C.IsReducedWord [i, j] :=
  IsReducedWord.append_singleton_of_pair C (C.isReducedWord_singleton i)
    (C.wordProd_singleton_single i j) (neg_nonneg.mpr (C.cartan_nonpos i j hij)) zero_le_one

/-- The alternating word `[i, j, i]` is reduced when `a i j * a j i ≥ 1`. -/
theorem isReducedWord_triple (hij : i ≠ j) (h : 1 ≤ C.cartan i j * C.cartan j i) :
    C.IsReducedWord [i, j, i] :=
  IsReducedWord.append_singleton_of_pair C (C.isReducedWord_pair hij)
    (C.wordProd_pair_single i j) (by linarith) (neg_nonneg.mpr (C.cartan_nonpos j i hij.symm))

/-- The alternating word `[i, j, i, j]` is reduced when `a i j * a j i ≥ 2`. -/
theorem isReducedWord_quad (hij : i ≠ j) (h : 2 ≤ C.cartan i j * C.cartan j i) :
    C.IsReducedWord [i, j, i, j] :=
  IsReducedWord.append_singleton_of_pair C (C.isReducedWord_triple hij (by linarith))
    (C.wordProd_triple_single i j)
    (mul_nonneg (neg_nonneg.mpr (C.cartan_nonpos i j hij)) (by linarith)) (by linarith)

/-- `m = 3`: when `a i j * a j i = 1` the word `[i, j]` sends `α_i` to `α_j` and `[i, j, i]` is
reduced. -/
theorem wordProd_alternating_three (hij : i ≠ j) (h : C.cartan i j * C.cartan j i = 1) :
    C.wordProd [i, j] (single i 1) = single j 1 ∧ C.IsReducedWord [i, j, i] := by
  refine ⟨?_, C.isReducedWord_triple hij h.ge⟩
  rw [wordProd_pair_single, h]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact absurd (C.cartan_nonpos i j hij) (by omega)
  · simp [h2]

/-- `m = 4`: when `a i j * a j i = 2` the word `[i, j, i]` fixes `α_j` and `[i, j, i, j]` is
reduced. -/
theorem wordProd_alternating_four (hij : i ≠ j) (h : C.cartan i j * C.cartan j i = 2) :
    C.wordProd [i, j, i] (single j 1) = single j 1 ∧ C.IsReducedWord [i, j, i, j] := by
  refine ⟨?_, C.isReducedWord_quad hij h.ge⟩
  rw [wordProd_triple_single, h]
  simp

/-- `m = 6`: when `a i j * a j i = 3` the word `[i, j, i, j, i]` fixes `α_j` and
`[i, j, i, j, i, j]` is reduced. -/
theorem wordProd_alternating_six (hij : i ≠ j) (h : C.cartan i j * C.cartan j i = 3) :
    C.wordProd [i, j, i, j, i] (single j 1) = single j 1 ∧
      C.IsReducedWord [i, j, i, j, i, j] := by
  have e : C.wordProd [i, j, i, j, i] (single j 1) = single j 1 := by
    rw [wordProd_quint_single, h]
    simp
  refine ⟨e, ?_⟩
  have h5 : C.IsReducedWord [i, j, i, j, i] :=
    IsReducedWord.append_singleton_of_pair C (C.isReducedWord_quad hij (by linarith))
      (C.wordProd_quad_single i j) (by rw [h]; norm_num)
      (mul_nonneg (neg_nonneg.mpr (C.cartan_nonpos j i hij.symm)) (by linarith))
  exact IsReducedWord.append_singleton C h5 j (by rw [e]; exact single_nonneg.mpr zero_le_one)

/-- In finite type two distinct indices have `a i j * a j i = 0, 1, 2` or `3`. -/
theorem IsFiniteType.cartan_mul_cartan_cases [Fintype I] (hC : C.IsFiniteType) (hij : i ≠ j) :
    C.cartan i j * C.cartan j i = 0 ∨ C.cartan i j * C.cartan j i = 1 ∨
      C.cartan i j * C.cartan j i = 2 ∨ C.cartan i j * C.cartan j i = 3 := by
  have h1 := hC.cartan_mul_cartan_lt_four hij
  have h2 : 0 ≤ C.cartan i j * C.cartan j i :=
    mul_nonneg_of_nonpos_of_nonpos (C.cartan_nonpos i j hij) (C.cartan_nonpos j i hij.symm)
  omega

end CartanDatum

end QuantumGroup
