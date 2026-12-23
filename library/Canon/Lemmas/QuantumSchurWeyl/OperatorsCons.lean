/-
The operators of quantum sl_N on a word with a first letter.
-/
import Canon.Lemmas.QuantumSchurWeyl.Operators

/-!
# The operators of quantum `sl_N` on a word with a first letter

With a letter `z` in front of a word, the raising operator is the sum of raising `z`, weighted by
the torus ratio of the word, and of raising the word; the lowering operator is the sum of
lowering `z` and of lowering the word, weighted by the inverse ratio of `z`.

* `QuantumSchurWeyl.prepend`: a letter in front of a word.
* `QuantumSchurWeyl.raise_prepend`, `QuantumSchurWeyl.lower_prepend`: the operators on such
  words.
-/

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {K : Type*} [Field K] {N n : ℕ}

/-- A letter in front of every word. -/
noncomputable def prepend (z : Fin N) :
    ((Fin n → Fin N) →₀ K) →ₗ[K] ((Fin (n + 1) → Fin N) →₀ K) :=
  Finsupp.lmapDomain K K fun f : Fin n → Fin N => (Fin.cons z f : Fin (n + 1) → Fin N)

/-- A letter in front of a word. -/
@[simp] theorem prepend_bas (z : Fin N) (f : Fin n → Fin N) :
    prepend z (bas f : (Fin n → Fin N) →₀ K) = bas (Fin.cons z f : Fin (n + 1) → Fin N) := by
  simp [prepend, bas]

/-- The excess over all positions is the difference of the numbers of the two letters. -/
theorem excess_univ (a b : Fin N) (f : Fin n → Fin N) :
    excess a b Finset.univ f = (letterCount f a : ℤ) - letterCount f b := by
  simp [excess, letterCount, Finset.sum_sub_distrib, Finset.sum_boole]

/-- The numbers of the letters of a word with a first letter. -/
theorem letterCount_cons (z : Fin N) (f : Fin n → Fin N) (a : Fin N) :
    letterCount (Fin.cons z f : Fin (n + 1) → Fin N) a =
      (if z = a then 1 else 0) + letterCount f a := by
  simp only [letterCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- A sum over the positions after a successor is one over the positions of the tail. -/
theorem excess_Ioi_succ (a b z : Fin N) (f : Fin n → Fin N) (p : Fin n) :
    excess a b (Finset.Ioi p.succ) (Fin.cons z f : Fin (n + 1) → Fin N) =
      excess a b (Finset.Ioi p) f := by
  simp only [excess, Fin.Ioi_succ, Finset.sum_map, Fin.coe_succEmb, Fin.cons_succ]

/-- The positions after the first are those of the tail. -/
theorem excess_Ioi_zero (a b z : Fin N) (f : Fin n → Fin N) :
    excess a b (Finset.Ioi 0) (Fin.cons z f : Fin (n + 1) → Fin N) =
      (letterCount f a : ℤ) - letterCount f b := by
  rw [← excess_univ]
  simp only [excess, Fin.Ioi_zero_eq_map, Finset.sum_map, Fin.coe_succEmb, Fin.cons_succ]

/-- The positions before a successor are the first and those of the tail. -/
theorem excess_Iio_succ (a b z : Fin N) (f : Fin n → Fin N) (p : Fin n) :
    excess a b (Finset.Iio p.succ) (Fin.cons z f : Fin (n + 1) → Fin N) =
      ((if z = a then 1 else 0) - if z = b then 1 else 0) + excess a b (Finset.Iio p) f := by
  have h : Finset.Iio p.succ = insert 0 ((Finset.Iio p).map (Fin.succEmb n)) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  rw [excess, h, Finset.sum_insert (by simp), Finset.sum_map, excess]
  simp only [Fin.cons_zero, Fin.coe_succEmb, Fin.cons_succ]

/-- The raising operator on a word with a first letter. -/
theorem raise_prepend {q : K} (a b z : Fin N) (f : Fin n → Fin N) :
    raise q a b (prepend z (bas f)) =
      (if z = b then q ^ ((letterCount f a : ℤ) - letterCount f b) • prepend a (bas f) else 0) +
        prepend z (raise q a b (bas f)) := by
  rw [prepend_bas, prepend_bas, raise_bas, raise_bas, Fin.sum_univ_succ, map_sum]
  congr 1
  · rw [excess_Ioi_zero]
    simp [Fin.update_cons_zero]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.cons_succ, excess_Ioi_succ, ← Fin.cons_update]
    split_ifs <;> simp

/-- The lowering operator on a word with a first letter. -/
theorem lower_prepend {q : K} (hq : q ≠ 0) (a b z : Fin N) (f : Fin n → Fin N) :
    lower q a b (prepend z (bas f)) =
      (if z = a then prepend b (bas f) else 0) +
        q ^ (-((if z = a then (1 : ℤ) else 0) - if z = b then 1 else 0)) •
          prepend z (lower q a b (bas f)) := by
  rw [prepend_bas, prepend_bas, lower_bas, lower_bas, Fin.sum_univ_succ, map_sum, Finset.smul_sum]
  congr 1
  · rw [show (Finset.Iio (0 : Fin (n + 1))) = ∅ by ext j; simp, excess, Finset.sum_empty]
    simp [Fin.update_cons_zero]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.cons_succ, excess_Iio_succ, ← Fin.cons_update]
    rw [neg_add, zpow_add₀ hq]
    split_ifs <;> simp [smul_smul]

end QuantumSchurWeyl
