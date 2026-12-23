import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-!
# Loops through each handle at most once

For a family of pairs `a i`, `b i` in a group, a pattern chooses in each handle whether `a i` and
whether `(b i)⁻¹` is used. Its loop is the product of the chosen letters in increasing order; for
standard generators of a surface group these are simple loops. The rotation at `k` is the loop
read from the handle `k` on.

## Main results

* `rotation_succ`: the rotations telescope;
* `exists_handleLoop_eq_sortedProd`: the increasing products of the letters are these loops.
-/

namespace Canon.CharacterVariety.Tangent

variable {G : Type*} [Group G] {g : ℕ} (a b : Fin g → G) (p : Fin g → Bool × Bool)

/-- The first chosen letter in a handle, or one. -/
def letterA (i : Fin g) : G :=
  cond (p i).1 (a i) 1

/-- The second chosen letter in a handle, or one. -/
def letterB (i : Fin g) : G :=
  cond (p i).2 (b i)⁻¹ 1

/-- The product of the letters chosen in the first `k` handles. -/
def prefixLoop (k : ℕ) : G :=
  ((List.ofFn fun i => letterA a p i * letterB b p i).take k).prod

/-- The loop of a pattern. -/
def handleLoop : G :=
  prefixLoop a b p g

/-- The loop read from handle `k` on. -/
def rotation (k : ℕ) : G :=
  (prefixLoop a b p k)⁻¹ * handleLoop a b p * prefixLoop a b p k

/-- The loop read from the middle of handle `i` on. -/
def middleRotation (i : Fin g) : G :=
  (letterA a p i)⁻¹ * rotation a b p i * letterA a p i

@[simp]
theorem prefixLoop_zero : prefixLoop a b p 0 = 1 := rfl

theorem prefixLoop_succ (i : Fin g) :
    prefixLoop a b p (i + 1) = prefixLoop a b p i * (letterA a p i * letterB b p i) := by
  rw [prefixLoop, prefixLoop, List.prod_take_succ _ _ (by simp)]
  simp

@[simp]
theorem rotation_zero : rotation a b p 0 = handleLoop a b p := by
  simp [rotation]

@[simp]
theorem rotation_self : rotation a b p g = handleLoop a b p := by
  simp [rotation, handleLoop]

theorem rotation_succ (i : Fin g) :
    rotation a b p (i + 1) =
      (letterB b p i)⁻¹ * middleRotation a b p i * letterB b p i := by
  simp only [rotation, middleRotation, prefixLoop_succ, _root_.mul_inv_rev, mul_assoc]

/-- The chosen letters of a handle. -/
def piece (x : Bool × Bool) (A B : G) : G :=
  cond x.1 A 1 * cond x.2 B⁻¹ 1

theorem letterA_mul_letterB (i : Fin g) : letterA a p i * letterB b p i = piece (p i) (a i) (b i) :=
  rfl

variable {a b} {q : Fin g → Bool × Bool} {k : Fin g}

/-- The prefixes of a pattern supported in one handle are one or its piece. -/
theorem prefixLoop_eq_ite (h : ∀ i, i ≠ k → q i = (false, false)) {l : ℕ} (hl : l ≤ g) :
    prefixLoop a b q l = if (k : ℕ) < l then piece (q k) (a k) (b k) else 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e := prefixLoop_succ a b q ⟨l, hl⟩
    simp only at e
    rw [e, ih (Nat.le_of_succ_le hl), letterA_mul_letterB]
    by_cases hlk : (⟨l, hl⟩ : Fin g) = k
    · subst hlk
      simp
    · have : (k : ℕ) ≠ l := fun e => hlk (Fin.ext e.symm)
      simp [h _ hlk, piece, show (k : ℕ) < l + 1 ↔ (k : ℕ) < l by omega]

/-- The loop of a pattern supported in one handle is its piece. -/
theorem handleLoop_eq_piece (h : ∀ i, i ≠ k → q i = (false, false)) :
    handleLoop a b q = piece (q k) (a k) (b k) := by
  rw [handleLoop, prefixLoop_eq_ite h le_rfl, if_pos k.2]

/-- The increasing product over a set of indices is the product with ones inserted. -/
theorem prod_map_sort_eq {n : ℕ} (w : Fin n → G) (s : Finset (Fin n)) :
    ((s.sort (· ≤ ·)).map w).prod = (List.ofFn fun k => if k ∈ s then w k else 1).prod := by
  have hl : s.sort (· ≤ ·) = (List.finRange n).filter (fun k => decide (k ∈ s)) := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ h h' => absurd h' (lt_asymm h))
      (Finset.sortedLT_sort s).pairwise ((List.pairwise_lt_finRange _).filter _) ?_
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((List.nodup_finRange _).filter _)).2 fun k => by simp
  have hf : ∀ l : List (Fin n), ((l.filter fun k => decide (k ∈ s)).map w).prod =
      (l.map fun k => if k ∈ s then w k else 1).prod := fun l => by
    induction l with
    | nil => rfl
    | cons k l ih => by_cases hk : k ∈ s <;> simp [hk, ih]
  rw [hl, hf, ← List.ofFn_eq_map]

/-- Every increasing product of the letters is the loop of a pattern. -/
theorem exists_handleLoop_eq_sortedProd (a b : Fin g → G) (s : Finset (Fin (g * 2))) :
    ∃ p : Fin g → Bool × Bool, handleLoop a b p = ((s.sort (· ≤ ·)).map fun k =>
      cond ((finProdFinEquiv.symm k).2 == 0) (a (finProdFinEquiv.symm k).1)
        (b (finProdFinEquiv.symm k).1)⁻¹).prod := by
  refine ⟨fun i => (decide (finProdFinEquiv (i, 0) ∈ s), decide (finProdFinEquiv (i, 1) ∈ s)), ?_⟩
  set w := fun k : Fin (g * 2) => cond ((finProdFinEquiv.symm k).2 == 0)
    (a (finProdFinEquiv.symm k).1) (b (finProdFinEquiv.symm k).1)⁻¹
  rw [prod_map_sort_eq, List.ofFn_mul, List.prod_flatten, handleLoop, prefixLoop,
    List.take_of_length_le (by simp), List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  have h0 : ∀ (j : Fin 2) h, (⟨(i : ℕ) * 2 + (j : ℕ), h⟩ : Fin (g * 2)) = finProdFinEquiv (i, j) :=
    fun j h => Fin.ext (by simp [finProdFinEquiv]; omega)
  simp only [Function.comp_apply, h0, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, w, Equiv.symm_apply_apply]
  simp [letterA, letterB, Bool.cond_decide]

end Canon.CharacterVariety.Tangent
