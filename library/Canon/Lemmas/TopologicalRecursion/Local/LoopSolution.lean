/-
Local solutions of the loop equations, as numbers.
-/
import Canon.Lemmas.TopologicalRecursion.Local.Flow
import Mathlib.Data.Fintype.Powerset

/-!
# Solutions of the local loop equations

Numbers `F g m`, for a genus and a multiset of heights, solve the local loop equations of `R`
when they are unstable zero, vanish above the dimension `3 g - 3 + n` and, for every level `j` and
all labels `K`, the coefficient of level `j` of the square of the field moved by `R` vanishes on
them.  The field of a label `d` is `(-1) ^ d` times the mode `-1 - d` and the dilaton is the mode
`-2`.

## Main definitions

* `TopologicalRecursion.Local.pairCoeff`, `TopologicalRecursion.Local.pairTerm`.
* `TopologicalRecursion.Local.IsLoopSolution`.
-/

noncomputable section

namespace TopologicalRecursion.Local

/-- The coefficient of level `j` in the product of the moved modes `i` and `i'`. -/
def pairCoeff (r : ℕ → ℂ) (j : ℕ) (i i' : ℤ) : ℂ :=
  if 0 ≤ i + i' + 2 - j then levelCoeff r j (i + i' + 2 - j).toNat i else 0

/-- The multiset of the heights at the labels in `J`. -/
def labels {n : ℕ} (K : Fin n → ℕ) (J : Finset (Fin n)) : Multiset ℕ :=
  J.val.map K

theorem labels_insert {n : ℕ} (K : Fin n → ℕ) {J : Finset (Fin n)} {i : Fin n} (h : i ∉ J) :
    labels K (insert i J) = K i ::ₘ labels K J := by
  rw [labels, Finset.insert_val, Multiset.ndinsert_of_notMem (a := i) (s := J.val) h, Multiset.map_cons]
  rfl

theorem card_labels {n : ℕ} (K : Fin n → ℕ) (J : Finset (Fin n)) :
    Multiset.card (labels K J) = J.card :=
  Multiset.card_map _ _

theorem sum_labels {n : ℕ} (K : Fin n → ℕ) (J : Finset (Fin n)) :
    (labels K J).sum = ∑ i ∈ J, K i :=
  rfl

/-- What two stable ends of heights `a` and `b` carry besides the labels `K`. -/
def pairTerm (F : ℕ → Multiset ℕ → ℂ) (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (a b : ℕ) : ℂ :=
  (if g = 0 then 0 else F (g - 1) (a ::ₘ b ::ₘ labels K Finset.univ)) +
    ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
      F m (a ::ₘ labels K J) * F (g - m) (b ::ₘ labels K Jᶜ)

/-- The coefficient of level `j` of the loop equation at `(g, K)`, with heights below `N`. -/
def loopValue (r : ℕ → ℂ) (F : ℕ → Multiset ℕ → ℂ) (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j N : ℕ) :
    ℂ :=
  (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, pairCoeff r j a b * pairTerm F g K a b) +
    2 * ∑ b ∈ Finset.range N, (pairCoeff r j (-2) b * F g (b ::ₘ labels K Finset.univ) +
      ∑ i, (-1) ^ K i * pairCoeff r j (-1 - K i) b *
        F g (b ::ₘ labels K (Finset.univ.erase i))) +
    (if g = 0 ∧ n = 2 then ∑ i, ∑ i' ∈ Finset.univ.erase i,
      (-1) ^ K i * (-1) ^ K i' * pairCoeff r j (-1 - K i) (-1 - K i') else 0) +
    if g = 1 ∧ n = 0 then (if j = 1 then 1 / 4 else if j = 0 then r 1 else 0) else 0

/-- The numbers `F` solve the local loop equations of the series with coefficients `r`. -/
structure IsLoopSolution (r : ℕ → ℂ) (F : ℕ → Multiset ℕ → ℂ) : Prop where
  unstable : ∀ m : Multiset ℕ, Multiset.card m ≤ 2 → F 0 m = 0
  bound : ∀ (g : ℕ) (m : Multiset ℕ), F g m ≠ 0 → m.sum + 3 ≤ 3 * g + Multiset.card m
  eqn : ∀ (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j N : ℕ), 3 * g + n + 2 ≤ N →
    loopValue r F g K j N = 0

end TopologicalRecursion.Local
