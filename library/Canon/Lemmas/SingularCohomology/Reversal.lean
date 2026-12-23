/-
Reversing the vertices of singular simplices is homotopic to the identity on cochains.
-/
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Reindex
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The reversal of singular cochains

Reversing the order of the vertices of every singular `n`-simplex, with the sign
`(-1) ^ (n (n + 1) / 2)`, is a map of singular cochains that is homotopic to the identity: the
homotopy is the alternating sum over the simplices `[v₀, …, vᵢ, vₙ, …, vᵢ]`.  Hence a cocycle
and its reversal differ by a coboundary.  This is the step behind the commutativity of the cup
product up to sign.

## Main definitions and statements

* `SingularSimplex.revSign n`: the sign `(-1) ^ (n (n + 1) / 2)`.
* `AlgebraicTopology.reversal n φ`: the reversal of an `n`-cochain.
* `AlgebraicTopology.reversalHomotopy n φ`: the homotopy operator, from `(n + 1)`-cochains to
  `n`-cochains.
* `AlgebraicTopology.reversal_sub_eq`: `ρ φ - φ = δ (P φ) + P (δ φ)`.
* `AlgebraicTopology.reversal_sub_mem_singularCoboundaries`: a cocycle and its reversal differ
  by a coboundary.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace SingularSimplex

/-- The sign `(-1) ^ (n (n + 1) / 2)` of the permutation that reverses `n + 1` vertices. -/
def revSign (n : ℕ) : ℤ := (-1) ^ (n * (n + 1) / 2)

/-- The reversal of one vertex has sign `1`. -/
theorem revSign_zero : revSign 0 = 1 := rfl

/-- The recursion for the sign of the reversal of the vertices. -/
theorem revSign_succ (n : ℕ) : revSign (n + 1) = (-1) ^ (n + 1) * revSign n := by
  rw [revSign, revSign, ← pow_add]
  congr 1
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

/-- Powers of `-1` with exponents of the same parity are equal. -/
theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two (n := a), neg_one_pow_eq_pow_mod_two (n := b), h]

/-- The sign of the reversal squares to `1`. -/
theorem revSign_mul_self (n : ℕ) : revSign n * revSign n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [revSign_succ, mul_mul_mul_comm, ih, mul_one, ← pow_add]
    exact Even.neg_one_pow ⟨n + 1, rfl⟩

/-- The sign of the reversal of `p + q + 1` vertices in terms of those of `p + 1` and of `q + 1`
vertices. -/
theorem revSign_add (p q : ℕ) :
    revSign (p + q) = (-1) ^ (p * q) * revSign p * revSign q := by
  induction q with
  | zero => simp [revSign_zero]
  | succ q ih =>
    rw [← add_assoc, revSign_succ, ih, revSign_succ, Nat.mul_succ]
    ring

/-- The function that reverses the vertices `0, …, n`. -/
def rev (n : ℕ) : ℕ → ℕ := fun k => n - k

/-- The function that lists the vertices `0, …, i, n, n - 1, …, i` of an `n`-simplex, in this
order, as the vertices `0, …, n + 1` of an `(n + 1)`-simplex. -/
def fold (n i : ℕ) : ℕ → ℕ := fun k => if k ≤ i then k else n + i + 1 - k

/-- The combinatorial identity behind the homotopy between the reversal and the identity: for a
function `G` of maps of vertices that only depends on the values at `0, …, n + 1`, the signed sum
of `G` over the faces of the simplices `[v₀, …, vᵢ, vₙ₊₁, …, vᵢ]`, plus the signed sum over the
simplices `[v₀, …, vᵢ, vₙ, …, vᵢ]` of the faces, is `G` of the reversal, with its sign, minus `G`
of the identity. -/
theorem sum_fold_skip {A : Type*} [AddCommGroup A] (n : ℕ) (G : (ℕ → ℕ) → A)
    (hG : ∀ f g : ℕ → ℕ, (∀ k ≤ n + 1, f k = g k) → G f = G g) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 2),
        ((-1) ^ (i + j) * revSign (n - i)) • G (skip j ∘ fold n i) +
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 3),
        ((-1) ^ (i + j) * revSign (n + 1 - i)) • G (fold (n + 1) i ∘ skip j) =
      revSign (n + 1) • G (rev (n + 1)) - G id := by
  set U : ℕ → ℕ → A := fun i j => ((-1) ^ (i + j) * revSign (n - i)) • G (skip j ∘ fold n i)
    with hU
  set T : ℕ → ℕ → A := fun i j =>
    ((-1) ^ (i + j) * revSign (n + 1 - i)) • G (fold (n + 1) i ∘ skip j) with hT
  set c : ℕ → A := fun i =>
    revSign (n + 1 - i) • G (fun k => if k < i then k else n + 1 + i - k) with hc
  -- the four kinds of faces
  have F1 : ∀ i j, j ≤ i → i ≤ n → T (i + 1) j = -U i j := by
    intro i j hji hin
    have hfun : G (fold (n + 1) (i + 1) ∘ skip j) = G (skip j ∘ fold n i) := by
      apply hG
      intro k hk
      simp only [Function.comp_apply, fold, skip]
      split_ifs <;> omega
    simp only [hT, hU]
    rw [hfun, ← neg_smul, Nat.add_sub_add_right]
    congr 1
    rw [show i + 1 + j = i + j + 1 by omega, pow_succ]
    ring
  have F2 : ∀ i j, i < j → j ≤ n + 1 → T i j = -U i (n + i + 2 - j) := by
    intro i j hij hjn
    have hfun : G (fold (n + 1) i ∘ skip j) = G (skip (n + i + 2 - j) ∘ fold n i) := by
      apply hG
      intro k hk
      simp only [Function.comp_apply, fold, skip]
      split_ifs <;> omega
    simp only [hT, hU]
    rw [hfun, ← neg_smul]
    congr 1
    rw [show n + 1 - i = (n - i) + 1 by omega, revSign_succ, ← mul_assoc, ← pow_add, ← neg_mul]
    congr 1
    rw [show -((-1 : ℤ) ^ (i + (n + i + 2 - j))) = (-1) ^ (i + (n + i + 2 - j) + 1) by
      rw [pow_succ]; ring]
    exact neg_one_pow_congr (by omega)
  have F3 : ∀ i, T i i = c i := by
    intro i
    have hfun : G (fold (n + 1) i ∘ skip i) = G (fun k => if k < i then k else n + 1 + i - k) := by
      apply hG
      intro k hk
      simp only [Function.comp_apply, fold, skip]
      split_ifs <;> omega
    simp only [hT, hc]
    rw [hfun, Even.neg_one_pow ⟨i, rfl⟩, one_mul]
  have F4 : ∀ i, i ≤ n + 1 → T i (n + 2) = -c (i + 1) := by
    intro i hi
    have hfun : G (fold (n + 1) i ∘ skip (n + 2)) =
        G (fun k => if k < i + 1 then k else n + 1 + (i + 1) - k) := by
      apply hG
      intro k hk
      simp only [Function.comp_apply, fold, skip]
      split_ifs <;> omega
    simp only [hT, hc]
    rw [hfun, ← neg_smul]
    congr 1
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [show n + 1 - i = (n - i) + 1 by omega, show n + 1 - (i + 1) = n - i by omega,
        revSign_succ, ← mul_assoc, ← pow_add,
        neg_one_pow_congr (show (i + (n + 2) + (n - i + 1)) % 2 = 1 % 2 by omega)]
      ring
    · have hi' : i = n + 1 := le_antisymm hi h
      subst hi'
      rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - (n + 1 + 1) = 0 by omega, revSign_zero,
        neg_one_pow_congr (show (n + 1 + (n + 2)) % 2 = 1 % 2 by omega)]
      ring
  -- split the faces of each simplex
  have hsplit : ∀ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 3), T i j =
      ∑ j ∈ Finset.range i, T i j + c i + ∑ j ∈ Finset.Ico (i + 1) (n + 2), T i j - c (i + 1) := by
    intro i hi
    have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.sum_range_succ, F4 i hi', ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n + 2 by omega),
      Finset.sum_range_succ, F3 i]
    abel
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- the faces before the fold
  have hA : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range i, T i j =
      -∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), U i j := by
    rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact F1 i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  -- the faces after the fold
  have hC : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.Ico (i + 1) (n + 2), T i j =
      -∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 1) (n + 2), U i j := by
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrefl := Finset.sum_Ico_reflect (U i) (i + 1) (m := n + 2) (n := n + i + 2) (by omega)
    rw [show n + i + 2 + 1 - (n + 2) = i + 1 by omega,
      show n + i + 2 + 1 - (i + 1) = n + 2 by omega] at hrefl
    rw [← hrefl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact F2 i j (by omega) (by omega)
  have hU' : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 2), U i j =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), U i j +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 1) (n + 2), U i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n + 2 by omega)]
  have htel : ∑ i ∈ Finset.range (n + 2), c i - ∑ i ∈ Finset.range (n + 2), c (i + 1) =
      c 0 - c (n + 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub' c (n + 2)
  have hc0 : c 0 = revSign (n + 1) • G (rev (n + 1)) := by
    simp only [hc]
    rw [Nat.sub_zero]
    refine congrArg _ (hG _ _ fun k _ => ?_)
    simp only [rev]
    rw [if_neg (Nat.not_lt_zero k), Nat.add_zero]
  have hcn : c (n + 2) = G id := by
    simp only [hc]
    rw [show n + 1 - (n + 2) = 0 by omega, revSign_zero, one_smul]
    apply hG
    intro k hk
    rw [if_pos (by omega)]
    rfl
  rw [hA, hC, hU', ← hc0, ← hcn, ← htel]
  abel

end SingularSimplex

namespace AlgebraicTopology

open SingularSimplex

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]

/-- The reversal of a singular `n`-cochain: its value on a singular simplex is its value on the
simplex with the vertices in the opposite order, with the sign `(-1) ^ (n (n + 1) / 2)`. -/
noncomputable def reversal (n : ℕ) (φ : singularCochain X A n) : singularCochain X A n :=
  fun s => revSign n • φ (pull n (rev n) s)

/-- The homotopy between the reversal and the identity, from `(n + 1)`-cochains to `n`-cochains:
the value on a singular `n`-simplex `[v₀, …, vₙ]` is the signed sum of the values on the
`(n + 1)`-simplices `[v₀, …, vᵢ, vₙ, …, vᵢ]`. -/
noncomputable def reversalHomotopy (n : ℕ) (φ : singularCochain X A (n + 1)) :
    singularCochain X A n :=
  fun s => ∑ i ∈ Finset.range (n + 1),
    ((-1) ^ i * revSign (n - i)) • φ (pull (n + 1) (fold n i) s)

/-- The reversal of a singular `0`-cochain is the cochain. -/
theorem reversal_zero (φ : singularCochain X A 0) : reversal 0 φ = φ := by
  funext s
  rw [reversal, revSign_zero, one_smul, pull_of_forall_eq (fun k hk => by simp only [rev]; omega)]

/-- The homotopy operator sends the zero cochain to zero. -/
theorem reversalHomotopy_zero (n : ℕ) :
    reversalHomotopy n (0 : singularCochain X A (n + 1)) = 0 := by
  funext s
  simp [reversalHomotopy]

variable (R : Type w) [CommRing R] [Module R A]

/-- **The reversal is homotopic to the identity**: for a singular cochain `φ` of degree `n + 1`,
`ρ φ - φ = δ (P φ) + P (δ φ)`, where `ρ` is the reversal and `P` is the homotopy operator. -/
theorem reversal_sub_eq (n : ℕ) (φ : singularCochain X A (n + 1)) :
    reversal (n + 1) φ - φ =
      singularCoboundary R X A n (reversalHomotopy n φ) +
        reversalHomotopy (n + 1) (singularCoboundary R X A (n + 1) φ) := by
  funext s
  have hG : ∀ f g : ℕ → ℕ, (∀ k ≤ n + 1, f k = g k) →
      φ (pull (n + 1) f s) = φ (pull (n + 1) g s) := fun f g h => by rw [pull_congr h]
  have key := sum_fold_skip n (fun f => φ (pull (n + 1) f s)) hG
  have hid : pull (n + 1) id s = s := pull_of_forall_eq (fun k _ => rfl) s
  rw [hid] at key
  have h1 : singularCoboundary R X A n (reversalHomotopy n φ) s =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 2),
        ((-1) ^ (i + j) * revSign (n - i)) • φ (pull (n + 1) (skip j ∘ fold n i) s) := by
    rw [singularCoboundary_apply_eq_sum, Finset.sum_comm]
    have : ∀ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        reversalHomotopy n φ ((TopCat.toSSet.obj (TopCat.of X)).δ j s) =
        ∑ i ∈ Finset.range (n + 1),
          ((-1) ^ (i + (j : ℕ)) * revSign (n - i)) • φ (pull (n + 1) (skip j ∘ fold n i) s) := by
      intro j
      rw [reversalHomotopy, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [δ_eq_pull, pull_pull (fun k hk => by simp only [fold]; split_ifs <;> omega), smul_smul]
      congr 1
      rw [pow_add]
      ring
    rw [Finset.sum_congr rfl fun j _ => this j]
    exact Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range (n + 1),
      ((-1) ^ (i + j) * revSign (n - i)) • φ (pull (n + 1) (skip j ∘ fold n i) s)) (n + 2)
  have h2 : reversalHomotopy (n + 1) (singularCoboundary R X A (n + 1) φ) s =
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 3),
        ((-1) ^ (i + j) * revSign (n + 1 - i)) •
          φ (pull (n + 1) (fold (n + 1) i ∘ skip j) s) := by
    rw [reversalHomotopy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularCoboundary_apply_eq_sum, Finset.smul_sum]
    have : ∀ j : Fin (n + 3), ((-1) ^ i * revSign (n + 1 - i)) • ((-1 : ℤ) ^ (j : ℕ)) •
        φ ((TopCat.toSSet.obj (TopCat.of X)).δ j (pull (n + 1 + 1) (fold (n + 1) i) s)) =
        ((-1) ^ (i + (j : ℕ)) * revSign (n + 1 - i)) •
          φ (pull (n + 1) (fold (n + 1) i ∘ skip j) s) := by
      intro j
      have hj := j.isLt
      rw [δ_eq_pull, pull_pull (fun k hk => by simp only [skip]; split_ifs <;> omega), smul_smul]
      congr 1
      rw [pow_add]
      ring
    rw [Finset.sum_congr rfl fun j _ => this j]
    exact Fin.sum_univ_eq_sum_range (fun j => ((-1) ^ (i + j) * revSign (n + 1 - i)) •
      φ (pull (n + 1) (fold (n + 1) i ∘ skip j) s)) (n + 3)
  rw [Pi.add_apply, h1, h2, key]
  rfl

variable {R}

/-- A singular cocycle and its reversal differ by a coboundary. -/
theorem reversal_sub_mem_singularCoboundaries {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ singularCocyclesB R X A n) : reversal n φ - φ ∈ singularCoboundariesB R X A n := by
  cases n with
  | zero =>
    rw [reversal_zero, sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    rw [reversal_sub_eq R, mem_singularCocycles_iff.1 hφ, reversalHomotopy_zero, add_zero]
    exact mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩

/-- The reversal of a singular cocycle is a cocycle. -/
theorem reversal_mem_singularCocycles {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ singularCocyclesB R X A n) : reversal n φ ∈ singularCocyclesB R X A n := by
  have h := Submodule.add_mem _ hφ (mem_singularCocycles_of_mem_singularCoboundaries R X A n
    (reversal_sub_mem_singularCoboundaries hφ))
  rwa [add_sub_cancel] at h

end AlgebraicTopology
