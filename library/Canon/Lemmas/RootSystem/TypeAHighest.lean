/-
The highest root and the dual Coxeter number of the Cartan datum of type `A_n`, for every `n`.
-/
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.RootNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The highest root of type `A_n`

In type `A_n` the root lattice embeds in `ℤ^{n+1}` by `α_i ↦ e_i - e_{i+1}`, the roots are the
vectors `e_a - e_b` with `a ≠ b`, and a simple reflection exchanges two adjacent coordinates.
In root lattice coordinates `e_a - e_b` has the coefficient `[a ≤ k] - [b ≤ k]` on `α_k`
(`typeAPair`).  Hence every root has all its coefficients at most `1`, the sum of the simple
roots is a root, and it is the highest root (`typeA_highestRoot`); the dual Coxeter number of
type `A_n` is `n + 1` (`typeA_dualCoxeterNumber`).
-/

namespace QuantumGroup

namespace CartanDatum

/-- A sum over `Fin n` of a function that vanishes except at the index of value `m` is the value
there, or `0` when `m` is not an index. -/
theorem sum_fin_ite_val_eq (n m : ℕ) (f : ℕ → ℤ) :
    ∑ j : Fin n, (if (j : ℕ) = m then f j else 0) = if m < n then f m else 0 := by
  by_cases h : m < n
  · rw [if_pos h, Finset.sum_eq_single (⟨m, h⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      exact fun hbm => hb (Fin.ext hbm)
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    have := j.2
    omega

/-- A sum over `Fin n` of a function that vanishes except at the index `j` with `j + 1 = m` is
the value at `m - 1`, or `0` when there is no such index. -/
theorem sum_fin_ite_val_succ_eq (n m : ℕ) (f : ℕ → ℤ) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = m then f j else 0) =
      if 1 ≤ m ∧ m ≤ n then f (m - 1) else 0 := by
  rcases m with _ | m
  · simp
  · have h : ∀ j : Fin n, (if (j : ℕ) + 1 = m + 1 then f j else 0) =
        if (j : ℕ) = m then f j else 0 := by
      intro j
      simp only [Nat.add_right_cancel_iff]
    simp only [h, sum_fin_ite_val_eq, Nat.add_sub_cancel]
    by_cases hm : m < n
    · rw [if_pos hm, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg hm, if_neg (by omega)]

/-- The element of the root lattice of type `A_n` with the coefficient `[a ≤ k] - [b ≤ k]` on
the simple root `α_k`: for `a, b ≤ n` it is the vector `e_a - e_b` of `ℤ^{n+1}`, written in the
simple roots `α_k = e_k - e_{k+1}`. -/
def typeAPair (n a b : ℕ) : Fin n → ℤ :=
  fun k => (if a ≤ (k : ℕ) then 1 else 0) - (if b ≤ (k : ℕ) then 1 else 0)

/-- The exchange of the positions `i` and `i + 1`. -/
def typeASwap (i c : ℕ) : ℕ :=
  if c = i then i + 1 else if c = i + 1 then i else c

/-- The entries of the Cartan matrix of type `A_n`. -/
theorem typeA_cartan_apply (n : ℕ) (i j : Fin n) :
    (typeA n).cartan i j =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 :=
  rfl

/-- In type `A_n`, the pairing with the simple coroot `α_i^∨` of the element of the root lattice
with coefficients `[c ≤ k]`, for `c ≤ n`. -/
theorem typeA_sum_step {n c : ℕ} (hc : c ≤ n) (i : Fin n) :
    ∑ j : Fin n, (if c ≤ (j : ℕ) then (1 : ℤ) else 0) * (typeA n).cartan i j =
      2 * (if c ≤ (i : ℕ) then 1 else 0) - (if c ≤ (i : ℕ) + 1 then 1 else 0) -
        (if c + 1 ≤ (i : ℕ) then 1 else 0) + (if (i : ℕ) + 1 = n then 1 else 0) := by
  have hsummand : ∀ j : Fin n,
      (if c ≤ (j : ℕ) then (1 : ℤ) else 0) * (typeA n).cartan i j =
        2 * (if (j : ℕ) = (i : ℕ) then (fun m : ℕ => if c ≤ m then (1 : ℤ) else 0) j else 0) -
          (if (j : ℕ) = (i : ℕ) + 1 then (fun m : ℕ => if c ≤ m then (1 : ℤ) else 0) j else 0) -
          (if (j : ℕ) + 1 = (i : ℕ) then (fun m : ℕ => if c ≤ m then (1 : ℤ) else 0) j
            else 0) := by
    intro j
    rw [typeA_cartan_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  have h1 := sum_fin_ite_val_eq n i (fun m : ℕ => if c ≤ m then (1 : ℤ) else 0)
  have h2 := sum_fin_ite_val_eq n (i + 1) (fun m : ℕ => if c ≤ m then (1 : ℤ) else 0)
  have h3 := sum_fin_ite_val_succ_eq n i (fun m : ℕ => if c ≤ m then (1 : ℤ) else 0)
  rw [Finset.sum_congr rfl fun j _ => hsummand j, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3]
  have hi := i.2
  split_ifs <;> omega

/-- In type `A_n`, the pairing of `e_a - e_b` with the simple coroot `α_i^∨`. -/
theorem typeA_toWeight_typeAPair {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (i : Fin n) :
    (typeA n).toWeight (typeAPair n a b) i =
      (2 * (if a ≤ (i : ℕ) then 1 else 0) - (if a ≤ (i : ℕ) + 1 then 1 else 0) -
          (if a + 1 ≤ (i : ℕ) then 1 else 0)) -
        (2 * (if b ≤ (i : ℕ) then 1 else 0) - (if b ≤ (i : ℕ) + 1 then 1 else 0) -
          (if b + 1 ≤ (i : ℕ) then 1 else 0)) := by
  rw [toWeight_apply]
  simp only [typeAPair, sub_mul, Finset.sum_sub_distrib]
  rw [typeA_sum_step ha i, typeA_sum_step hb i]
  ring

/-- The indicator of `σ c ≤ k`, where `σ` exchanges the positions `i` and `i + 1`: it differs
from that of `c ≤ k` only for `k = i`. -/
theorem typeASwap_step (i k c : ℕ) :
    (if typeASwap i c ≤ k then (1 : ℤ) else 0) =
      (if c ≤ k then 1 else 0) -
        (if k = i then
          2 * (if c ≤ i then 1 else 0) - (if c ≤ i + 1 then 1 else 0) -
            (if c + 1 ≤ i then 1 else 0)
        else 0) := by
  unfold typeASwap
  split_ifs <;> omega

/-- In type `A_n` the reflection `r_i` of the root lattice exchanges the coordinates `i` and
`i + 1` of `ℤ^{n+1}`: it sends `e_a - e_b` to `e_{σ a} - e_{σ b}`, where `σ` exchanges `i` and
`i + 1`. -/
theorem typeA_rootReflection_typeAPair {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (i : Fin n) :
    (typeA n).rootReflection i (typeAPair n a b) =
      typeAPair n (typeASwap i a) (typeASwap i b) := by
  funext k
  rw [rootReflection, Pi.sub_apply, Pi.smul_apply, typeA_toWeight_typeAPair ha hb i,
    Pi.single_apply, smul_eq_mul]
  simp only [typeAPair]
  rw [typeASwap_step i k a, typeASwap_step i k b]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    ring
  · have hki' : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
    rw [if_neg hki, if_neg hki', if_neg hki']
    ring

/-- A position at most `n` is exchanged with a position at most `n`. -/
theorem typeASwap_le {n c : ℕ} (hc : c ≤ n) (i : Fin n) : typeASwap i c ≤ n := by
  have hi := i.2
  unfold typeASwap
  split_ifs <;> omega

/-- Every root of type `A_n` is a vector `e_a - e_b` with `a, b ≤ n`. -/
theorem typeA_exists_typeAPair_of_mem_roots {n : ℕ} {β : Fin n → ℤ}
    (hβ : β ∈ (typeA n).roots) : ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ β = typeAPair n a b := by
  refine (typeA n).roots_subset_of_stable
    (R := {β | ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ β = typeAPair n a b}) (fun i => ?_) ?_ hβ
  · refine ⟨i, i + 1, i.2.le, i.2, ?_⟩
    funext k
    rw [Pi.single_apply]
    simp only [typeAPair, Fin.ext_iff]
    split_ifs <;> omega
  · rintro i β ⟨a, b, ha, hb, rfl⟩
    exact ⟨typeASwap i a, typeASwap i b, typeASwap_le ha i, typeASwap_le hb i,
      typeA_rootReflection_typeAPair ha hb i⟩

/-- Every root of type `A_n` has all its coefficients on the simple roots at most `1`. -/
theorem typeA_le_one_of_mem_roots {n : ℕ} {β : Fin n → ℤ} (hβ : β ∈ (typeA n).roots) :
    β ≤ fun _ => 1 := by
  obtain ⟨a, b, -, -, rfl⟩ := typeA_exists_typeAPair_of_mem_roots hβ
  intro k
  simp only [typeAPair]
  split_ifs <;> omega

/-- In type `A_n` the sums `α_0 + ⋯ + α_{m-1}` of consecutive simple roots, `1 ≤ m ≤ n`, are
roots. -/
theorem typeAPair_zero_mem_roots {n : ℕ} (m : ℕ) (hmn : m + 1 ≤ n) :
    typeAPair n 0 (m + 1) ∈ (typeA n).roots := by
  induction m with
  | zero =>
    have h : typeAPair n 0 (0 + 1) = Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
      funext k
      rw [Pi.single_apply]
      simp only [typeAPair, Fin.ext_iff]
      split_ifs <;> omega
    rw [h]
    exact (typeA n).single_mem_roots _
  | succ m ih =>
    have hmem := (typeA n).rootReflection_mem_roots (⟨m + 1, by omega⟩ : Fin n)
      (ih (by omega))
    rw [typeA_rootReflection_typeAPair (by omega) (by omega)] at hmem
    have h0 : typeASwap (m + 1) 0 = 0 := by
      unfold typeASwap
      split_ifs <;> omega
    have h1 : typeASwap (m + 1) (m + 1) = m + 1 + 1 := by
      unfold typeASwap
      split_ifs <;> omega
    rw [show ((⟨m + 1, by omega⟩ : Fin n) : ℕ) = m + 1 from rfl, h0, h1] at hmem
    exact hmem

/-- In type `A_n` with `n ≥ 1` the sum of the simple roots is the greatest root. -/
theorem typeA_isGreatest_roots {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (typeA n).roots (fun _ => 1) := by
  refine ⟨?_, fun β hβ => typeA_le_one_of_mem_roots hβ⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := typeAPair_zero_mem_roots (n := m + 1) m le_rfl
  have h1 : typeAPair (m + 1) 0 (m + 1) = fun _ => 1 := by
    funext k
    have hk := k.2
    simp only [typeAPair]
    split_ifs <;> omega
  rwa [h1] at h

/-- The highest root of type `A_n` is the sum of the simple roots. -/
theorem typeA_highestRoot (n : ℕ) : (typeA n).highestRoot = fun _ => 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · exact highestRoot_eq_of_isGreatest _ (typeA_isGreatest_roots hn)

/-- The dual Coxeter number of type `A_n` is `n + 1`. -/
theorem typeA_dualCoxeterNumber (n : ℕ) : (typeA n).dualCoxeterNumber = n + 1 := by
  rw [dualCoxeterNumber, typeA_highestRoot]
  congr 1
  have hform : (typeA n).form (fun _ => 1) (typeA n).rho = n := by
    simp [form, rho, typeA, ofSymm]
  rw [corootPairing, hform]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨i, hi⟩ := (typeA n).exists_rootNorm_eq_of_mem_roots (typeA_isGreatest_roots hn).1
    have hd : (typeA n).d i = 1 := rfl
    rw [hi, hd]
    simp

end CartanDatum

end QuantumGroup
