import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RepresentationTheory.Invariants

/-!
# Inserting a letter into words

Let `V n` and `W n` be representations of the symmetric groups, such as the maps from the tensor
powers of a vector space to two spaces, with maps `i : V n → W (n + 1)`, which insert a fixed letter
in the first place, and `c`, which remove it.  For the tensor powers of a vector space with a vector
`v` and a linear form that is `1` on `v` these are `x ↦ v ⊗ x` and the contraction of the first
factor.  On the invariants of the natural action, or of its twist by the sign, `c` and the sum of
the insertions in all places satisfy the relation of the multiplication by a variable and the
derivation in its direction.  So `c` maps the invariants of the natural action onto invariants.

## Main definitions

* `insertions`: the sum of the insertions in all places.

## Main results

* `contract_insertions_add`: how the first letter of a sum of insertions is removed.
* `exists_contract_eq`: every invariant is the contraction of an invariant.
-/

open Equiv Representation

namespace SatakeTheory.CoarseFunctor

section Insertions

variable {k : Type*} [Field k] {V W : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module k (W n)]
  {π : ∀ n, Representation k (Perm (Fin n)) (V n)} (ρ : ∀ n, Representation k (Perm (Fin n)) (W n))
  (i : ∀ n, V n →ₗ[k] W (n + 1))

/-- The sum of the insertions of a letter in all places. -/
def insertions (n : ℕ) : V n →ₗ[k] W (n + 1) :=
  ∑ p, ρ (n + 1) (swap 0 p) ∘ₗ i n

theorem insertions_apply (n : ℕ) (x : V n) :
    insertions ρ i n x = ∑ p, ρ (n + 1) (swap 0 p) (i n x) := by
  simp [insertions]

variable {ρ i} (hi : ∀ n σ x, i n (π n σ x) = ρ (n + 1) (Perm.decomposeFin.symm (0, σ)) (i n x))

include hi in
/-- The sum of the permutations of a word with a new letter. -/
theorem insertions_sum (n : ℕ) (x : V n) :
    insertions ρ i n (∑ σ, π n σ x) = ∑ σ, ρ (n + 1) σ (i n x) := by
  have h (p : Fin (n + 1)) (σ : Perm (Fin n)) :
      ρ (n + 1) (Perm.decomposeFin.symm (p, σ)) (i n x) =
        ρ (n + 1) (swap 0 p) (i n (π n σ x)) := by
    have h2 : Perm.decomposeFin.symm (p, σ) = swap 0 p * Perm.decomposeFin.symm (0, σ) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [h2, map_mul, Module.End.mul_apply, ← hi]
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, map_sum]
  simp [h, insertions_apply]

include hi in
theorem insertions_mem_invariants [CharZero k] {n : ℕ} {x : V n} (hx : x ∈ (π n).invariants) :
    insertions ρ i n x ∈ (ρ (n + 1)).invariants := fun τ => by
  have h : ρ (n + 1) τ (∑ σ, ρ (n + 1) σ (i n x)) = ∑ σ, ρ (n + 1) σ (i n x) := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by simp
  have hn : ((n.factorial : ℕ) : k) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← insertions_sum hi] at h
  simpa [hx _, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul k, hn] using h

variable {c : ∀ n, W (n + 1) →ₗ[k] W n}
  (hc : ∀ n σ x, c n (ρ (n + 1) (Perm.decomposeFin.symm (0, σ)) x) = ρ n σ (c n x))

include hi hc in
/-- **Removing the first letter** of a sum of insertions. -/
theorem contract_insertions_add {c' : ∀ n, V (n + 1) →ₗ[k] V n} {s : k}
    (hs : ∀ n x, c (n + 1) (ρ (n + 2) (swap 0 1) (i (n + 1) x)) = s • i n (c' n x)) {n : ℕ}
    {x : V (n + 1)} (hx : x ∈ (π (n + 1)).invariants) : c (n + 1) (insertions ρ i (n + 1) x) =
      c (n + 1) (i (n + 1) x) + s • insertions ρ i n (c' n x) := by
  have h (q : Fin (n + 1)) : c (n + 1) (ρ (n + 2) (swap 0 q.succ) (i (n + 1) x)) =
      s • ρ (n + 1) (swap 0 q) (i n (c' n x)) := by
    have h2 : Perm.decomposeFin.symm (0, swap 0 q) * Perm.decomposeFin.symm (0, swap 0 q) = 1 := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    have he : swap 0 q.succ = Perm.decomposeFin.symm (0, swap 0 q) * swap 0 1 *
        Perm.decomposeFin.symm (0, swap 0 q) := by
      rw [mul_swap_eq_swap_mul, mul_assoc, h2, mul_one]
      simp
    rw [he, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← hi, hx, hc, hs,
      map_smul]
  rw [insertions_apply, map_sum, Fin.sum_univ_succ, insertions_apply, Finset.smul_sum, swap_self,
    ← Perm.one_def, map_one, Module.End.one_apply]
  simp [h]

end Insertions

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
  {ρ : ∀ n, Representation k (Perm (Fin n)) (V n)} {i : ∀ n, V n →ₗ[k] V (n + 1)}
  {c : ∀ n, V (n + 1) →ₗ[k] V n}
  (hi : ∀ n σ x, i n (ρ n σ x) = ρ (n + 1) (Perm.decomposeFin.symm (0, σ)) (i n x))
  (hc : ∀ n σ x, c n (ρ (n + 1) (Perm.decomposeFin.symm (0, σ)) x) = ρ n σ (c n x))
  (hci : ∀ n x, c n (i n x) = x) {s : k}
  (hs : ∀ n x, c (n + 1) (ρ (n + 2) (swap 0 1) (i (n + 1) x)) = s • i n (c n x))

include hc in
theorem contract_mem_invariants {n : ℕ} {x : V (n + 1)} (hx : x ∈ (ρ (n + 1)).invariants) :
    c n x ∈ (ρ n).invariants := fun σ => by
  rw [← hc, hx]

include hci in
theorem contract_insertions_zero (x : V 0) : c 0 (insertions ρ i 0 x) = x := by
  simp [insertions_apply, ← Perm.one_def, hci]

include hi hc hci hs in
/-- Removing the first letter of a sum of insertions, if this undoes one insertion. -/
theorem contract_insertions {n : ℕ} {x : V (n + 1)} (hx : x ∈ (ρ (n + 1)).invariants) :
    c (n + 1) (insertions ρ i (n + 1) x) = x + s • insertions ρ i n (c n x) := by
  rw [contract_insertions_add hi hc hs hx, hci]

include hi hc hci hs in
/-- **Every invariant is a contraction** of an invariant for the natural action. -/
theorem exists_contract_eq [CharZero k] (h1 : s = 1) {n : ℕ} {x : V n}
    (hx : x ∈ (ρ n).invariants) : ∃ y ∈ (ρ (n + 1)).invariants, c n y = x := by
  subst h1
  let T (n : ℕ) : V n →ₗ[k] V n := match n with
    | 0 => 0
    | n + 1 => insertions ρ i n ∘ₗ c n
  have hT (n : ℕ) {x : V n} (hx : x ∈ (ρ n).invariants) : c n (insertions ρ i n x) = x + T n x := by
    cases n with
    | zero => exact (contract_insertions_zero hci x).trans (add_zero x).symm
    | succ n => exact (contract_insertions hi hc hci hs hx).trans (by rw [one_smul]; rfl)
  have hk (a : ℕ) : (a + 1 : k) ≠ 0 := by exact_mod_cast a.succ_ne_zero
  have key (n : ℕ) : ∀ (a : ℕ) (x : V n), x ∈ (ρ n).invariants →
      ∃ y ∈ (ρ n).invariants, (a + 1 : k) • y + T n y = x := by
    induction n with
    | zero =>
      exact fun a x hx => ⟨(a + 1 : k)⁻¹ • x, Submodule.smul_mem _ _ hx, by simp [T, hk]⟩
    | succ n ih =>
      intro a x hx
      obtain ⟨w, hw, h⟩ := ih (a + 1) (c n x) (contract_mem_invariants hc hx)
      refine ⟨(a + 1 : k)⁻¹ • (x - insertions ρ i n w), Submodule.smul_mem _ _
        (sub_mem hx (insertions_mem_invariants hi hw)), ?_⟩
      have h2 : c n ((a + 1 : k)⁻¹ • (x - insertions ρ i n w)) = w := by
        rw [map_smul, map_sub, ← h, hT n hw]
        push_cast
        rw [add_smul _ (1 : k), one_smul, add_assoc, add_sub_cancel_right, inv_smul_smul₀ (hk a)]
      change _ + insertions ρ i n (c n _) = x
      rw [h2, smul_inv_smul₀ (hk a), sub_add_cancel]
  obtain ⟨y, hy, h⟩ := key n 0 x hx
  exact ⟨insertions ρ i n y, insertions_mem_invariants hi hy, by rw [hT n hy, ← h]; simp⟩

end SatakeTheory.CoarseFunctor
