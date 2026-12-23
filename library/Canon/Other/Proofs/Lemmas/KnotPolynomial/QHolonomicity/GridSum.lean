import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridWeight
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# The weight of a grid as a sum over paths

The weight of a grid of crossings is the sum over the letters along each parallel, from its start
to its end, of the products of the weights of the crossings.
-/

namespace Canon.QHolonomicity

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The order in which a parallel of the upper (`true`) or lower bundle meets the other bundle. -/
def gridOrder (pos upper : Bool) {k : ℕ} : Equiv.Perm (Fin k) :=
  if pos = upper then Equiv.refl _ else Fin.revPerm

/-- The product of the weights of the crossings of a grid at given letters along the parallels. -/
def pathProduct (pos : Bool) {m n : ℕ} (P : Fin m → Fin (n + 1) → Bool)
    (Q : Fin n → Fin (m + 1) → Bool) : R :=
  ∏ a, ∏ b, crossingWeight A pos (P b (gridOrder pos true a).castSucc)
    (Q a (gridOrder pos false b).castSucc) (P b (gridOrder pos true a).succ)
    (Q a (gridOrder pos false b).succ)

theorem ite_mul_zero_both {P Q : Prop} [Decidable P] [Decidable Q] (x y : R) :
    (if P then x else 0) * (if Q then y else 0) = if P ∧ Q then x * y else 0 := by
  split_ifs <;> simp_all

theorem snoc_succ_castSucc {n : ℕ} {α : Type*} (p : Fin (n + 1) → α) (x : α) (i : Fin n) :
    Fin.snoc (α := fun _ => α) p x i.castSucc.succ = p i.succ := by
  rw [Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The weight of one upper parallel as a sum over its letters. -/
theorem rowWeight_eq_sum (pos : Bool) : ∀ {n : ℕ} (u : Bool) (l : Fin n → Bool) (u' : Bool)
    (l' : Fin n → Bool), rowWeight A pos u l u' l' =
      ∑ P : Fin (n + 1) → Bool, if P 0 = u ∧ P (Fin.last n) = u' then
        ∏ a, crossingWeight A pos (P (gridOrder pos true a).castSucc) (l a)
          (P (gridOrder pos true a).succ) (l' a) else 0
  | 0, u, l, u', l' => by
    rw [rowWeight, Finset.sum_eq_single fun _ => u]
    · simp [eq_comm]
    · intro P _ hP
      rw [if_neg]
      rintro ⟨h, -⟩
      exact hP (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
    · simp
  | n + 1, u, l, u', l' => by
    cases pos
    · rw [rowWeight, if_neg Bool.false_ne_true,
        ← Equiv.sum_comp (Fin.snocEquiv fun _ => Bool), Fintype.sum_prod_type]
      simp only [rowWeight_eq_sum false, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [ite_and, gridOrder, Fin.prod_univ_succ, Fin.rev_succ, Fin.succ_last,
        snoc_succ_castSucc, Fin.tail, mul_comm]
    · rw [rowWeight, if_pos rfl, ← Equiv.sum_comp (Fin.consEquiv fun _ => Bool),
        Fintype.sum_prod_type]
      simp only [rowWeight_eq_sum true, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [ite_and, gridOrder, Fin.prod_univ_succ, ← Fin.succ_last, Fin.tail]

/-- The weight of a grid as a sum over the letters along its parallels. -/
theorem gridWeight_eq_sum (pos : Bool) : ∀ {m n : ℕ} (u : Fin m → Bool) (l : Fin n → Bool)
    (u' : Fin m → Bool) (l' : Fin n → Bool), gridWeight A pos u l u' l' =
      ∑ P : Fin m → Fin (n + 1) → Bool, ∑ Q : Fin n → Fin (m + 1) → Bool,
        if (∀ b, P b 0 = u b ∧ P b (Fin.last n) = u' b) ∧
            ∀ a, Q a 0 = l a ∧ Q a (Fin.last m) = l' a then pathProduct A pos P Q else 0
  | 0, n, u, l, u', l' => by
    rw [gridWeight, Fintype.sum_unique, Finset.sum_eq_single fun a _ => l a]
    · simp [pathProduct, funext_iff, eq_comm]
    · intro Q _ hQ
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hQ (funext fun a => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact (h a).1)
    · simp
  | m + 1, n, u, l, u', l' => by
    cases pos
    · rw [gridWeight, if_neg Bool.false_ne_true,
        ← Equiv.sum_comp (Fin.consEquiv fun _ => Fin (n + 1) → Bool), Fintype.sum_prod_type]
      simp only [rowWeight_eq_sum, gridWeight_eq_sum false]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp ((Equiv.arrowProdEquivProdArrow
        (Fin n) (fun _ => Bool) (fun _ => Fin (m + 1) → Bool)).symm.trans
          (Equiv.piCongrRight fun _ => Fin.consEquiv fun _ => Bool)), Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]; enter [2, P]; rw [Finset.sum_comm]
      conv_rhs =>
        rw [Finset.sum_comm]; enter [2, P]; enter [2, p0]; rw [Finset.sum_comm]
      conv_rhs => enter [2, P]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Finset.sum_eq_single fun a => Q a 0, Finset.sum_eq_single l]
      · refine (ite_mul_zero_both _ _).trans (if_congr ?_ ?_ rfl)
        · simp [Fin.forall_fin_succ, Fin.tail, ← Fin.succ_last]
          tauto
        · simp [pathProduct, gridOrder, Fin.prod_univ_succ, Finset.prod_mul_distrib]
      · intro y _ hy
        exact if_neg fun h => hy (funext fun a => by simpa using (h.2 a).1)
      · simp
      · intro k _ hk
        by_cases h : ∀ a, Q a 0 = k a
        · exact absurd (funext fun a => (h a).symm) hk
        · push Not at h
          obtain ⟨a, ha⟩ := h
          simp [show ¬ ∀ a, Q a 0 = k a ∧ Q a (Fin.last m) = l' a from fun h' => ha (h' a).1]
      · simp
    · rw [gridWeight, if_pos rfl,
        ← Equiv.sum_comp (Fin.consEquiv fun _ => Fin (n + 1) → Bool), Fintype.sum_prod_type]
      simp only [rowWeight_eq_sum, gridWeight_eq_sum true]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp ((Equiv.arrowProdEquivProdArrow
        (Fin n) (fun _ => Bool) (fun _ => Fin (m + 1) → Bool)).symm.trans
          (Equiv.piCongrRight fun _ => Fin.snocEquiv fun _ => Bool)), Fintype.sum_prod_type]
      conv_lhs =>
        rw [Finset.sum_comm]; enter [2, p0]; rw [Finset.sum_comm]; enter [2, P]
        rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]; enter [2, P]; rw [Finset.sum_comm]
      conv_rhs =>
        rw [Finset.sum_comm]; enter [2, P]; enter [2, p0]; rw [Finset.sum_comm]
      conv_rhs => enter [2, P]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
      refine Finset.sum_congr rfl fun p0 _ => ?_
      rw [Finset.sum_eq_single fun a => Q a (Fin.last m), Finset.sum_eq_single l']
      · refine (ite_mul_zero_both _ _).trans (if_congr ?_ ?_ rfl)
        · simp [Fin.forall_fin_succ, Fin.tail]
          tauto
        · simp [pathProduct, gridOrder, Fin.prod_univ_succ, Finset.prod_mul_distrib,
            Fin.rev_succ, snoc_succ_castSucc]
          ring
      · intro y _ hy
        exact if_neg fun h => hy (funext fun a => by simpa using (h.2 a).2)
      · simp
      · intro k _ hk
        by_cases h : ∀ a, Q a (Fin.last m) = k a
        · exact absurd (funext fun a => (h a).symm) hk
        · push Not at h
          obtain ⟨a, ha⟩ := h
          simp [show ¬ ∀ a, Q a 0 = l a ∧ Q a (Fin.last m) = k a from fun h' => ha (h' a).2]
      · simp

end Canon.QHolonomicity
