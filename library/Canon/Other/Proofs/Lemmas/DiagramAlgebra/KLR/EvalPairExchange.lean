import Canon.Other.Proofs.DiagramAlgebra.KLR.Basic

/-!
# Exchanging the arguments of two-variable polynomials in an algebra

The value of a polynomial at commuting elements is that of the swapped polynomial at the swapped
elements. A divided difference is symmetric in commuting outer elements.
-/

noncomputable section

namespace Canon.KLR

variable {k : Type*} [CommRing k] {A : Type*} [Semiring A] [Algebra k A] {a b : A}

/-- The value of the swapped polynomial at the swapped commuting elements. -/
lemma evalPair_rename_swap (p : MvPolynomial (Fin 2) k) (h : Commute a b) :
    evalPair (MvPolynomial.rename (Equiv.swap 0 1) p) a b = evalPair p b a := by
  classical
  unfold evalPair
  rw [MvPolynomial.support_rename_of_injective (Equiv.injective _),
    Finset.sum_image fun m _ n _ hmn => Finsupp.mapDomain_injective (Equiv.injective _) hmn]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _),
    Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
  simp [(h.pow_pow _ _).eq]

/-- A divided difference at commuting outer elements, read backwards. -/
lemma dividedDiff_comm (p : MvPolynomial (Fin 2) k) {c : A} (h : Commute a c) :
    dividedDiff p c b a = dividedDiff p a b c := by
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [(h.symm.pow_pow _ _).eq, Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.1 hn))]

end Canon.KLR

end
