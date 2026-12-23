import Canon.Lemmas.SymmetricFunction.MonotoneWords
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The complete functions of the variables of a polynomial ring

* `JacobiTrudi.completeHom_X_eq_hsymm`: they are the complete homogeneous symmetric polynomials.
-/

open Finset MvPolynomial

namespace JacobiTrudi

/-- The coefficients of the product of the geometric series of the variables are the complete
homogeneous symmetric polynomials. -/
theorem completeHom_X_eq_hsymm (C : Type*) [CommRing C] {n : ℕ} (k : ℕ) :
    completeHom (X : Fin n → MvPolynomial (Fin n) C) k = hsymm (Fin n) C k := by
  classical
  rw [completeHom_eq_sum_monotone, hsymm]
  refine Finset.sum_bij (fun f _ => (⟨(List.ofFn f : Multiset (Fin n)), by simp⟩ : Sym (Fin n) k))
    (fun _ _ => mem_univ _) (fun f hf g hg h => ?_) (fun s _ => ?_) fun f _ => ?_
  · exact List.ofFn_injective ((Multiset.coe_eq_coe.1 (congrArg Subtype.val h)).eq_of_pairwise'
      (mem_filter.1 hf).2.sortedLE_ofFn.pairwise (mem_filter.1 hg).2.sortedLE_ofFn.pairwise)
  · have key : ∀ l : List (Fin n), l.length = k → ∃ f : Fin k → Fin n, List.ofFn f = l := by
      rintro l rfl
      exact ⟨l.get, List.ofFn_get l⟩
    obtain ⟨f, hf⟩ := key (s.1.sort (· ≤ ·)) (by simp)
    refine ⟨f, mem_filter.2 ⟨mem_univ _, List.sortedLE_ofFn_iff.1 ?_⟩, Subtype.ext ?_⟩
    · rw [hf]
      exact (s.1.pairwise_sort (· ≤ ·)).sortedLE
    · rw [← s.1.sort_eq (· ≤ ·), ← hf]
  · simp [List.prod_ofFn]

end JacobiTrudi
