/-
Complete homogeneous polynomials in two elements are values of the symmetric ones.
-/
import Canon.Soergel.CompleteHomogeneous
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Complete homogeneous polynomials in two elements

* `Soergel.hTwo_succ_eq_aeval`: `hTwo (k + 1) x y` is the value at `x` and `y` of the complete
  homogeneous symmetric polynomial of degree `k` in two variables.
-/

open MvPolynomial

namespace Soergel

/-- **The complete homogeneous polynomial in two elements** is the value of the complete homogeneous
symmetric polynomial in two variables, whose degree is one less than the index. -/
theorem hTwo_succ_eq_aeval {A : Type*} [CommRing A] (k : ℕ) (x y : A) :
    hTwo (k + 1) x y = aeval ![x, y] (hsymm (Fin 2) ℤ k) := by
  have hprod : ∀ s : Multiset (Fin 2), (s.map ![x, y]).prod = x ^ s.count 0 * y ^ s.count 1 :=
    fun s => by
      rw [Finset.prod_multiset_map_count, Finset.prod_subset (Finset.subset_univ _) fun a _ ha => by
        rw [Multiset.count_eq_zero.2 (by simpa using ha), pow_zero], Fin.prod_univ_two]
      rfl
  rw [hTwo, add_tsub_cancel_right, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    x ^ i * y ^ j, hsymm, map_sum]
  refine Finset.sum_bij' (fun p hp => (⟨.replicate p.1 0 + .replicate p.2 1, by
      simpa using Finset.mem_antidiagonal.1 hp⟩ : Sym (Fin 2) k))
    (fun s _ => (s.1.count 0, s.1.count 1)) (fun _ _ => Finset.mem_univ _) (fun s _ => ?_)
    (fun p _ => ?_) (fun s _ => ?_) fun p hp => ?_
  · have := Multiset.sum_count_eq_card (s := Finset.univ) (m := s.1) fun a _ => Finset.mem_univ a
    rw [Fin.sum_univ_two, s.2] at this
    exact Finset.mem_antidiagonal.2 this
  · simp [Multiset.count_replicate]
  · refine Subtype.ext (Multiset.ext' fun a => ?_)
    fin_cases a <;> simp [Multiset.count_replicate]
  · rw [map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, aeval_X, hprod]
    simp [Multiset.count_replicate]

end Soergel
