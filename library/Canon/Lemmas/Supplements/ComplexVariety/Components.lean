/-
The irreducible components of an affine chart.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularChart

/-!
# The irreducible components of an affine chart

Let `f` be coordinates on a set `U`.  The minimal primes over the ideal of the polynomials that
vanish on `U` are the ideals of the irreducible components of `U`.

## Main definitions

* `Supplements.vanishing f A`: the polynomials in the coordinates `f` that vanish on `A`.
* `Supplements.component f U P`: the points of `U` at which the polynomials of the ideal `P`
  vanish.

## Main results

* `Supplements.exists_mem_component`: the components cover `U`.
* `Supplements.mem_of_forall_component`: the ideal of a component is the minimal prime.
* `Supplements.exists_component_subset`: in a finite cover by closed sets, every component lies in
  one of them.
-/

open MvPolynomial Set

namespace Supplements

variable {M : Type} {n : ℕ} (f : M → Fin n → ℂ)

/-- The polynomials in the coordinates `f` that vanish on the set `A`. -/
def vanishing (A : Set M) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {P | ∀ y ∈ A, eval (f y) P = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hP hQ y hy := by rw [map_add, hP y hy, hQ y hy, add_zero]
  smul_mem' P Q hQ y hy := by rw [smul_eq_mul, map_mul, hQ y hy, mul_zero]

/-- The points of `U` at which the polynomials of the ideal `P` in the coordinates `f` vanish. -/
def component (U : Set M) (P : Ideal (MvPolynomial (Fin n) ℂ)) : Set M :=
  {y ∈ U | ∀ Q ∈ P, eval (f y) Q = 0}

variable {f} {U : Set M}

/-- The components cover `U`. -/
theorem exists_mem_component {y : M} (hy : y ∈ U) :
    ∃ P ∈ (vanishing f U).minimalPrimes, y ∈ component f U P := by
  have := RingHom.ker_isPrime (eval (f y))
  obtain ⟨P, hP, h⟩ := Ideal.exists_minimalPrimes_le
    (show vanishing f U ≤ RingHom.ker (eval (f y)) from fun Q hQ => hQ y hy)
  exact ⟨P, hP, hy, fun Q hQ => h hQ⟩

/-- A polynomial in the ideals of the other components that is not in the ideal of one of them. -/
theorem exists_mem_minimalPrimes {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hP : P ∈ (vanishing f U).minimalPrimes) :
    ∃ G ∉ P, ∀ Q ∈ (vanishing f U).minimalPrimes, Q ≠ P → G ∈ Q := by
  have hfin := (vanishing f U).finite_minimalPrimes_of_isNoetherianRing
  have := hP.1.1
  obtain ⟨G, hG, hGP⟩ : ∃ G ∈ (hfin.toFinset.erase P).inf id, G ∉ P := by
    refine SetLike.not_le_iff_exists.1 fun h => ?_
    obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' this).1 h
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.1 (le_antisymm hQP (hP.2 hQ.2.1 hQP))
  exact ⟨G, hGP, fun Q hQ hQP => Finset.inf_le (f := id)
    (Finset.mem_erase.2 ⟨hQP, hfin.mem_toFinset.2 hQ⟩) hG⟩

/-- A polynomial that vanishes on a component lies in its ideal. -/
theorem mem_of_forall_component {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hP : P ∈ (vanishing f U).minimalPrimes) {H : MvPolynomial (Fin n) ℂ}
    (hH : ∀ y ∈ component f U P, eval (f y) H = 0) : H ∈ P := by
  obtain ⟨G, hGP, hG⟩ := exists_mem_minimalPrimes hP
  refine (hP.1.1.mem_or_mem (hP.1.2 (show H * G ∈ vanishing f U from fun y hy => ?_))).resolve_right
    hGP
  obtain ⟨Q, hQ, hyQ⟩ := exists_mem_component (f := f) hy
  rw [map_mul]
  by_cases hQP : Q = P
  · rw [hH y (hQP ▸ hyQ), zero_mul]
  · rw [hyQ.2 G (hG Q hQ hQP), mul_zero]

/-- In a finite cover of `U` by closed sets every component lies in one of them. -/
theorem exists_component_subset {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (hP : P ∈ (vanishing f U).minimalPrimes) {C : Set (Set M)} (hC : C.Finite) (hU : U ⊆ ⋃₀ C)
    (h : ∀ A ∈ C, ∀ y ∈ U, (∀ Q ∈ vanishing f (U ∩ A), eval (f y) Q = 0) → y ∈ A) :
    ∃ A ∈ C, component f U P ⊆ A := by
  have := hP.1.1
  obtain ⟨A, hA, hAP⟩ : ∃ A ∈ hC.toFinset, vanishing f (U ∩ A) ≤ P := by
    refine (Ideal.IsPrime.inf_le' this).1 (le_trans (fun Q hQ => ?_) hP.1.2)
    intro y hy
    obtain ⟨A, hA, hyA⟩ := hU hy
    exact Finset.inf_le (f := fun A => vanishing f (U ∩ A)) (hC.mem_toFinset.2 hA) hQ y ⟨hy, hyA⟩
  rw [hC.mem_toFinset] at hA
  exact ⟨A, hA, fun y hy => h A hA y hy.1 fun Q hQ => hy.2 Q (hAP hQ)⟩

end Supplements
