import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumberCheck
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# A certificate of non-integrality in degree at most three

An integer polynomial of degree two or three whose leading coefficient is prime to `p` and that
has no root modulo `p` stays irreducible modulo `p`. If moreover some coefficient is no multiple
of the leading one, none of its roots is an algebraic integer.

## Main definitions

* `SmallIndexSubfactors.noRootModCheck p h`: the check of such a prime.

## Main results

* `SmallIndexSubfactors.not_isIntegral_of_noRootModCheck`.
-/

open Polynomial

namespace SmallIndexSubfactors

/-- The check that `h` has degree two or three, that the prime `p` does not divide its leading
coefficient and that it has no root modulo `p`. -/
def noRootModCheck (p : ℕ) (h : List ℤ) : Bool :=
  primeCheck p && decide (3 ≤ h.length) && decide (h.length ≤ 4) &&
    h.getD (h.length - 1) 0 % p != 0 && (List.range p).all (fun b => evalMod p b h % p != 0)

variable {p : ℕ} {h : List ℤ}

/-- A checked polynomial is irreducible modulo the prime, with the same degree. -/
theorem irreducible_map_of_noRootModCheck (hc : noRootModCheck p h = true) :
    ∃ hp : p.Prime, haveI : Fact p.Prime := ⟨hp⟩
      Irreducible ((coeffPoly h).map (algebraMap ℤ (ZMod p))) ∧
        ((coeffPoly h).map (algebraMap ℤ (ZMod p))).natDegree = h.length - 1 := by
  simp only [noRootModCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, ← Int.dvd_iff_emod_eq_zero,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  obtain ⟨⟨⟨⟨hpc, h3⟩, h4⟩, hlead⟩, hno⟩ := hc
  have hp := prime_of_primeCheck hpc
  have : Fact p.Prime := ⟨hp⟩
  have hdeg : ((coeffPoly h).map (algebraMap ℤ (ZMod p))).natDegree = h.length - 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_map_le.trans (natDegree_coeffPoly_le h)) (by
      rwa [coeff_map, coeff_coeffPoly, eq_intCast])
  refine ⟨hp, (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
    (Multiset.eq_zero_of_forall_notMem fun b hb => hno b.val (ZMod.val_lt _) ?_), hdeg⟩
  rw [intCast_evalMod, aeval_def, ← eval_map]
  simpa using (mem_roots'.1 hb).2

/-- If some coefficient of a checked polynomial is no multiple of the leading one then its roots
are no algebraic integers. -/
theorem not_isIntegral_of_noRootModCheck (hc : noRootModCheck p h = true)
    (hndvd : h.any (fun c => c % h.getD (h.length - 1) 0 != 0) = true) {x : ℂ}
    (hx : aeval x (coeffPoly h) = 0) : ¬ IsIntegral ℤ x := by
  intro hint
  obtain ⟨hp, hirr, hdeg⟩ := irreducible_map_of_noRootModCheck hc
  have : Fact p.Prime := ⟨hp⟩
  set φ := algebraMap ℤ (ZMod p)
  have hmon := minpoly.monic hint
  obtain ⟨c, hc'⟩ := minpoly.isIntegrallyClosed_dvd hint hx
  have hP0 := hirr.ne_zero
  rw [hc', Polynomial.map_mul] at hirr hdeg hP0
  have hpos : 0 < ((minpoly ℤ x).map φ).natDegree := by
    rw [hmon.natDegree_map]
    exact minpoly.natDegree_pos hint
  have hu : IsUnit (c.map φ) := (hirr.isUnit_or_isUnit rfl).resolve_left fun h1 => by
    rw [natDegree_eq_zero_of_isUnit h1] at hpos
    exact lt_irrefl 0 hpos
  rw [natDegree_mul (mul_ne_zero_iff.1 hP0).1 hu.ne_zero, natDegree_eq_zero_of_isUnit hu,
    add_zero, hmon.natDegree_map] at hdeg
  have hc0 : c ≠ 0 := fun e => hP0 (by rw [e, Polynomial.map_zero, mul_zero])
  have hcdeg : c.natDegree = 0 := by
    have := natDegree_coeffPoly_le h
    rw [hc', natDegree_mul hmon.ne_zero hc0] at this
    omega
  have hlead : h.getD (h.length - 1) 0 = c.coeff 0 := by
    rw [← coeff_coeffPoly, hc', ← hdeg, eq_C_of_natDegree_eq_zero hcdeg, coeff_mul_C,
      hmon.coeff_natDegree, one_mul, coeff_C_zero]
  obtain ⟨a, ha, hna⟩ := List.any_eq_true.1 hndvd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  rw [bne_iff_ne, ← List.getD_eq_getElem _ 0 hj, ← coeff_coeffPoly, hlead] at hna
  refine hna (Int.emod_eq_zero_of_dvd ⟨(minpoly ℤ x).coeff j, ?_⟩)
  rw [hc', eq_C_of_natDegree_eq_zero hcdeg, coeff_mul_C, coeff_C_zero, mul_comm]

end SmallIndexSubfactors
