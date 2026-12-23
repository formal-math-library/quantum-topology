import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.CoeffLists
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# A certificate of irreducibility in degree at most three

A monic integer polynomial of degree two or three that has no root modulo a prime is irreducible
modulo it, hence over `ℤ`; one of degree one always is. The finitely many moduli of finished
graphs that are cyclotomic have minimal polynomials of these degrees.

## Main definitions

* `SmallIndexSubfactors.irreducibleCheck f p`: the check of a certificate `p` for the list `f`.

## Main results

* `SmallIndexSubfactors.irreducible_coeffPoly_of_irreducibleCheck`.
-/

open Polynomial

namespace SmallIndexSubfactors

/-- The check of a certificate `p` for `f`: `f` is monic of degree one, or of degree two or three
without a root modulo the prime `p`. -/
def irreducibleCheck (f : List ℤ) (p : ℕ) : Bool :=
  f.getLast? == some 1 && (f.length == 2 ||
    decide (3 ≤ f.length) && decide (f.length ≤ 4) && primeCheck p &&
      (List.range p).all fun b => evalMod p b f % p != 0)

/-- **A checked certificate gives irreducibility.** -/
theorem irreducible_coeffPoly_of_irreducibleCheck {f : List ℤ} {p : ℕ}
    (h : irreducibleCheck f p = true) : Irreducible (coeffPoly f) := by
  simp only [irreducibleCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, bne_iff_ne, beq_iff_eq, ne_eq,
    ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨hlast, h⟩ := h
  obtain ⟨hmon, hdeg⟩ := monic_coeffPoly f hlast
  rcases h with h1 | ⟨⟨⟨h3, h4⟩, hp⟩, hno⟩
  · exact hmon.irreducible_of_degree_eq_one
      (by rw [degree_eq_natDegree hmon.ne_zero, show (coeffPoly f).natDegree = 1 by omega]; rfl)
  · have : Fact p.Prime := ⟨prime_of_primeCheck hp⟩
    refine Polynomial.Monic.irreducible_of_irreducible_map (algebraMap ℤ (ZMod p)) _ hmon ?_
    have hd : ((coeffPoly f).map (algebraMap ℤ (ZMod p))).natDegree = f.length - 1 := by
      rw [hmon.natDegree_map]
      omega
    refine ((hmon.map _).irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
      (Multiset.eq_zero_of_forall_notMem fun b hb => hno b.val (ZMod.val_lt b) ?_)
    rw [intCast_evalMod, aeval_def, ← eval_map]
    simpa using isRoot_of_mem_roots hb

end SmallIndexSubfactors
