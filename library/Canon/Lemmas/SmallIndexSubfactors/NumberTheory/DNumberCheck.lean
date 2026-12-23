import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.CoeffLists
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumberTest

/-!
# A certificate that a value is not a d-number

Let `α` be a root of the monic polynomial `f` and let `D * x = g(α)`, all polynomials given by
lists of integer coefficients, the constant one first. A certificate is a monic list `h`, a
quotient `q` showing that `f` divides the scaled composition `D ^ n * h(g / D)`, so that
`h(x) = 0`, and an index `k` at which `h` fails the coefficient test for d-numbers. It is checked
by a function with values in `Bool`; if `h` is irreducible then some quotient of `x` by a
conjugate is not an algebraic integer.

## Main definitions

* `SmallIndexSubfactors.scaledRootCheck f g D h q`: the check that `h` vanishes at `g(α) / D`.
* `SmallIndexSubfactors.dNumberFailCheck f g D h q k`: the check of a certificate.

## Main results

* `SmallIndexSubfactors.aeval_eq_zero_of_scaledRootCheck`.
* `SmallIndexSubfactors.false_of_dNumberFailCheck`.
-/

open Polynomial

namespace SmallIndexSubfactors

/-- The list with the entry `m` places before the last one multiplied by `D ^ m`. -/
def scaleCoeffs (D : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => c * D ^ l.length :: scaleCoeffs D l

/-- The check that `D ^ n * h(g / D) = f * q`, where `n + 1` is the length of `h`. -/
def scaledRootCheck (f g : List ℤ) (D : ℤ) (h q : List ℤ) : Bool :=
  D != 0 &&
    (addCoeffs (compCoeffs (scaleCoeffs D h) g) ((mulCoeffs f q).map Neg.neg)).all (· == 0)

/-- The check of a certificate `h`, `q`, `k` for `x = g(α) / D` and `f(α) = 0`: `h` is monic with
a non-zero constant term, vanishes at `x`, and `h₀ ^ (n - k)` does not divide `hₖ ^ n`, where
`n` is the degree of `h`. -/
def dNumberFailCheck (f g : List ℤ) (D : ℤ) (h q : List ℤ) (k : ℕ) : Bool :=
  h.getLast? == some 1 && scaledRootCheck f g D h q && h.getD 0 0 != 0 && decide (k < h.length) &&
    h.getD k 0 ^ (h.length - 1) % h.getD 0 0 ^ (h.length - 1 - k) != 0

/-- The value of a scaled list. -/
theorem mul_aeval_coeffPoly_scaleCoeffs (D : ℤ) (y : ℂ) : ∀ l,
    (D : ℂ) * aeval ((D : ℂ) * y) (coeffPoly (scaleCoeffs D l)) =
      (D : ℂ) ^ l.length * aeval y (coeffPoly l)
  | [] => by simp [scaleCoeffs, coeffPoly]
  | c :: l => by
    have h := mul_aeval_coeffPoly_scaleCoeffs D y l
    simp [scaleCoeffs, coeffPoly, pow_succ]
    linear_combination (D : ℂ) * y * h

/-- A list of zeros gives the zero polynomial. -/
theorem coeffPoly_eq_zero_of_all {l : List ℤ} (h : l.all (· == 0) = true) : coeffPoly l = 0 := by
  ext j
  rw [coeff_coeffPoly, coeff_zero, List.getD_eq_getElem?_getD]
  rcases hj : l[j]? with - | c
  · rfl
  · simpa using List.all_eq_true.1 h c (List.mem_of_getElem? hj)

/-- **A checked root.** If `f(α) = 0` and `D * x = g(α)` then the check gives `h(x) = 0`. -/
theorem aeval_eq_zero_of_scaledRootCheck {f g : List ℤ} {D : ℤ} {h q : List ℤ}
    (hc : scaledRootCheck f g D h q = true) {α x : ℂ} (hα : aeval α (coeffPoly f) = 0)
    (hx : (D : ℂ) * x = aeval α (coeffPoly g)) : aeval x (coeffPoly h) = 0 := by
  obtain ⟨hD, hzero⟩ := (Bool.and_eq_true _ _).mp hc
  have h1 := congrArg (aeval α) (coeffPoly_eq_zero_of_all hzero)
  rw [coeffPoly_addCoeffs, coeffPoly_map_neg, coeffPoly_mulCoeffs, map_add, map_neg, map_mul, hα,
    zero_mul, neg_zero, add_zero, map_zero, aeval_coeffPoly_compCoeffs, ← hx] at h1
  have h2 := mul_aeval_coeffPoly_scaleCoeffs D x h
  rw [h1, mul_zero, eq_comm, mul_eq_zero] at h2
  exact h2.resolve_left (pow_ne_zero _ (Int.cast_ne_zero.2 (by simpa using hD)))

/-- **A checked certificate contradicts the d-number property.** If `α` is a root of the
polynomial of `f` and `D * x = g(α)`, then a certificate with an irreducible `h` forbids the
quotients of `x` by its conjugates to be algebraic integers. -/
theorem false_of_dNumberFailCheck {f g : List ℤ} {D : ℤ} {h q : List ℤ} {k : ℕ}
    (hc : dNumberFailCheck f g D h q k = true) (hirr : Irreducible (coeffPoly h)) {α x : ℂ}
    (hα : aeval α (coeffPoly f) = 0) (hx : (D : ℂ) * x = aeval α (coeffPoly g))
    (hd : ∀ σ : ℂ →+* ℂ, IsIntegral ℤ (x / σ x)) : False := by
  simp only [dNumberFailCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    ne_eq, ← Int.dvd_iff_emod_eq_zero, ← coeff_coeffPoly] at hc
  obtain ⟨⟨⟨⟨hlast, hcheck⟩, h0⟩, hk⟩, hndvd⟩ := hc
  obtain ⟨hmon, hdeg⟩ := monic_coeffPoly h hlast
  have hroot := aeval_eq_zero_of_scaledRootCheck hcheck hα hx
  have hx0 : x ≠ 0 := fun e => h0 (by
    rw [e, ← coeff_zero_eq_aeval_zero'] at hroot
    simpa using hroot)
  refine hndvd ?_
  rw [show h.length - 1 = (coeffPoly h).natDegree by omega]
  exact coeff_zero_pow_dvd_coeff_pow hx0 hd hmon hirr hroot (by omega)

end SmallIndexSubfactors
