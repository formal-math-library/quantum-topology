import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.Sides
import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.IrreducibleModPrime
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.OneLeafSpokesUpper

/-!
# The squared moduli of the sides of a quadruple point with three children

Of the sides that the branch square leaves above index five, `1, 1, k, k` are two families of
translates by the parity of `k` and six sets are single equations; none of these has a cyclotomic
squared modulus. The sides `1, 3, 3, 3` and `2, 2, 2, 2` remain.

## Main results

* `FarTopology.Subf.notMem_of_rootCheck`: a root of a certified polynomial is not cyclotomic.
* `FarTopology.Subf.sides_of_cyclotomic`: the two sets of sides that remain.
-/

open Polynomial GapArithmetic SmallIndexSubfactors

namespace FarTopology.Subf

/-- The sides `1, 1, k, k`, the equal sides of even length. -/
def armsTwiceEven : Translates.Family where
  g := [-1, -2, -2, 1]
  m₀ := 2
  s := 1
  a := [-4, -1, 1]
  b := [-2, -6, -1, 1]
  den := 4
  pts := [(-8, -7), (-2, -1), (12, 13)]
  S := [(3, 7, 2), (8, 17, 2)]
  C := [(4, 5, 2), (5, 11, 3), (6, 7, 3), (7, 29, 7), (9, 19, 4), (10, 11, 8), (11, 23, 2), (12,
    13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2), (21,
    43, 9), (22, 23, 5), (24, 73, 7), (26, 53, 4), (28, 29, 2), (30, 31, 3), (36, 37, 2), (42,
    43, 3)]
  ps := [5, 13, 11, 2, 19, 2, 29, 11, 13, 2, 11, 2, 11, 13, 13, 2, 17, 2, 11, 19, 5, 2, 11, 2,
    13, 11, 13, 2, 31, 2, 5, 13, 13, 2, 13, 2, 13, 11, 13, 2, 11, 2, 11, 13, 13, 2, 29, 2, 13,
    19, 5, 2, 11]
  exc := []

/-- The check of `armsTwiceEven`. -/
theorem armsTwiceEven_check : armsTwiceEven.check = true := by decide +kernel

/-- The sides `1, 1, k, k`, the equal sides of odd length. -/
def armsTwiceOdd : Translates.Family where
  g := [-1, -2, -2, 1]
  m₀ := 3
  s := 2
  a := [-3, -2, 1]
  b := [1, -4, -2, 1]
  den := 8
  pts := [(-12, -11), (1, 2), (25, 26)]
  S := [(3, 7, 2), (6, 7, 3)]
  C := [(4, 5, 2), (5, 11, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2),
    (12, 13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2),
    (21, 43, 9), (22, 23, 5), (24, 73, 7), (26, 53, 4), (28, 29, 2), (30, 31, 3), (36, 37, 32),
    (42, 43, 3)]
  ps := [2, 7, 11, 2, 13, 7, 2, 11, 17, 2, 31, 3, 2, 7, 5, 2, 13, 3, 2, 7, 13, 2, 11, 7, 2, 7,
    17, 2, 43, 3, 2, 7, 13, 2, 11, 3, 2, 11, 31, 2, 19, 7, 2, 7, 5, 2, 13, 3]
  exc := []

/-- The check of `armsTwiceOdd`. -/
theorem armsTwiceOdd_check : armsTwiceOdd.check = true := by decide +kernel

/-- The check that a root of `f` is not cyclotomic: `f` is irreducible modulo the primes `qs` and
has, modulo the prime `p`, the root `t`, only simple roots and fewer than its degree. -/
def rootCheck (f : List ℤ) (qs : List ℕ) (p t : ℕ) : Bool :=
  irreducibleModCheck f qs && primeCheck p && evalMod p t f % p == 0 &&
    evalDerivMod p t f % p != 0 &&
    decide (((List.range p).filter fun u : ℕ => evalMod p u f % p == 0).length + 1 < f.length) &&
    (List.range p).all fun u : ℕ => evalMod p u f % p != 0 || evalDerivMod p u f % p != 0

/-- **A root of a certified polynomial is not cyclotomic.** -/
theorem notMem_of_rootCheck {f : List ℤ} {qs : List ℕ} {p t : ℕ}
    (h : rootCheck f qs p t = true) {x : ℝ} (hx : aeval x (coeffPoly f) = 0) :
    (x : ℂ) ∉ maxCyclotomic ℂ := by
  simp only [rootCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hirr, hp⟩, ht⟩, ht'⟩, hfew⟩, hsimple⟩ := h
  have : Fact p.Prime := ⟨prime_of_primeCheck hp⟩
  have hlast : f.getLast? = some 1 := by
    simp only [irreducibleModCheck, Bool.and_eq_true, beq_iff_eq] at hirr
    exact hirr.1.1
  refine notMem_maxCyclotomic_of_roots_mod hlast
    (irreducible_coeffPoly_of_irreducibleModCheck hirr) ht ht' hfew
    (fun u hu h0 => (hsimple u hu).resolve_left fun h1 => h1 h0) ?_
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply, hx, map_zero]

/-- **The sides that remain** when the squared modulus is cyclotomic. -/
theorem sides_of_cyclotomic {d : ℝ} (hd : 2 < d) (h5 : 5 < d ^ 2)
    (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {r : ℕ → ℝ}
    (hr : ∀ k, r k = d * cheb d k / cheb d (k + 1)) {a b c m : ℕ}
    (hsum : r a + r b + r c + r m = d ^ 2)
    (h : (a = 1 ∧ b = 1 ∧ c = m ∧ 2 ≤ m) ∨
      (a, b, c, m) ∈ [(1, 2, 2, 2), (1, 2, 2, 3), (1, 2, 2, 4), (1, 2, 3, 3), (1, 2, 3, 4),
        (1, 2, 3, 5), (1, 3, 3, 3), (2, 2, 2, 2)]) :
    (a, b, c, m) ∈ [(1, 3, 3, 3), (2, 2, 2, 2)] := by
  obtain ⟨hpos, -⟩ := strictMono_cheb_ratio hd
  have hd0 : 0 < d := by linarith
  have hmul : ∀ k, r k * cheb d (k + 1) = d * cheb d k := fun k => by
    rw [hr, div_mul_cancel₀ _ (hpos _).ne']
  have c2 := cheb_two d
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, c2, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, c2]; ring
  have c5 : cheb d 5 = d * (d ^ 4 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, c4, c3]; ring
  have c6 : cheb d 6 = d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1 := by
    rw [cheb_add_two, c5, c4]; ring
  have e1 : r 1 * (d ^ 2 - 1) = d ^ 2 := by
    have := hmul 1
    rw [c2, cheb_one] at this
    linear_combination this
  have e2 : r 2 * (d ^ 2 - 2) = d ^ 2 - 1 := by
    refine mul_left_cancel₀ hd0.ne' ?_
    have := hmul 2
    rw [c3, c2] at this
    linear_combination this
  have e3 : r 3 * (d ^ 4 - 3 * d ^ 2 + 1) = d ^ 2 * (d ^ 2 - 2) := by
    have := hmul 3
    rw [c4, c3] at this
    linear_combination this
  have e4 : r 4 * (d ^ 4 - 4 * d ^ 2 + 3) = d ^ 4 - 3 * d ^ 2 + 1 := by
    refine mul_left_cancel₀ hd0.ne' ?_
    have := hmul 4
    rw [c5, c4] at this
    linear_combination this
  have e5 : r 5 * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) = d ^ 2 * (d ^ 4 - 4 * d ^ 2 + 3) := by
    have := hmul 5
    rw [c6, c5] at this
    linear_combination this
  have hne : ∀ e : ℝ, 0 < e → ∀ z, e * z = 0 → z = 0 := fun e he z hz =>
    (mul_eq_zero.1 hz).resolve_left he.ne'
  rcases h with ⟨rfl, rfl, rfl, hk⟩ | h
  · exfalso
    have hrel : aeval d (coeffPoly [0, -3, 0, 1]) * cheb d (c + 1) =
        aeval d (coeffPoly [-2, 0, 2]) * cheb d c := by
      simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast, map_zero]
      push_cast
      refine mul_left_cancel₀ hd0.ne' ?_
      linear_combination -(d ^ 2 - 1) * cheb d (c + 1) * hsum +
        2 * cheb d (c + 1) * e1 + 2 * (d ^ 2 - 1) * hmul c
    rcases Nat.even_or_odd c with ⟨i, hi⟩ | ⟨i, hi⟩
    · have h0 := Vines.mem_familyLengths armsTwiceEven_check (σ := [0, -3, 0, 1])
        (τ := [-2, 0, 2]) (c := [1]) (by decide +kernel) hd (r := 2) hk
        (by simp only [armsTwiceEven]; omega) hrel hcyc
      simp [Vines.familyLengths, armsTwiceEven, List.range_succ] at h0
    · have h0 := Vines.mem_familyLengths armsTwiceOdd_check (σ := [0, -3, 0, 1])
        (τ := [-2, 0, 2]) (c := [1]) (by decide +kernel) hd (r := 2) hk
        (by simp only [armsTwiceOdd]; omega) hrel hcyc
      simp [Vines.familyLengths, armsTwiceOdd, List.range_succ] at h0
  have h1p : 0 < d ^ 2 - 1 := by linarith
  have h2p : 0 < d ^ 2 - 2 := by linarith
  have h4p : 0 < d ^ 4 - 3 * d ^ 2 + 1 := c4 ▸ hpos 4
  have h5p : 0 < d ^ 4 - 4 * d ^ 2 + 3 := pos_of_mul_pos_right (c5 ▸ hpos 5) hd0.le
  have h6p : 0 < d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1 := c6 ▸ hpos 6
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h | h
  · refine absurd hcyc (notMem_of_rootCheck (f := [-3, 10, -7, 1]) (qs := [2]) (p := 7) (t := 6)
      (by decide +kernel) ?_)
    simp [coeffPoly, map_ofNat]
    linear_combination -(d ^ 2 - 1) * (d ^ 2 - 2) * hsum + (d ^ 2 - 2) * e1 +
      3 * (d ^ 2 - 1) * e2
  · refine absurd hcyc (notMem_of_rootCheck (f := [-2, 18, -40, 32, -10, 1]) (qs := [3])
      (p := 13) (t := 7) (by decide +kernel) ?_)
    simp [coeffPoly, map_ofNat]
    linear_combination -(d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * hsum +
      (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * e1 +
      2 * (d ^ 2 - 1) * (d ^ 4 - 3 * d ^ 2 + 1) * e2 + (d ^ 2 - 1) * (d ^ 2 - 2) * e3
  · refine absurd hcyc (notMem_of_rootCheck (f := [8, -33, 31, -10, 1]) (qs := [5, 2])
      (p := 2) (t := 0) (by decide +kernel) ?_)
    simp [coeffPoly, map_ofNat]
    refine hne _ h1p _ ?_
    linear_combination -(d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 4 * d ^ 2 + 3) * hsum +
      (d ^ 2 - 2) * (d ^ 4 - 4 * d ^ 2 + 3) * e1 +
      2 * (d ^ 2 - 1) * (d ^ 4 - 4 * d ^ 2 + 3) * e2 + (d ^ 2 - 1) * (d ^ 2 - 2) * e4
  · refine absurd hcyc (notMem_of_rootCheck (f := [-1, 17, -40, 32, -10, 1]) (qs := [2, 5])
      (p := 13) (t := 3) (by decide +kernel) ?_)
    simp [coeffPoly, map_ofNat]
    linear_combination -(d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * hsum +
      (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * e1 +
      (d ^ 2 - 1) * (d ^ 4 - 3 * d ^ 2 + 1) * e2 + 2 * (d ^ 2 - 1) * (d ^ 2 - 2) * e3
  · refine absurd hcyc (notMem_of_rootCheck (f := [5, -53, 137, -136, 62, -13, 1]) (qs := [2])
      (p := 3) (t := 1) (by decide +kernel) ?_)
    simp [coeffPoly, map_ofNat]
    refine hne _ h1p _ ?_
    linear_combination -(d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) *
        (d ^ 4 - 4 * d ^ 2 + 3) * hsum +
      (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 4 - 4 * d ^ 2 + 3) * e1 +
      (d ^ 2 - 1) * (d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 4 - 4 * d ^ 2 + 3) * e2 +
      (d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 4 * d ^ 2 + 3) * e3 +
      (d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * e4
  · refine absurd hcyc (notMem_of_rootCheck
      (f := [1, -25, 150, -359, 419, -261, 88, -15, 1]) (qs := [2, 3])
      (p := 7) (t := 3) (by decide +kernel) ?_)
    simp [coeffPoly, map_ofNat]
    linear_combination -(d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) *
        (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) * hsum +
      (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) * e1 +
      (d ^ 2 - 1) * (d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) * e2 +
      (d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 6 - 5 * d ^ 4 + 6 * d ^ 2 - 1) * e3 +
      (d ^ 2 - 1) * (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * e5
  · exact .inl h
  · exact .inr h

end FarTopology.Subf
