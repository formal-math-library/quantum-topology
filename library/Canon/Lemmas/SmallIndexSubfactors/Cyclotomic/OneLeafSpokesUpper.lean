import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.IrreducibleCheck
import Canon.Lemmas.SmallIndexSubfactors.Vines.FamilyEquation
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# The moduli of the one-leaf spokes above index five

Above index five the branch square leaves for the three longer sides of a stable spoke with one
univalent branch only the ratio indices `2, 2, k` with `k ≥ 3`, `2, 3, 3` and `3, 3, 3`. The
first are two families of translates by the parity of `k`; the others are two single equations.
None has a cyclotomic squared modulus.

## Main results

* `SmallIndexSubfactors.notMem_of_oneLeaf_modulus_two_two`: the sides `2, 2, k`.
* `SmallIndexSubfactors.notMem_of_oneLeaf_quartic`,
  `SmallIndexSubfactors.notMem_of_oneLeaf_cubic`: the two single spokes.
-/

open Polynomial GapArithmetic

namespace SmallIndexSubfactors

namespace Translates

/-- The arms `2, 2, k`, the length `k + 1` even. -/
def oneLeafTwoTwoEven : Family where
  g := [-2, -1, -2, 1]
  m₀ := 4
  s := 1
  a := [-2, -5, -1, 1]
  b := [2, -1, -6, -1, 1]
  den := 2
  pts := [(-4, -3), (-2, -1), (0, 1), (6, 7)]
  S := [(3, 7, 2)]
  C := [(4, 5, 2), (5, 11, 3), (6, 13, 4), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23,
    2), (12, 13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2),
    (21, 43, 9), (22, 23, 5), (24, 73, 7), (26, 53, 4), (28, 29, 2), (30, 31, 3), (36, 37, 2), (42,
    43, 3)]
  ps := [2, 7, 2, 2, 17, 2, 2, 11, 2, 2, 29, 2, 2, 7, 2, 2, 11, 2, 2, 13, 2, 2, 11, 2, 2, 13, 2, 2,
    37, 2, 2, 11, 2, 2, 23, 2, 2, 7, 2, 2, 17, 2, 2, 19, 2, 2]
  exc := []

/-- The arms `2, 2, k`, the length `k + 1` odd. -/
def oneLeafTwoTwoOdd : Family where
  g := [-2, -1, -2, 1]
  m₀ := 5
  s := 2
  a := [0, -3, -2, 1]
  b := [2, 2, -4, -2, 1]
  den := 40
  pts := [(-53, -52), (-24, -23), (34, 35), (121, 122)]
  S := [(3, 7, 2), (4, 5, 2)]
  C := [(5, 11, 3), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2), (12,
    13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2), (21, 43,
    9), (22, 23, 5), (24, 73, 7), (26, 53, 4), (28, 29, 2), (30, 31, 3), (36, 37, 2), (42, 43, 3)]
  ps := [5, 11, 11, 11, 3, 13, 13, 7, 11, 11, 3, 7, 13, 13, 5, 23, 11, 17, 11, 7, 13, 13, 3, 7, 5,
    11, 13, 7, 3, 17, 5, 11, 47, 11, 5, 17, 7, 11, 11, 7, 3, 13, 7, 11, 5, 19, 3]
  exc := []

/-- The check of `oneLeafTwoTwoEven`. -/
theorem oneLeafTwoTwoEven_check : oneLeafTwoTwoEven.check = true := by decide +kernel

/-- The check of `oneLeafTwoTwoOdd`. -/
theorem oneLeafTwoTwoOdd_check : oneLeafTwoTwoOdd.check = true := by decide +kernel

end Translates

/-- **The sides `2, 2, k`**: the square of the modulus is not cyclotomic. -/
theorem notMem_of_oneLeaf_modulus_two_two {d : ℝ} (hd : 2 < d) {k : ℕ} (hk : 3 ≤ k)
    (h : (d ^ 2 - 2) * (d * cheb d k) = (d ^ 4 - 5 * d ^ 2 + 4) * cheb d (k + 1)) :
    ((d ^ 2 : ℝ) : ℂ) ∉ maxCyclotomic ℂ := by
  intro hcyc
  have hrel : aeval d (coeffPoly [0, -2, 0, 1]) * cheb d (k + 1 + 1) =
      aeval d (coeffPoly [-4, 0, 3]) * cheb d (k + 1) := by
    simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast, map_zero]
    rw [cheb_add_two]
    push_cast
    linear_combination -h
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h0 := Vines.mem_familyLengths Translates.oneLeafTwoTwoOdd_check (σ := [0, -2, 0, 1])
      (τ := [-4, 0, 3]) (c := [1]) (by decide +kernel) hd (r := 4) (by omega : 4 ≤ k + 1)
      (by simp only [Translates.oneLeafTwoTwoOdd]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafTwoTwoOdd, List.range_succ] at h0
  · have h0 := Vines.mem_familyLengths Translates.oneLeafTwoTwoEven_check (σ := [0, -2, 0, 1])
      (τ := [-4, 0, 3]) (c := [1]) (by decide +kernel) hd (r := 4) (by omega : 4 ≤ k + 1)
      (by simp only [Translates.oneLeafTwoTwoEven]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafTwoTwoEven, List.range_succ] at h0

/-- A root of an irreducible monic integer polynomial with a simple root modulo a prime and fewer
roots there than its degree is not cyclotomic. -/
theorem notMem_maxCyclotomic_of_roots_mod {f : List ℤ} {p : ℕ} [Fact p.Prime]
    (hlast : f.getLast? = some 1) (hirr : Irreducible (coeffPoly f)) {t : ℕ}
    (ht : evalMod p t f % p = 0) (ht' : evalDerivMod p t f % p ≠ 0)
    (hfew : ((List.range p).filter fun u : ℕ => evalMod p u f % p == 0).length + 1 < f.length)
    (hsimple : ∀ u < p, evalMod p u f % p = 0 → evalDerivMod p u f % p ≠ 0)
    {α : ℂ} (hα : aeval α (coeffPoly f) = 0) : α ∉ maxCyclotomic ℂ := by
  classical
  obtain ⟨hmon, hdeg⟩ := monic_coeffPoly f hlast
  have hz : ∀ u : ℕ, evalMod p u f % p = 0 ↔ aeval ((u : ℤ) : ZMod p) (coeffPoly f) = 0 :=
      fun u => by
    rw [← intCast_evalMod, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  have hz' : ∀ u : ℕ, evalDerivMod p u f % p = 0 ↔
      aeval ((u : ℤ) : ZMod p) (derivative (coeffPoly f)) = 0 := fun u => by
    rw [← intCast_evalDerivMod, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  refine notMem_maxCyclotomic_of_simple_root hmon hirr hα ((hz t).1 ht)
    (fun h0 => ht' ((hz' t).2 h0)) fun hsplit => ?_
  set G := (coeffPoly f).map (algebraMap ℤ (ZMod p))
  have hG0 : G ≠ 0 := (hmon.map _).ne_zero
  have hcast : ∀ u : ZMod p, ((u.val : ℤ) : ZMod p) = u := fun u => by simp
  have hroot : ∀ u : ZMod p, G.IsRoot u ↔ evalMod p u.val f % p = 0 := fun u => by
    rw [hz, hcast, IsRoot, eval_map, ← aeval_def]
  have hnd : G.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun u => by
    rw [count_roots]
    by_contra hlt
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hG0).1 (not_le.1 hlt)
    refine hsimple u.val (ZMod.val_lt u) ((hroot u).1 h1) ((hz' u.val).2 ?_)
    rw [hcast, aeval_def, ← eval_map, ← derivative_map]
    exact h2
  have hsub : G.roots.toFinset ⊆ ((List.range p).filter fun u : ℕ =>
      evalMod p u f % p == 0).toFinset.image fun u : ℕ => (u : ZMod p) := fun u hu => by
    rw [Multiset.mem_toFinset, mem_roots hG0, hroot] at hu
    exact Finset.mem_image.2 ⟨u.val, List.mem_toFinset.2 (List.mem_filter.2
      ⟨List.mem_range.2 (ZMod.val_lt u), by simpa using hu⟩), by simp⟩
  have hcard := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    (List.toFinset_card_le _)
  rw [Multiset.toFinset_card_of_nodup hnd, ← hsplit.natDegree_eq_card_roots,
    hmon.natDegree_map] at hcard
  omega

/-- **The sides `2, 3, 3`**: the squared modulus, a root of an Eisenstein quartic, is not
cyclotomic. -/
theorem notMem_of_oneLeaf_quartic {x : ℝ}
    (h : x ^ 4 - 9 * x ^ 3 + 24 * x ^ 2 - 21 * x + 3 = 0) : (x : ℂ) ∉ maxCyclotomic ℂ := by
  have hlast : ([3, -21, 24, -9, 1] : List ℤ).getLast? = some 1 := rfl
  obtain ⟨hmon, hdeg⟩ := monic_coeffPoly _ hlast
  simp only [List.length_cons, List.length_nil] at hdeg
  have h3 : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three
  have hirr : Irreducible (coeffPoly [3, -21, 24, -9, 1]) :=
    Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {(3 : ℤ)})
      { leading := by
          rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
          norm_num
        mem := fun {n} hn => by
          have hn4 : n < 4 := by omega
          rw [Ideal.mem_span_singleton, coeff_coeffPoly]
          interval_cases n <;> norm_num
        notMem := by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_coeffPoly]
          norm_num }
      h3 hmon.isPrimitive (by omega)
  have : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  refine notMem_maxCyclotomic_of_roots_mod (p := 17) (t := 4) hlast hirr (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  have hc : ((x : ℂ)) ^ 4 - 9 * x ^ 3 + 24 * x ^ 2 - 21 * x + 3 = 0 := by exact_mod_cast h
  simp [coeffPoly, map_ofNat]
  linear_combination hc

/-- **The sides `3, 3, 3`**: the squared modulus, a root of a cubic that is not normal, is not
cyclotomic. -/
theorem notMem_of_oneLeaf_cubic {x : ℝ} (h : x ^ 3 - 7 * x ^ 2 + 10 * x - 1 = 0) :
    (x : ℂ) ∉ maxCyclotomic ℂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine notMem_maxCyclotomic_of_roots_mod (p := 3) (t := 1) (f := [-1, 10, -7, 1]) rfl
    (irreducible_coeffPoly_of_irreducibleCheck (p := 2) (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  have hc : ((x : ℂ)) ^ 3 - 7 * x ^ 2 + 10 * x - 1 = 0 := by exact_mod_cast h
  simp [coeffPoly, map_ofNat]
  linear_combination hc

end SmallIndexSubfactors
