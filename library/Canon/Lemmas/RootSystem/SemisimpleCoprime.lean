/-
Triple bonds and the symmetrizers of the Cartan datum of a semisimple Lie algebra.
-/
import Canon.RootSystem.Semisimple
import Canon.Lemmas.RootSystem.TripleBond
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.OrderOfElement

/-!
# The symmetrizers of a semisimple datum and odd numbers

For a Cartan datum of finite type the positivity of the invariant form on combinations of two
and of three simple roots (`CartanDatum.rootNorm_smul_single_add`) bounds the bonds of the
Dynkin diagram:

* `CartanDatum.IsFiniteType.cartan_mul_cartan_lt_four`: two distinct indices are joined by at
  most a triple bond, `a i j * a j i < 4`;
* `CartanDatum.IsFiniteType.not_isLinked_of_cartan_eq_neg_three`,
  `CartanDatum.IsFiniteType.hasFactorG2_of_cartan_eq_neg_three`: the two ends of a triple bond
  are linked to no third index, so a triple bond is a factor of type `G₂`.

For the datum of a semisimple Lie algebra, where every connected component has a symmetrizer
`1`, the symmetrizers are therefore products of the primes `2` and `3`, and `3` occurs only with
a factor of type `G₂`:

* `CartanDatum.IsSemisimple.coprime_d`: an odd number that is prime to `3` when there is a
  factor of type `G₂` is prime to every symmetrizer;
* `CartanDatum.orderOf_sq_of_odd`: the square of an element of odd order has the same order.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

omit [Fintype I] in
/-- A combination of three simple roots in which a simple root other than the first two has the
coefficient `1` is not zero. -/
theorem smul_single_add_ne_zero [DecidableEq I] {i j l : I} (hi : l ≠ i) (hj : l ≠ j)
    (x y : ℤ) :
    (x • Pi.single i 1 + y • Pi.single j 1 + (1 : ℤ) • Pi.single l 1 : I → ℤ) ≠ 0 := by
  intro h0
  have h := congrFun h0 l
  simp [hi, hj] at h

/-- (B1.1) In finite type two distinct indices are joined by at most a triple bond. -/
theorem IsFiniteType.cartan_mul_cartan_lt_four {C : CartanDatum I} (hC : C.IsFiniteType)
    {i j : I} (hij : i ≠ j) : C.cartan i j * C.cartan j i < 4 := by
  classical
  by_contra hcon
  have hcon' : 4 ≤ C.cartan i j * C.cartan j i := not_lt.1 hcon
  have hne : ((-C.cartan i j) • Pi.single i 1 + (2 : ℤ) • Pi.single j 1 +
      (0 : ℤ) • Pi.single j 1 : I → ℤ) ≠ 0 := by
    intro h0
    have h := congrFun h0 j
    simp [hij.symm] at h
  have hpos := hC _ hne
  rw [rootNorm_smul_single_add, C.cartan_diag] at hpos
  have hs := C.symm i j
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have h1 : C.cartan i j ^ 2 * C.d i = C.d j * (C.cartan i j * C.cartan j i) := by
    linear_combination C.cartan i j * hs
  nlinarith [mul_nonneg hdj.le (sub_nonneg.2 hcon')]

/-- In finite type the Cartan integer opposite to `-3` is `-1`, and the symmetrizers of the two
indices are in the ratio `3`. -/
theorem IsFiniteType.cartan_eq_neg_one_of_cartan_eq_neg_three {C : CartanDatum I}
    (hC : C.IsFiniteType) {i j : I} (h : C.cartan i j = -3) :
    C.cartan j i = -1 ∧ (C.d j : ℤ) = 3 * C.d i := by
  have hij : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at h
    norm_num at h
  have h4 := hC.cartan_mul_cartan_lt_four hij
  have hle := C.cartan_nonpos j i hij.symm
  have hne : C.cartan j i ≠ 0 := fun h0 => by
    rw [(C.cartan_eq_zero_iff i j).2 h0] at h
    norm_num at h
  rw [h] at h4
  have h1 : C.cartan j i = -1 := by omega
  refine ⟨h1, ?_⟩
  have hs := C.symm i j
  rw [h, h1] at hs
  linarith

/-- (B1.2) In finite type the two ends of a triple bond are linked to no third index: test the
form on `2 α_i + α_j + α_l` and on `3 α_i + 2 α_j + α_l`. -/
theorem IsFiniteType.not_isLinked_of_cartan_eq_neg_three {C : CartanDatum I}
    (hC : C.IsFiniteType) {i j : I} (h : C.cartan i j = -3) {l : I} (hi : l ≠ i) (hj : l ≠ j) :
    ¬ C.IsLinked i l ∧ ¬ C.IsLinked j l := by
  classical
  obtain ⟨hji, hd⟩ := hC.cartan_eq_neg_one_of_cartan_eq_neg_three h
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdl : (0 : ℤ) < C.d l := by exact_mod_cast C.d_pos l
  have hil := C.cartan_nonpos i l hi.symm
  have hjl := C.cartan_nonpos j l hj.symm
  have hli := C.cartan_nonpos l i hi
  have hlj := C.cartan_nonpos l j hj
  constructor
  · intro hlink
    have hlink' : C.cartan i l < 0 := hlink
    have hli' : C.cartan l i ≤ -1 := by
      have hne : C.cartan l i ≠ 0 := fun h0 => hlink'.ne ((C.cartan_eq_zero_iff i l).2 h0)
      omega
    have hs := C.symm i l
    have hpos := hC _ (smul_single_add_ne_zero hi hj 2 1)
    rw [rootNorm_smul_single_add, h, hd] at hpos
    nlinarith [mul_nonneg hdl.le (show (0 : ℤ) ≤ -C.cartan l i - 1 by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.cartan j l by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.cartan i l - 1 by linarith)]
  · intro hlink
    have hlink' : C.cartan j l < 0 := hlink
    have hlj' : C.cartan l j ≤ -1 := by
      have hne : C.cartan l j ≠ 0 := fun h0 => hlink'.ne ((C.cartan_eq_zero_iff j l).2 h0)
      omega
    have hs := C.symm j l
    rw [hd] at hs
    have hpos := hC _ (smul_single_add_ne_zero hi hj 3 2)
    rw [rootNorm_smul_single_add, h, hd] at hpos
    nlinarith [mul_nonneg hdl.le (show (0 : ℤ) ≤ -C.cartan l j - 1 by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.cartan i l by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.cartan j l - 1 by linarith)]

/-- (B1.2) In finite type a triple bond is a factor of type `G₂`. -/
theorem IsFiniteType.hasFactorG2_of_cartan_eq_neg_three {C : CartanDatum I}
    (hC : C.IsFiniteType) {i j : I} (h : C.cartan i j = -3) : C.HasFactorG2 :=
  ⟨i, j, h, (hC.cartan_eq_neg_one_of_cartan_eq_neg_three h).1, fun _ hi hj =>
    hC.not_isLinked_of_cartan_eq_neg_three h hi hj⟩

/-- (B1.3) For the datum of a semisimple Lie algebra, an odd number that is prime to `3` when
there is a factor of type `G₂` is prime to every symmetrizer. -/
theorem IsSemisimple.coprime_d {C : CartanDatum I} (hC : C.IsSemisimple) {n : ℕ} (hn : Odd n)
    (hG : C.HasFactorG2 → ¬ 3 ∣ n) (i : I) : n.Coprime (C.d i) := by
  classical
  by_contra hcop
  obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 hpn)
  -- the indices whose symmetrizer is divisible by `p` form a union of components
  have hT : C.IsComponentUnion (Finset.univ.filter fun b => p ∣ C.d b) := by
    intro b hb c hc hlink
    have hb' : p ∣ C.d b := (Finset.mem_filter.1 hb).2
    have hc' : ¬ p ∣ C.d c := fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ c, h⟩)
    have hbc : b ≠ c := by
      rintro rfl
      exact hc' hb'
    have hlink' : C.cartan b c < 0 := hlink
    have hs := C.symm b c
    have hdvd : (p : ℤ) ∣ (C.d c : ℤ) * C.cartan c b := by
      rw [← hs]
      exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hb') _
    have hcb : (p : ℤ) ∣ C.cartan c b :=
      ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hdvd).resolve_left
        fun h => hc' (Int.natCast_dvd_natCast.1 h)
    have h4 := hC.1.cartan_mul_cartan_lt_four hbc
    have hle := C.cartan_nonpos c b hbc.symm
    have hne : C.cartan c b ≠ 0 := fun h0 => hlink'.ne ((C.cartan_eq_zero_iff b c).2 h0)
    have hlow : -3 ≤ C.cartan c b := by nlinarith
    have hp3 : p = 3 ∧ C.cartan c b = -3 := by
      obtain ⟨t, ht⟩ := hcb
      have hp2' : 2 ≤ p := hp.two_le
      have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp2'
      have hpne : (p : ℤ) ≠ 2 := by exact_mod_cast hp2
      have hp3 : (3 : ℤ) ≤ p := by omega
      have hlt : C.cartan c b < 0 := lt_of_le_of_ne hle hne
      have ht0 : t < 0 := by
        by_contra h0
        have h0' : 0 ≤ t := not_lt.1 h0
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by linarith) h0']
      have ht1 : -1 ≤ t := by
        by_contra h0
        have h0' : t ≤ -2 := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 3 by linarith)
          (show (0 : ℤ) ≤ -2 - t by linarith)]
      have ht : t = -1 := by omega
      subst ht
      have : (p : ℤ) = 3 := by omega
      exact ⟨by exact_mod_cast this, by omega⟩
    exact hG (hC.1.hasFactorG2_of_cartan_eq_neg_three hp3.2) (hp3.1 ▸ hpn)
  obtain ⟨j, hj, hj1⟩ := hC.2 _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hpd⟩⟩ hT
  have hj' : p ∣ C.d j := (Finset.mem_filter.1 hj).2
  rw [hj1] at hj'
  exact hp.one_lt.ne' (Nat.dvd_one.1 hj')

/-- (B1.4) At a root of unity of odd order, `ζ ^ 2` has the order of `ζ`. -/
theorem orderOf_sq_of_odd {G : Type*} [Monoid G] (ζ : G) (h : Odd (orderOf ζ)) :
    orderOf (ζ ^ 2) = orderOf ζ :=
  (Nat.coprime_two_right.2 h).orderOf_pow

end QuantumGroup.CartanDatum
