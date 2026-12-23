import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Conjugation of rational relations between roots of unity

The cyclotomic polynomials are irreducible over `ℚ`, so a rational polynomial that vanishes at
one primitive `N`-th root of unity vanishes at all of them.  We record this, and the consequence
used for traces of matrices of finite order: if a value `G(ζ)` of a rational polynomial at a
complex primitive `n`-th root of unity is a sum of `d` roots of unity, then so is every
conjugate `G(ζ ^ k)`, `k` coprime to `n`; in particular `|G(ζ ^ k)| ≤ d`.

## Main results

* `IsPrimitiveRoot.aeval_pow_eq_zero_of_coprime`: a rational polynomial vanishing at a primitive
  `N`-th root of unity `ξ` vanishes at `ξ ^ j` for `j` coprime to `N`.
* `Nat.exists_coprime_modEq`: residues coprime to `n` lift to residues coprime to a multiple.
* `IsPrimitiveRoot.exists_coprime_aeval_pow_eq_sum`: conjugation of an expression of `G(ζ)` as a
  sum of roots of unity.
* `IsPrimitiveRoot.norm_aeval_pow_le_card`: the resulting bound on the conjugates.
-/

open Polynomial

/-- A residue coprime to `n` lifts to a residue coprime to any positive multiple of `n`. -/
theorem Nat.exists_coprime_modEq {n N k : ℕ} (hN : 0 < N) (hnN : n ∣ N) (hk : k.Coprime n) :
    ∃ j : ℕ, j.Coprime N ∧ j ≡ k [MOD n] := by
  have : NeZero N := ⟨hN.ne'⟩
  have hn : 0 < n := Nat.pos_of_dvd_of_pos hnN hN
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hnN (ZMod.unitOfCoprime k hk)
  refine ⟨(v : ZMod N).val, (ZMod.val_coe_unit_coprime v), ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have h := congrArg (fun x : (ZMod n)ˣ => (x : ZMod n)) hv
  simp only [ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, ZMod.coe_unitOfCoprime] at h
  rw [← h]
  simp [ZMod.castHom_apply, ZMod.natCast_val]

namespace IsPrimitiveRoot

/-- A rational polynomial vanishing at a primitive `N`-th root of unity vanishes at each of its
powers with exponent coprime to `N`. -/
theorem aeval_pow_eq_zero_of_coprime {K : Type*} [Field K] [CharZero K] {ξ : K} {N : ℕ}
    (hξ : IsPrimitiveRoot ξ N) (hN : 0 < N) {j : ℕ} (hj : j.Coprime N) {Q : ℚ[X]}
    (hQ : aeval ξ Q = 0) : aeval (ξ ^ j) Q = 0 := by
  have h1 : cyclotomic N ℚ = minpoly ℚ ξ := cyclotomic_eq_minpoly_rat hξ hN
  have h2 : cyclotomic N ℚ = minpoly ℚ (ξ ^ j) :=
    cyclotomic_eq_minpoly_rat (hξ.pow_of_coprime j hj) hN
  obtain ⟨R, rfl⟩ : minpoly ℚ (ξ ^ j) ∣ Q := by
    rw [← h2, h1]
    exact minpoly.dvd ℚ ξ hQ
  rw [map_mul, minpoly.aeval, zero_mul]

/-- Conjugation of a rational relation between roots of unity.  Let `ζ` be a complex primitive
`n`-th root of unity and `k` coprime to `n`.  For every `m > 0` there is an exponent `j`, coprime
to `n * m`, with `ζ ^ j = ζ ^ k`, such that every expression of a value `G(ζ)`, `G ∈ ℚ[X]`, as a
sum of `m`-th roots of unity is carried to an expression of `G(ζ ^ k)` as the sum of their
`j`-th powers. -/
theorem exists_coprime_aeval_pow_eq_sum {ζ : ℂ} {n m : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hm : 0 < m) {k : ℕ} (hk : k.Coprime n) :
    ∃ j : ℕ, j.Coprime (n * m) ∧ ζ ^ j = ζ ^ k ∧
      ∀ (u : Multiset ℂ) (G : ℚ[X]), (∀ w ∈ u, w ^ m = 1) → aeval ζ G = u.sum →
        aeval (ζ ^ k) G = (u.map (· ^ j)).sum := by
  have hN : 0 < n * m := Nat.mul_pos hn hm
  have : NeZero (n * m) := ⟨hN.ne'⟩
  obtain ⟨j, hj, hjk⟩ := Nat.exists_coprime_modEq hN (Dvd.intro m rfl) hk
  have hζj : ζ ^ j = ζ ^ k := by
    rw [pow_eq_pow_mod j hζ.pow_eq_one, pow_eq_pow_mod k hζ.pow_eq_one, hjk]
  refine ⟨j, hj, hζj, ?_⟩
  intro u G hu hG
  set ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n * m : ℕ)) with hξdef
  have hξ : IsPrimitiveRoot ξ (n * m) := Complex.isPrimitiveRoot_exp _ hN.ne'
  obtain ⟨a, -, ha⟩ := hξ.eq_pow_of_pow_eq_one (ξ := ζ)
    (by rw [pow_mul, hζ.pow_eq_one, one_pow])
  have hb : ∀ w : ℂ, ∃ b : ℕ, w ^ m = 1 → ξ ^ b = w := by
    intro w
    by_cases hw : w ^ m = 1
    · obtain ⟨b, -, hb⟩ := hξ.eq_pow_of_pow_eq_one (ξ := w)
        (by rw [mul_comm, pow_mul, hw, one_pow])
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose b hb using hb
  set Q : ℚ[X] := G.comp (X ^ a) - (u.map fun w => (X : ℚ[X]) ^ b w).sum with hQdef
  have hQ : aeval ξ Q = 0 := by
    rw [hQdef, map_sub, aeval_comp, map_pow, aeval_X, ha, hG, map_multiset_sum,
      Multiset.map_map, sub_eq_zero]
    congr 1
    conv_lhs => rw [← Multiset.map_id u]
    refine Multiset.map_congr rfl fun w hw => ?_
    simp [hb w (hu w hw)]
  have hQj := hξ.aeval_pow_eq_zero_of_coprime hN hj hQ
  rw [hQdef, map_sub, aeval_comp, map_pow, aeval_X, map_multiset_sum, Multiset.map_map,
    sub_eq_zero, ← pow_mul, mul_comm j a, pow_mul, ha, hζj] at hQj
  rw [hQj]
  congr 1
  refine Multiset.map_congr rfl fun w hw => ?_
  simp only [Function.comp_apply, map_pow, aeval_X]
  rw [← pow_mul, mul_comm j, pow_mul, hb w (hu w hw)]

/-- If the value `G(ζ)` of a rational polynomial at a complex primitive `n`-th root of unity is a
sum of `d` roots of unity, then every conjugate `G(ζ ^ k)`, `k` coprime to `n`, has absolute value
at most `d`. -/
theorem norm_aeval_pow_le_card {ζ : ℂ} {n m : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hm : 0 < m) {k : ℕ} (hk : k.Coprime n) (u : Multiset ℂ) (G : ℚ[X])
    (hu : ∀ w ∈ u, w ^ m = 1) (hG : aeval ζ G = u.sum) :
    ‖aeval (ζ ^ k) G‖ ≤ Multiset.card u := by
  obtain ⟨j, -, -, h⟩ := hζ.exists_coprime_aeval_pow_eq_sum hn hm hk
  rw [h u G hu hG]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have : ∀ w ∈ u, (norm ∘ fun x : ℂ => x ^ j) w = 1 := by
    intro w hw
    have : (w ^ j) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu w hw, one_pow]
    exact Complex.norm_eq_one_of_pow_eq_one this hm.ne'
  rw [Multiset.map_congr rfl this]
  simp

end IsPrimitiveRoot
