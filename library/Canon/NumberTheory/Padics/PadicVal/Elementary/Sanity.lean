import Canon.NumberTheory.Padics.PadicVal.Elementary
import Canon.RingTheory.UniqueFactorizationDomain.Elementary
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.GCD

/-- `ν_2(12) = 2`, `ν_3(12) = 1` and `ν_5(12) = 0`. -/
theorem epadicValInt_test_twelve :
    epadicValInt 2 12 = 2 ∧ epadicValInt 3 12 = 1 ∧ epadicValInt 5 12 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : emultiplicity ((2 : ℕ) : ℤ) 12 = ((2 : ℕ) : ℕ∞) :=
      emultiplicity_eq_coe.2 ⟨by norm_num, by norm_num⟩
    rw [epadicValInt]
    exact_mod_cast h
  · have h : emultiplicity ((3 : ℕ) : ℤ) 12 = ((1 : ℕ) : ℕ∞) :=
      emultiplicity_eq_coe.2 ⟨by norm_num, by norm_num⟩
    rw [epadicValInt]
    exact_mod_cast h
  · rw [epadicValInt, emultiplicity_eq_zero]
    norm_num

/-- The source's convention at zero: `ν_p(0) = ∞` for every `p`, not Mathlib's
`padicValInt p 0 = 0`. -/
theorem epadicValInt_zero (p : ℕ) : epadicValInt p 0 = ⊤ :=
  emultiplicity_zero _

/-- Negative integers are in the domain and the sign is ignored: `ν_3(-12) = 1`. -/
theorem epadicValInt_three_neg_twelve : epadicValInt 3 (-12) = 1 := by
  have h : emultiplicity ((3 : ℕ) : ℤ) 12 = ((1 : ℕ) : ℕ∞) :=
    emultiplicity_eq_coe.2 ⟨by norm_num, by norm_num⟩
  rw [epadicValInt, emultiplicity_neg]
  exact_mod_cast h

/-- Agreement with Mathlib: away from `n = 0` (and `p = 1`), `ν_p(n)` is `padicValInt p n`. -/
theorem epadicValInt_eq_padicValInt {p : ℕ} (hp : p ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    epadicValInt p n = padicValInt p n := by
  rw [epadicValInt, padicValInt,
    padicValNat_eq_emultiplicity_of_ne_one hp (Int.natAbs_ne_zero.2 hn), Int.emultiplicity_natAbs]

namespace Int

/-- `12` is a common multiple of `4` and `6`. -/
theorem isCommonMultiple_twelve_four_six : Int.IsCommonMultiple 12 4 6 :=
  ⟨⟨3, by norm_num⟩, ⟨2, by norm_num⟩⟩

/-- No sign is imposed: `-12` is a common multiple of `4` and `6`. -/
theorem isCommonMultiple_neg_twelve_four_six : Int.IsCommonMultiple (-12) 4 6 :=
  ⟨⟨-3, by norm_num⟩, ⟨-2, by norm_num⟩⟩

/-- `8` is a multiple of `4` but not of `6`, so it is not a common multiple of `4` and `6`. -/
theorem not_isCommonMultiple_eight_four_six : ¬Int.IsCommonMultiple 8 4 6 := by
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- Degenerate case: the only common multiple of `0` and `b` is `0`. -/
theorem isCommonMultiple_zero_left_iff (m b : ℤ) : Int.IsCommonMultiple m 0 b ↔ m = 0 := by
  refine ⟨fun h => zero_dvd_iff.1 h.1, fun h => ?_⟩
  subst h
  exact ⟨dvd_zero 0, dvd_zero b⟩

/-- Agreement with the general predicate `IsCommonMultiple a b m` of
`Canon.RingTheory.UniqueFactorizationDomain.Elementary` at `α = ℤ`, whose argument order is
reversed: the multiple comes first here and last there. -/
theorem isCommonMultiple_iff_isCommonMultiple (m a b : ℤ) :
    Int.IsCommonMultiple m a b ↔ _root_.IsCommonMultiple a b m :=
  Iff.rfl

/-- Example: `lcm(4, 6) = 12`; the value is non-negative, so also `lcm(-4, 6) = 12`. -/
theorem lcm_test_four_six : Int.lcm 4 6 = 12 ∧ Int.lcm (-4) 6 = 12 := by
  norm_num

/-- `lcm(4, 6, 10) = 60`. -/
theorem finsetLcm_four_six_ten : (Finset.univ : Finset (Fin 3)).lcm ![(4 : ℤ), 6, 10] = 60 := by
  decide +kernel

end Int
