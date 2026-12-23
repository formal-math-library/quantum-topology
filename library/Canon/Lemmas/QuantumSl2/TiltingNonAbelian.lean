/-
The braid group representations of the fundamental object of the Verlinde category of quantum
`sl₂`: irreducible subrepresentations other than lines, for every `r ≥ 4`.
-/
import Canon.Lemmas.QuantumSl2.TiltingBraidingUniversal
import Canon.Lemmas.JonesRep.NonAbelian

/-!
# The fundamental tilting object is not a line in disguise

At `s = A⁻¹`, for the number `A` of the path model with `r ≥ 4`, the braid groups act on the
spaces `Hom(W_1, V^{⊗n})`, `n` odd, of the quotient of the tilting modules of quantum `sl₂` by
the negligible morphisms as on the sectors of the walks from `1` to `2` of the path model.  The
first two braid matrices do not commute there, so these spaces have irreducible
subrepresentations other than lines.  This includes `r = 4` and `r = 6`, where the images of
the braid groups are finite.

* `QuantumSl2.VerlindeCat.exists_isIrreducible_finrank_ne_one_fundamental`: irreducible
  subrepresentations other than lines occur for arbitrarily large numbers of strands.
* `QuantumSl2.VerlindeCat.FPdim_fundamental_sq_ne_intCast_iff`: for `r ≥ 2` the square of the
  Frobenius–Perron dimension `2 cos(π/r)` of the fundamental object is an integer exactly for
  `r = 2, 3, 4, 6`.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB JonesRep BraidRep

/-- For `r ≥ 2` the number `(2 cos(π/r))²` is an integer exactly when `r` is `2`, `3`, `4` or
`6`: its values there are `0`, `1`, `2`, `3`, it lies strictly between `2` and `3` for `r = 5`
and strictly between `3` and `4` for `r ≥ 7`. -/
theorem two_mul_cos_pi_div_sq_ne_intCast_iff {r : ℕ} (hr : 2 ≤ r) :
    (∀ z : ℤ, (2 * Real.cos (Real.pi / r)) ^ 2 ≠ z) ↔ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 6 := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      apply h 0
      rw [show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
      push_cast
      ring
    · rintro rfl
      apply h 1
      rw [show Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
      push_cast
      ring
    · rintro rfl
      apply h 2
      rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four]
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      push_cast
      nlinarith
    · rintro rfl
      apply h 3
      rw [show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      push_cast
      nlinarith
  · rintro ⟨h2, h3, h4, h6⟩ z hz
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hq3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    by_cases h5 : r = 5
    · subst h5
      have hlt1 : Real.cos (Real.pi / ((5 : ℕ) : ℝ)) < Real.cos (Real.pi / 6) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by push_cast; linarith)
          (by push_cast; linarith)
      have hlt2 : Real.cos (Real.pi / 4) < Real.cos (Real.pi / ((5 : ℕ) : ℝ)) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
          (by push_cast; linarith)
      rw [Real.cos_pi_div_six] at hlt1
      rw [Real.cos_pi_div_four] at hlt2
      have hb1 : (2 : ℝ) < (2 * Real.cos (Real.pi / ((5 : ℕ) : ℝ))) ^ 2 := by nlinarith
      have hb2 : (2 * Real.cos (Real.pi / ((5 : ℕ) : ℝ))) ^ 2 < 3 := by nlinarith
      rw [hz] at hb1 hb2
      have e1 : (2 : ℤ) < z := by exact_mod_cast hb1
      have e2 : z < (3 : ℤ) := by exact_mod_cast hb2
      omega
    · have h7 : (7 : ℝ) ≤ r := by exact_mod_cast (by omega : 7 ≤ r)
      have hlt1 : Real.cos (Real.pi / 6) < Real.cos (Real.pi / r) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
          (by rw [div_lt_div_iff₀ hr0 (by norm_num)]; nlinarith)
      have hlt2 : Real.cos (Real.pi / r) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (by rw [div_le_iff₀ hr0]; nlinarith) (by positivity)
      rw [Real.cos_pi_div_six] at hlt1
      have hb1 : (3 : ℝ) < (2 * Real.cos (Real.pi / r)) ^ 2 := by nlinarith
      have hb2 : (2 * Real.cos (Real.pi / r)) ^ 2 < 4 := by nlinarith
      rw [hz] at hb1 hb2
      have e1 : (3 : ℤ) < z := by exact_mod_cast hb1
      have e2 : z < (4 : ℤ) := by exact_mod_cast hb2
      omega

namespace VerlindeCat

/-- **The fundamental object is not a line in disguise, for every `r ≥ 4`.** At `s = A⁻¹`, for
the number `A` of the path model with `r ≥ 4`, irreducible subrepresentations other than lines
occur for arbitrarily large numbers of strands in the spaces `Hom(Y, V^{⊗n})` of morphisms
from a simple object to a tensor power of the fundamental object: for `Y = W_1` and every odd
`n ≥ 3`. -/
theorem exists_isIrreducible_finrank_ne_one_fundamental (s : ℂˣ) {r : ℕ} (hr : 4 ≤ r)
    (hs : (s : ℂ) = (kauffmanA r)⁻¹) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ Y : VerlindeCat s, Simple Y ∧
      ∃ W : Subrepresentation (homRep ℂ Y (fundamental s) n),
        W.toRepresentation.IsIrreducible ∧ Module.finrank ℂ W.toSubmodule ≠ 1 := by
  have h2 : 2 ≤ r := by omega
  have h1 : 1 < r := by omega
  have hs' : IsPrimitiveRoot ((s : ℂ) ^ 4) r :=
    hs ▸ isPrimitiveRoot_kauffmanA_inv_pow_four (by omega)
  have ht := isTilting_weyl (s := s) h2 hs' h1
  obtain ⟨e⟩ := nonempty_homRep_weyl_equiv_sectorRep s h2 hs (2 * m + 2) (m := 1)
    (by omega) ht
  refine ⟨2 * m + 2 + 1, by omega, _, ?_,
    exists_isIrreducible_finrank_ne_one_of_equiv e.symm
      (exists_isIrreducible_finrank_ne_one_sectorRep_odd_two hr m)⟩
  rw [← weylSeq_eq h2 hs' h1 ht]
  exact simple_weylSeq h2 hs' 1 (by omega)

/-- **The square of the dimension of the fundamental object.** When `s ^ 4` is a primitive root
of unity of order `r ≥ 2`, the square of the Frobenius–Perron dimension `2 cos(π/r)` of the
fundamental object is an integer exactly when `r` is `2`, `3`, `4` or `6`. -/
theorem FPdim_fundamental_sq_ne_intCast_iff (s : ℂˣ) {r : ℕ} (hr : 2 ≤ r)
    (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) r) :
    (∀ z : ℤ, TensorCat.FPdim (fundamental s) ^ 2 ≠ z) ↔ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 6 := by
  rw [FPdim_fundamental hr hs]
  exact two_mul_cos_pi_div_sq_ne_intCast_iff hr

end VerlindeCat

end QuantumSl2
