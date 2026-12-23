import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Rotate
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Cyclic lists of rationals modulo one

Two rationals with the same denominator and congruent numerators differ by an integer.  So lists
of rationals whose denominators and residues of numerators correspond under a rotation, or under a
rotation after a reflection, of the cycle of indices have fractional parts that are rotations of
one another, or of the reverse.

## Main results

* `Montesinos.fract_eq_of_modEq`
* `Montesinos.isRotated_map_fract`, `Montesinos.isRotated_reverse_map_fract`
-/

namespace Montesinos

/-- Rationals with one denominator and congruent numerators agree modulo one. -/
theorem fract_eq_of_modEq {x y : ℚ} (hd : y.den = x.den) (hn : y.num ≡ x.num [ZMOD x.den]) :
    Int.fract y = Int.fract x := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.1 hn
  refine Int.fract_eq_fract.2 ⟨-z, ?_⟩
  have hz' : (x.num : ℚ) - y.num = x.den * z := by exact_mod_cast hz
  rw [← Rat.num_div_den x, ← Rat.num_div_den y, hd, ← sub_div, Int.cast_neg,
    div_eq_iff (by exact_mod_cast x.den_nz)]
  linear_combination -hz'

variable {k : ℕ} [NeZero k] {r r' : List ℚ}

/-- Lists that correspond under a rotation of the indices. -/
theorem isRotated_map_fract (hr : r.length = k) (hr' : r'.length = k) (a : ZMod k)
    (h : ∀ i : ZMod k,
      (r'[i.val]'(i.val_lt.trans_eq hr'.symm)).den = (r[(a + i).val]'((a + i).val_lt.trans_eq hr.symm)).den ∧
      (r'[i.val]'(i.val_lt.trans_eq hr'.symm)).num ≡ (r[(a + i).val]'((a + i).val_lt.trans_eq hr.symm)).num
        [ZMOD (r[(a + i).val]'((a + i).val_lt.trans_eq hr.symm)).den]) :
    (r.map Int.fract).IsRotated (r'.map Int.fract) := by
  refine ⟨a.val, List.ext_getElem (by simp [hr, hr']) fun m h1 h2 => ?_⟩
  have hm : m < k := by simpa [hr'] using h2
  rw [List.getElem_rotate]
  simp only [List.length_map, List.getElem_map, hr]
  obtain ⟨hd, hn⟩ := h (m : ZMod k)
  simp only [ZMod.val_natCast_of_lt hm] at hd hn
  have e : (m + a.val) % k = (a + (m : ZMod k)).val := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hm, add_comm]
  simp only [e]
  exact (fract_eq_of_modEq hd hn).symm

/-- Lists that correspond under a reflection of the indices. -/
theorem isRotated_reverse_map_fract (hr : r.length = k) (hr' : r'.length = k) (a : ZMod k)
    (h : ∀ i : ZMod k,
      (r'[i.val]'(i.val_lt.trans_eq hr'.symm)).den = (r[(a - i - 1).val]'((a - i - 1).val_lt.trans_eq hr.symm)).den ∧
      (r'[i.val]'(i.val_lt.trans_eq hr'.symm)).num ≡ (r[(a - i - 1).val]'((a - i - 1).val_lt.trans_eq hr.symm)).num
        [ZMOD (r[(a - i - 1).val]'((a - i - 1).val_lt.trans_eq hr.symm)).den]) :
    (r.map Int.fract).reverse.IsRotated (r'.map Int.fract) := by
  refine ⟨(-a).val, List.ext_getElem (by simp [hr, hr']) fun m h1 h2 => ?_⟩
  have hm : m < k := by simpa [hr'] using h2
  rw [List.getElem_rotate, List.getElem_reverse]
  simp only [List.length_reverse, List.length_map, List.getElem_map, hr]
  obtain ⟨hd, hn⟩ := h (m : ZMod k)
  simp only [ZMod.val_natCast_of_lt hm] at hd hn
  have e : k - 1 - (m + (-a).val) % k = (a - (m : ZMod k) - 1).val := by
    have hlt := Nat.mod_lt (m + (-a).val) (NeZero.pos k)
    have hlt' : k - 1 - (m + (-a).val) % k < k := by omega
    rw [← ZMod.val_natCast_of_lt hlt']
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (NeZero.one_le (n := k)), ZMod.natCast_self,
      ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  simp only [e]
  exact (fract_eq_of_modEq hd hn).symm

end Montesinos
