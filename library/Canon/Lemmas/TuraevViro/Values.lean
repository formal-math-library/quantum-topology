/-
Values of the Turaev–Viro state sums at the lowest levels and on two small gluings.
-/
import Canon.Lemmas.TuraevViro.StateSum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Values of the Turaev–Viro state sums

The two state sums of any triangulation by glued tetrahedra at the levels where only the colouring
zero is summed (the level `2` for `turaevViro`, the level `3` for `turaevViroSO3`), and their values
on the doubled tetrahedron and on the rotated tetrahedron: at the level `3` for every unit `A` with
`[2] ≠ 0`, and at the level `5` at `A = 2` in the rational numbers.
-/

namespace TuraevViro

open QuantumGroup

namespace GluedTetrahedra

variable {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]

/-- At the level `2` the only colour is `0`, and the state sum of any triangulation is
`η₂^(2|V|)` with `η₂² = (A² - A⁻²)² / (-4)`. -/
theorem turaevViro_level_two (T : GluedTetrahedra M) (A : Kˣ) :
    T.turaevViro 2 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 2)) ^ Nat.card T.Vertex := by
  classical
  have h : T.admissibleColourings 2 = {fun _ => 0} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hc, -⟩
      funext e
      have := hc e
      omega
    · rintro rfl
      exact ⟨fun _ => Nat.zero_lt_one, fun x => by simp [sideColours, colour, Admissible]⟩
  rw [turaevViro, h, Finset.sum_singleton, kauffmanLinsWeight_zero, mul_one]
  norm_num

/-- At the level `3` the only even colour is `0`, and the `SO(3)` state sum of any triangulation
is `η'₃^(2|V|)` with `η'₃² = (A² - A⁻²)² / (-3)`. -/
theorem turaevViroSO3_level_three_eq (T : GluedTetrahedra M) (A : Kˣ) :
    T.turaevViroSO3 3 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-3)) ^ Nat.card T.Vertex := by
  classical
  have h : ((T.admissibleColourings 3).filter fun c => ∀ e, Even (c e)) = {fun _ => 0} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hc, -⟩, he⟩
      funext e
      have h1 := hc e
      have h2 := he e
      rw [Nat.even_iff] at h2
      omega
    · rintro rfl
      exact ⟨⟨fun _ => Nat.zero_lt_two, fun x => by simp [sideColours, colour, Admissible]⟩,
        fun _ => Even.zero⟩
  rw [turaevViroSO3, h, Finset.sum_singleton, kauffmanLinsWeight_zero, mul_one]
  norm_num

end GluedTetrahedra

open GluedTetrahedra

namespace doubledTetrahedron

variable {K : Type*} [Field K]

/-- The state sum at the level `3` of the doubled tetrahedron with the vertices `I` ideal: the
colouring zero has the weight `1` and the seven other admissible colourings have the weight
`[2]²`, so that `TV_3 = η₃^(2|V|) (1 + 7 [2]²)`, with `|V|` the number of the vertices that are not
ideal, for every `A` with `[2] ≠ 0`. -/
theorem turaevViro_level_three (A : Kˣ) (h : qInt (A ^ 2) 2 ≠ (0 : K)) (I : Fin 4 → Prop) :
    (doubledTetrahedron I).turaevViro 3 A =
      ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 3)) ^ Nat.card {a : Fin 4 // ¬ I a} *
        (1 + 7 * qInt (A ^ 2) 2 ^ 2) := by
  rw [turaevViro, Nat.card_congr (doubledTetrahedron.vertexEquiv I),
    doubledTetrahedron.sum_admissibleColourings_three]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    doubledTetrahedron.kauffmanLinsWeight_colouring, prod_tetEdge,
    doubledTetrahedron.coboundary_mk']
  have t0 : tet A 0 0 0 0 0 0 = 1 := by
    simp [tet, Fin.prod_univ_succ]
  have t1 : tet A 1 1 0 0 0 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t2 : tet A 1 0 1 0 1 0 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t3 : tet A 0 1 1 1 0 0 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t4 : tet A 0 1 1 0 1 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t5 : tet A 1 0 1 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t6 : tet A 1 1 0 1 1 0 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have t7 : tet A 0 0 0 1 1 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have h0 : theta A 0 0 0 = 1 := by
    simp [theta]
  have h1 : theta A 1 1 0 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h2 : theta A 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h3 : theta A 0 1 1 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have e3 : ∀ x : K, x ≠ 0 → x * x * x * (x * x) / (x * x * x) = x ^ 2 := fun x hx => by
    field_simp
  have e4 : ∀ x : K, x ≠ 0 → x * x * x * x * (x * x) / (x * x * x * x) = x ^ 2 := fun x hx => by
    field_simp
  simp [t0, t1, t2, t3, t4, t5, t6, t7, h0, h1, h2, h3]
  rw [e3 _ h, e4 _ h]
  ring

end doubledTetrahedron

namespace rotatedTetrahedron

variable {K : Type*} [Field K]

/-- The state sum at the level `3` of the rotated tetrahedron, one tetrahedron glued to itself
with one vertex and two edges: the admissible colourings are zero and `(1, 0)`, both of weight
`1`, so that `TV_3 = 2 η₃²`, for every `A` with `[2] ≠ 0`. -/
theorem turaevViro_level_three (A : Kˣ) (h : qInt (A ^ 2) 2 ≠ (0 : K)) :
    rotatedTetrahedron.turaevViro 3 A =
      2 * ((((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * 3)) := by
  rw [turaevViro, card_vertex, sum_admissibleColourings]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    rotatedTetrahedron.kauffmanLinsWeight_colouring]
  rw [if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  have h1 : tet A 1 0 1 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [tet, qFactorial, Finset.prod_range_succ, Fin.prod_univ_succ]
  have h2 : theta A 1 0 1 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h3 : theta A 1 1 0 = -qInt (A ^ 2) 2 := by
    simp [theta, qFactorial, Finset.prod_range_succ]
  have h4 : tet A 0 0 0 0 0 0 = 1 := by
    simp [tet, Fin.prod_univ_succ]
  have h5 : theta A 0 0 0 = 1 := by
    simp [theta]
  rw [h1, h2, h3, h4, h5]
  simp only [pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, zero_add, qInt_one]
  norm_num
  field_simp
  ring

/-- At `A = 2` in the rational numbers the state sum at the level `4` of the rotated tetrahedron
is `-225/64`: the admissible colourings are those with the colours `(0, 0)`, `(1, 0)`, `(1, 2)`
and `(2, 0)`, and `η₄² = -225/128`. -/
theorem turaevViro_level_four_rat :
    rotatedTetrahedron.turaevViro 4 (Units.mk0 (2 : ℚ) two_ne_zero) = -225 / 64 := by
  rw [turaevViro, card_vertex, sum_admissibleColourings]
  simp only [rotatedTetrahedron.kauffmanLinsWeight_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 2 = 1 from rfl,
    show Int.sign 3 = 1 from rfl]
  norm_num

/-- At `A = 2` in the rational numbers the `SO(3)` state sum at the level `4` of the rotated
tetrahedron is `-225/32`: the admissible colourings with even colours are those with the colours
`(0, 0)` and `(2, 0)`. -/
theorem turaevViroSO3_level_four_rat :
    rotatedTetrahedron.turaevViroSO3 4 (Units.mk0 (2 : ℚ) two_ne_zero) = -225 / 32 := by
  rw [turaevViroSO3, card_vertex, Finset.sum_filter, sum_admissibleColourings]
  simp only [forall_even_colouring, rotatedTetrahedron.kauffmanLinsWeight_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 3 = 1 from rfl]
  norm_num

/-- At `A = 2` in the rational numbers the state sum at the level `5` of the rotated tetrahedron
is `-3515805/131584`: the admissible colourings are those with the colours `(0, 0)`, `(1, 0)`,
`(1, 2)`, `(2, 0)`, `(2, 2)` and `(3, 0)`. -/
theorem turaevViro_level_five_rat :
    rotatedTetrahedron.turaevViro 5 (Units.mk0 (2 : ℚ) two_ne_zero) = -3515805 / 131584 := by
  rw [turaevViro, card_vertex, sum_admissibleColourings]
  simp only [rotatedTetrahedron.kauffmanLinsWeight_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 2 = 1 from rfl,
    show Int.sign 3 = 1 from rfl,
    show Int.sign 4 = 1 from rfl, hI]
  norm_num

/-- At `A = 2` in the rational numbers the `SO(3)` state sum at the level `5` of the rotated
tetrahedron is `-3330765/65792`: the admissible colourings with even colours are those with the
colours `(0, 0)`, `(2, 0)` and `(2, 2)`. -/
theorem turaevViroSO3_level_five_rat :
    rotatedTetrahedron.turaevViroSO3 5 (Units.mk0 (2 : ℚ) two_ne_zero) = -3330765 / 65792 := by
  rw [turaevViroSO3, card_vertex, Finset.sum_filter, sum_admissibleColourings]
  simp only [forall_even_colouring, rotatedTetrahedron.kauffmanLinsWeight_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false]
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [theta, tet, qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ,
    Units.val_zpow_eq_zpow_val, Fin.prod_univ_succ, show Int.sign 3 = 1 from rfl, hI]
  norm_num

end rotatedTetrahedron

end TuraevViro
