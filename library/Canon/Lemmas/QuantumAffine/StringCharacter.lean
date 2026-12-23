import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Module
import Canon.Lemmas.QuantumAffine.SlTwoSimple
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The q-character of a string for `𝔰𝔩₂`

The q-character of a Kirillov–Reshetikhin module of quantum affine `𝔰𝔩₂` is the chain of its
string. For the string `Y_b Y_{b q²}` it has three terms, one less than the product of the
q-characters of the two fundamental modules.

## Main statements

* `QuantumGroup.QuantumAffine.qCharacter_slTwo_string`.
* `QuantumGroup.QuantumAffine.exists_slTwo_string_two`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {q : ℂˣ}

/-- The q-character of a Kirillov–Reshetikhin module of `𝔰𝔩₂` is the sum over its chain. -/
theorem qCharacter_slTwo_string (hq : ¬ IsOfFinOrder q) {n : ℕ} {b : ℂˣ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine CartanDatum.slTwo q) V]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) V]
    (hV : IsKirillovReshetikhin CartanDatum.slTwo q V 0 n b) :
    qCharacter CartanDatum.slTwo q V = chainSum CartanDatum.slTwo q 0 n b := by
  have hC : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hχ := isStringCharacter_qCharacter hC hq hV
  refine sub_eq_zero.1 (eq_zero_of_forall_exists_neg (C := CartanDatum.typeA 1) hC hq
    (fun j => ?_) fun x hx => ?_)
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rw [map_sub]
    exact sub_eq_zero.2 ((hχ.screening 0).trans (screeningOperator_chainSum _ q 0 n b).symm)
  · have hmem : qCharacter CartanDatum.slTwo q V - chainSum CartanDatum.slTwo q 0 n b ∈
        supported ℤ ℤ (belowSet CartanDatum.slTwo q
          (stringExponent (qPow CartanDatum.slTwo q 0) 0 n b)
          (lastRoot CartanDatum.slTwo q 0 n b)) := by
      rw [← sub_sub_sub_cancel_right (qCharacter CartanDatum.slTwo q V) _
        (single (stringExponent (qPow CartanDatum.slTwo q 0) 0 n b) 1)]
      exact sub_mem hχ.below (chainSum_sub_single_mem _ q 0 n b)
    exact (isStrictlyRightNegative_of_mem_belowSet hC hq
      (hmem (Finsupp.mem_support_iff.2 hx))).exists_neg

/-- **The string of length two.** The simple module of `𝔰𝔩₂` with the highest monomial
`Y_b Y_{b q²}` has a q-character with the three terms `Y_b Y_{b q²}`,
`Y_b Y_{b q²} A_{b q³}⁻¹` and `Y_b Y_{b q²} A_{b q³}⁻¹ A_{b q}⁻¹`. -/
theorem exists_slTwo_string_two (hq : ¬ IsOfFinOrder q) (b : ℂˣ) :
    ∃ W : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) W ∧
      (∃ v : W, IsHighestLWeightVector CartanDatum.slTwo q W (fun _ =>
        (1 - Polynomial.C (b : ℂ) * Polynomial.X) *
          (1 - Polynomial.C ((b * q ^ 2 : ℂˣ) : ℂ) * Polynomial.X)) v) ∧
      qCharacter CartanDatum.slTwo q W =
        single (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1) 1 +
        single (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1 -
          aExponent CartanDatum.slTwo q 0 (b * q ^ 3)) 1 +
        single (Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1 -
          (aExponent CartanDatum.slTwo q 0 (b * q ^ 3) +
            aExponent CartanDatum.slTwo q 0 (b * q))) 1 := by
  obtain ⟨W, hW, v, hv⟩ := exists_slTwo_simple_highest hq {b, b * q ^ 2}
  have hprod : (({b, b * q ^ 2} : Multiset ℂˣ).map fun b : ℂˣ =>
      1 - Polynomial.C (b : ℂ) * Polynomial.X).prod =
      (1 - Polynomial.C (b : ℂ) * Polynomial.X) *
        (1 - Polynomial.C ((b * q ^ 2 : ℂˣ) : ℂ) * Polynomial.X) := by
    simp [Multiset.insert_eq_cons]
  rw [hprod] at hv
  refine ⟨W, hW, ⟨v, hv⟩, ?_⟩
  have hV : IsKirillovReshetikhin CartanDatum.slTwo q W 0 2 b := ⟨W.finite, W.typeOne, hW, v, by
    convert hv using 2 with z
    rw [if_pos (Subsingleton.elim z 0), krPolynomial, Finset.prod_range_succ,
      Finset.prod_range_one, qPow_slTwo]
    simp⟩
  have h1 : b * q ^ (2 * 1) * q = b * q ^ 3 := by rw [mul_assoc, ← pow_succ]
  have h0 : b * q ^ (2 * 0) * q = b * q := by simp
  have hs : stringExponent q (0 : Fin 1) 2 b =
      Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1 := by
    simp [stringExponent, Finset.sum_range_succ]
  rw [qCharacter_slTwo_string hq hV, chainSum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [chainExponent, rootString, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    qPow_slTwo, h0, h1, hs, add_zero]
  rw [sub_add_cancel, add_comm (single _ (1 : ℤ)), add_comm (single _ (1 : ℤ) + _), ← add_assoc]
  congr 3
  · abel
  · abel

end QuantumGroup.QuantumAffine
