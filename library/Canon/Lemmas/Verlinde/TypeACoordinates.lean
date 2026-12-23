/-
The alternants of type A as determinants.
-/
import Canon.Lemmas.QuantumGroup.LevelArithmetic
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Lemmas.Verlinde.AlcoveComplex.Characters

/-!
# The alternants of type `A` at a level

In type `A_n` a weight is given by `N = n + 1` coordinates up to a common translation, and the Weyl
group permutes them.  So the alternating sum of the characters `exp (2πi (w x, y) / ℓ)` over the
Weyl group is a determinant of exponentials of products of coordinates, in the coordinates with
sum `0`.

## Main results

* `Verlinde.AlcoveComplex.scaledWeightForm_typeAWeight_eq`: the form in coordinates.
* `Verlinde.AlcoveComplex.character_typeAWeight`: the characters in coordinates.
* `Verlinde.AlcoveComplex.alternant_typeAWeight`: the alternants as determinants.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum Finset

variable {n : ℕ}

/-- The form of two weights in coordinates with sum `0`. -/
theorem scaledWeightForm_typeAWeight_eq (f g : Fin (n + 1) → ℤ) :
    ((typeA n).scaledWeightForm (typeAWeight n f) (typeAWeight n g) : ℂ) =
      (n + 1 : ℕ) * ∑ i, ((f i : ℂ) - (∑ j, (f j : ℂ)) / (n + 1 : ℕ)) *
        ((g i : ℂ) - (∑ j, (g j : ℂ)) / (n + 1 : ℕ)) := by
  have hN : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  rw [scaledWeightForm_typeAWeight]
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast at hN ⊢
  field_simp
  ring

/-- The character of two weights in coordinates with sum `0`. -/
theorem character_typeAWeight (hn : 1 ≤ n) (ℓ : ℕ) (f g : Fin (n + 1) → ℤ) :
    character (typeA n) ℓ (typeAWeight n f) (typeAWeight n g) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, ((f i : ℂ) - (∑ j, (f j : ℂ)) / (n + 1 : ℕ)) *
        ((g i : ℂ) - (∑ j, (g j : ℂ)) / (n + 1 : ℕ))) / ℓ) := by
  have hN : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  rw [character, scaledWeightForm_typeAWeight_eq, index_typeA,
    (isSimple_typeA hn).rootNorm_highestRoot, typeA_lacingNumber hn]
  congr 1
  push_cast at hN ⊢
  field_simp

/-- **The alternants of type `A`** are determinants of exponentials in the coordinates with sum
`0`. -/
theorem alternant_typeAWeight (hn : 1 ≤ n) (ℓ : ℕ) {f : Fin (n + 1) → ℤ} (hf : StrictAnti f)
    (g : Fin (n + 1) → ℤ) :
    alternant (typeA n) ℓ (typeAWeight n f) (typeAWeight n g) =
      (Matrix.of fun i j : Fin (n + 1) => Complex.exp (2 * Real.pi * Complex.I *
        (((f i : ℂ) - (∑ j, (f j : ℂ)) / (n + 1 : ℕ)) *
          ((g j : ℂ) - (∑ j, (g j : ℂ)) / (n + 1 : ℕ))) / ℓ)).det := by
  rw [← lift_weylAlternant (isSimple_typeA hn), weylAlternant_typeAWeight hf, typeAAlternant,
    map_sum, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
  congr 1
  refine (character_typeAWeight hn ℓ (f ∘ σ) g).trans ?_
  rw [show ∑ j, (((f ∘ σ) j : ℤ) : ℂ) = ∑ j, (f j : ℂ) from Equiv.sum_comp σ fun j => (f j : ℂ)]
  simp only [Matrix.of_apply, ← Complex.exp_sum, Function.comp_apply, mul_sum, sum_div]

end Verlinde.AlcoveComplex

end
