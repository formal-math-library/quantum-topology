import Canon.NumberTheory.ClassField.MaximalAbelian
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Algebraic.Integral

open scoped IntermediateField

namespace Rat

/-- For `p ∤ m`, the `m`-th cyclotomic field `ℚ(ζ_m)` lies in `ℚ^{ab,p}`. -/
theorem adjoin_primitiveRoot_le_maximalAbelianExtensionUnramifiedAt (p m : ℕ) [Fact p.Prime]
    [NeZero m] (hm : ¬ p ∣ m) {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ m) :
    ℚ⟮ζ⟯ ≤ maximalAbelianExtensionUnramifiedAt p := by
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) :=
    Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic ℚ)
  have : IsCyclotomicExtension {m} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {m} ℚ _
  have : NumberField ℚ⟮ζ⟯ := IsCyclotomicExtension.numberField {m} ℚ _
  have : IsAbelianGalois ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.isAbelianGalois {m} ℚ _
  refine le_iSup_of_le ℚ⟮ζ⟯ (le_iSup_of_le inferInstance (le_iSup_of_le inferInstance
    (le_iSup_of_le (fun P _ _ => ?_) le_rfl)))
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p _ P hm

/-- For an odd prime `p`, `ℚ^{ab,p}` is a nontrivial extension of `ℚ` (it contains `ℚ(i)`). -/
theorem maximalAbelianExtensionUnramifiedAt_ne_bot (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    maximalAbelianExtensionUnramifiedAt p ≠ ⊥ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) 4
  have h4 : ¬ p ∣ 4 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1
      ((Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h))
    exact hp this
  intro hbot
  have hmem : ζ ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    hbot ▸ adjoin_primitiveRoot_le_maximalAbelianExtensionUnramifiedAt p 4 h4 hζ
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 hmem
  have h1 : r ^ 4 = 1 := (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    (by rw [map_pow, hr, hζ.pow_eq_one, map_one])
  have h2 : r ^ 2 ≠ 1 := fun h => hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
    (by rw [← hr, ← map_pow, h, map_one])
  have : (r ^ 2 - 1) * (r ^ 2 + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h2 (by linarith)
  · nlinarith [sq_nonneg r]

end Rat
