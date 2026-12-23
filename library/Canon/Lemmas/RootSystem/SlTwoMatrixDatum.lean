import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Canon.Lemmas.LinearAlgebra.SmallCartanMatrix
import Canon.Lemmas.RootSystem.SlTwoDatum
import Mathlib.Tactic.FinCases

/-!
# The root datum of `SL₂` of type `A₁`

The root datum of the Cartan matrix `(2)` on the lattices `X = Y = ℤ`, paired by
multiplication, with the simple root `2` and the simple coroot `1`; its dominant weights are
the natural numbers.
-/

namespace Matrix.RootDatum

/-- The root datum of `SL₂`: `X = Y = ℤ` paired by multiplication, `α = 2` and `α^∨ = 1`. -/
def slTwo : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).RootDatum ℤ ℤ where
  isGeneralizedCartan := isGeneralizedCartan_a1
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair := RootDatumSl2.isPerfPair_mul_int
  simpleRoot _ := 2
  simpleCoroot _ := 1
  injective_simpleRoot _ _ _ := Subsingleton.elim _ _
  injective_simpleCoroot _ _ _ := Subsingleton.elim _ _
  pairing_simpleCoroot_simpleRoot i j := by fin_cases i; fin_cases j; rfl

/-- The simple root of `SL₂` is `2`. -/
theorem slTwo_simpleRoot (i : Fin 1) : slTwo.simpleRoot i = 2 :=
  rfl

/-- The dominant weights of `SL₂` are the integers that are not negative. -/
theorem mem_dominantWeights_slTwo (n : ℤ) : n ∈ slTwo.dominantWeights ↔ 0 ≤ n := by
  constructor
  · intro h
    have h0 : 0 ≤ (1 : ℤ) * n := h 0
    rwa [one_mul] at h0
  · intro h i
    have h0 : 0 ≤ (1 : ℤ) * n := by rwa [one_mul]
    exact h0

/-- The dominant weight `n` of `SL₂`, for a natural number `n`. -/
def slTwoWeight (n : ℕ) : slTwo.dominantWeights :=
  ⟨n, (mem_dominantWeights_slTwo n).2 (Int.natCast_nonneg n)⟩

/-- The dominant weight `slTwoWeight n` is the integer `n`. -/
theorem coe_slTwoWeight (n : ℕ) : (slTwoWeight n : ℤ) = n :=
  rfl

end Matrix.RootDatum
