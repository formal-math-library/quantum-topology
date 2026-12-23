/-
Complex structures on the fields over a slice away from its cores.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients
import Canon.Lemmas.SeibergWitten.VortexSurface.PairTurn

/-!
# Fields of multiplications from the right

Multiplication from the right by two unit fields is a complex structure on the fields over a slice.
We multiply it with a function, so that it can be joined with other structures where this function
is not one.

## Main definition

* `SeibergWitten.VortexSurface.turnField`: the field of linear maps.

## Main results

* `SeibergWitten.VortexSurface.turnField_sliceSymbol`: it commutes with the symbol of the equations.
* `SeibergWitten.VortexSurface.turnField_turnField`: **its square.**
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Multiplication from the right by two vectors. -/
private def turnMap (v n : Fin 3 → ℝ) : SpinorPair →L[ℝ] SpinorPair :=
  let R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    (R (imQ v)).prodMap (R (imQ n)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {c : Y → ℝ} {v n : Y → Fin 3 → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)

include hc hv hn in
private theorem contMDiff_smul_turnMap :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y => c y • turnMap (v y) (n y) := by
  have h1 {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y =>
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (v y)) :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ∘L imQCLM).contMDiff.comp hv
  exact hc.smul (contMDiff_const.clm_comp (((h1 hv).clm_prodMap (h1 hn)).clm_comp contMDiff_const))

/-- **Multiplication from the right** by the fields `v` and `n`, times the function `c`. -/
def turnField : C(Y, SpinorPair →L[ℝ] SpinorPair) :=
  ⟨fun y => c y • turnMap (v y) (n y), (contMDiff_smul_turnMap hc hv hn).continuous⟩

theorem turnField_apply (y : Y) (p : SpinorPair) :
    turnField hc hv hn y p = c y • turnPair (v y) (n y) p := rfl

theorem contMDiff_turnField :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (turnField hc hv hn) :=
  contMDiff_smul_turnMap hc hv hn

/-- The symbol of the equations acts from the left. -/
theorem turnField_sliceSymbol (i : Fin 3) (y : Y) (p : SpinorPair) :
    turnField hc hv hn y (sliceSymbol i p) = sliceSymbol i (turnField hc hv hn y p) := by
  rw [turnField_apply, turnField_apply, map_smul]
  exact congrArg _ (pair_ext (mul_assoc _ _ _) ((neg_mul _ _).trans
    (congrArg _ (mul_assoc _ _ _))))

theorem inner_turnField (y : Y) (p q : SpinorPair) :
    ⟪turnField hc hv hn y p, q⟫ = -⟪p, turnField hc hv hn y q⟫ := by
  rw [turnField_apply, turnField_apply, real_inner_smul_left, real_inner_smul_right, inner_turnPair,
    mul_neg]

/-- Where `c` is one this is a complex structure. -/
theorem turnField_turnField {χ : Y → ℝ} (hχ : ∀ y, c y ^ 2 + χ y ^ 2 = 1)
    (h : ∀ y, c y ≠ 0 → v y ⬝ᵥ v y = 1 ∧ n y ⬝ᵥ n y = 1) (y : Y) (p : SpinorPair) :
    turnField hc hv hn y (turnField hc hv hn y p) = (χ y ^ 2 - 1) • p := by
  have h1 : χ y ^ 2 - 1 = -(c y * c y) := by linear_combination hχ y
  rw [turnField_apply hc hv hn y p, map_smul, turnField_apply, smul_smul, h1]
  rcases eq_or_ne (c y) 0 with h0 | h0
  · rw [h0, mul_zero, neg_zero, zero_smul, zero_smul]
  · rw [turnPair_turnPair (h y h0).1 (h y h0).2, smul_neg, neg_smul]

end SeibergWitten.VortexSurface
