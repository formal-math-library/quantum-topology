/-
The power sum of order two as a combination of a closed braid and the square of the core.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Juxtapose
import Canon.Lemmas.SkeinStructure.Interface.PowerSum

/-!
# The power sum of order two

In the skein of the annulus `[2] P_2` is the sum of the closures of `σ₁` and of its inverse.  The
crossing relation between them, the closure of the trivial braid being the square of the core,
gives `[2] P_2 = 2 cl σ₁ - (s - s⁻¹) P_1²`.

## Main results

* `SkeinStructure.powerSum_one`: `P_1` is the core.
* `SkeinStructure.qInt_smul_powerSum_two`: the value of `[2] P_2` in closures.
* `SkeinStructure.qInt_smul_map_powerSum_two`: its image under a homomorphism of algebras, such as
  decoration of a curve.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The first power sum is the core of the annulus. -/
theorem powerSum_one :
    powerSum v s 1 = closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
      (n := 1) [] := by
  simp [powerSum_eq_smul_sum, QuantumGroup.qInt, crossingWord]

/-- `[2] P_2` is the sum of the two closed curves winding twice. -/
theorem qInt_smul_powerSum_two (h : QuantumGroup.qInt s 2 ≠ (0 : K)) :
    QuantumGroup.qInt s 2 • powerSum v s 2 =
      closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
          (n := 2) [((0 : Fin (2 - 1)), false)] +
        closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
          (n := 2) [((0 : Fin (2 - 1)), true)] := by
  rw [powerSum_eq_smul_sum, smul_smul]
  norm_num
  rw [mul_inv_cancel₀ h, one_smul, Finset.sum_range_succ, Finset.sum_range_one]
  rfl

variable {A : Type*} [Ring A] [Algebra K A]

/-- `[2] P_2` in terms of the closure of `σ₁` and of the core, mapped by a homomorphism, given
the crossing relation. -/
theorem qInt_smul_map_powerSum_two (h : QuantumGroup.qInt s 2 ≠ (0 : K))
    (φ : AnnulusAlgebra v s →ₐ[K] A)
    (hswitch : φ (closure _ _ _ (n := 2) [((0 : Fin (2 - 1)), true)]) -
        φ (closure _ _ _ (n := 2) [((0 : Fin (2 - 1)), false)]) =
      ((s : K) - ↑s⁻¹) • φ (closure _ _ _ (n := 2) [])) :
    QuantumGroup.qInt s 2 • φ (powerSum v s 2) =
      φ (closure _ _ _ (n := 2) [((0 : Fin (2 - 1)), true)]) +
        φ (closure _ _ _ (n := 2) [((0 : Fin (2 - 1)), true)]) -
        ((s : K) - ↑s⁻¹) • (φ (powerSum v s 1) * φ (powerSum v s 1)) := by
  have hpair : closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
      (n := 2) [] = powerSum v s 1 * powerSum v s 1 := by
    rw [powerSum_one, ← AnnulusClosure.closure_juxtapose]
    rfl
  rw [← map_smul, qInt_smul_powerSum_two v s h, ← map_mul, ← hpair, ← hswitch, map_add]
  abel

end SkeinStructure

end
