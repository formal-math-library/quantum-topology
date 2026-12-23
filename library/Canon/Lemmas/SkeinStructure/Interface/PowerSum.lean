/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedAnnulus

/-!
# The power sum as a combination of closed curves

## Main statements

* `SkeinStructure.powerSum_eq_smul_sum`: `P_k` is the sum of the `A_(i,j)` divided by `[k]`.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K]

/-- `P_k` is the sum over `i + j + 1 = k` of the curves `A_(i,j)`, divided by `[k]`. -/
theorem powerSum_eq_smul_sum (v s : Kˣ) (k : ℕ) :
    powerSum v s k = (QuantumGroup.qInt s (k : ℤ))⁻¹ •
      ∑ i ∈ Finset.range k, closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (crossingWord k i) :=
  rfl

end SkeinStructure

end
