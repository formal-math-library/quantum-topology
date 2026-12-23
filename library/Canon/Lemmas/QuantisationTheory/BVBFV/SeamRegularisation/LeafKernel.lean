/-
The kernel on pairs of two families of forms of complementary degrees.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedData

/-!
# The kernel of two families of forms

For forms `χ r` of degree `deg r` and `χ' r` of the complementary degree the kernel is
`∑ (-1) ^ (n + (n + 1) deg r) π₁*χ r ∧ π₂*χ' r`, the differential of a propagator with these
representatives.

## Main definitions

* `QuantisationTheory.BVBFV.leafKernel`: the kernel.

## Main results

* `QuantisationTheory.BVBFV.leafKernel_apply`: its values.
* `QuantisationTheory.BVBFV.joinedDegree_le`: the degrees of joined representatives.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold.LocalCohomology _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type*} [Fintype ι] (deg : ι → ℕ)
  (hdeg : ∀ r, deg r ≤ n + 1)
  (χ : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ)
  (χ' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ)

/-- **The kernel of two families of forms.** -/
def leafKernel : P.PairForm (n + 1) :=
  ∑ r, (-1 : ℝ) ^ (n + (n + 1) * deg r) •
    castForm (Nat.add_sub_cancel' (hdeg r)) (externalWedge (χ r) (χ' r))

/-- Its values. -/
theorem leafKernel_apply (x : P.M × P.M)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    leafKernel deg hdeg χ χ' x w =
      ∑ r, (-1) ^ (n + (n + 1) * deg r) * crossValue (χ r x.1) (χ' r x.2) w := by
  simp only [leafKernel, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ => congrArg _
    (crossValue_eq_externalWedge (Nat.add_sub_cancel' (hdeg r)) (χ r) (χ' r) x w).symm

omit [Fintype ι] in
/-- The degrees of joined representatives are at most the dimension. -/
theorem joinedDegree_le {P₁ P₂ : PolarisedManifold n} {gf₁ : GaugeFixing P₁}
    {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
    (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) : joinedDegree c₁ c₂ R ≤ n + 1 := by
  rcases R with R | R <;> exact Nat.lt_succ_iff.1 R.1.isLt

end QuantisationTheory.BVBFV
