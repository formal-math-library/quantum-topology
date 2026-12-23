/-
The embeddings of the two parts of a fused interval along a collapse.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightTwist
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells

/-!
# Embeddings along a collapse

In the coordinate `t` of a fusion with an identity defect the two parts of the standard interval lie
at `t - 1 / 3` and `t + 1 / 3`. A collapse `Φ` of the gap between them, left or right, carries both
into the standard interval by its own values. So the homomorphisms along a collapse, which are given
on the two parts, are the isomorphisms that the quasi-identities twist by.

## Main results

* `Supplements.ConformalNets.leftCollapse_white`, `Supplements.ConformalNets.leftCollapse_part`:
  the values of a left collapse.
* `Supplements.ConformalNets.rightCollapse_part`,
  `Supplements.ConformalNets.rightCollapse_black`: the values of a right collapse.
* `Supplements.ConformalNets.isLeftCollapseIso`,
  `Supplements.ConformalNets.isRightCollapseIso`: the homomorphisms along them.
-/

open ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {Φ : ℝ → ℝ} {O : FieldTheoryResults.ConformalNets.Operations} {A B : FiniteNet} {D : Defect A B}

section Left

variable (hΦ : Sector.IsLeftCollapse Φ)

/-- A left collapse on the part of the identity defect, which is white. -/
theorem leftCollapse_white (t) :
    (((isGapCollapse_of_isLeftCollapse hΦ).1.standardEmb.compWhite standard.leftUnit).toFun t : ℝ) =
      Φ (t - 1 / 3) := by
  show Φ (1 * (t : ℝ) + -(2 / 3) + 1 / 3) = _
  ring_nf

/-- A left collapse on the part of the other defect. -/
theorem leftCollapse_part (t) :
    (((isGapCollapse_of_isLeftCollapse hΦ).1.standardEmb.comp standard.rightIncl).toFun t : ℝ) =
      Φ (t + 1 / 3) :=
  rfl

/-- The homomorphism along a left collapse is its isomorphism. -/
theorem isLeftCollapseIso {σ}
    (h : IsCollapseHom (O.fusion (Defect.identity A) D) (isGapCollapse_of_isLeftCollapse hΦ) σ) :
    IsLeftCollapseIso O Φ D σ :=
  ⟨h.1, _, _, ⟨leftCollapse_white hΦ, leftCollapse_part hΦ⟩, h.2⟩

end Left

section Right

variable (hΦ : Sector.IsRightCollapse Φ)

/-- A right collapse on the part of the first defect. -/
theorem rightCollapse_part (t) :
    (((isGapCollapse_of_isLeftCollapse hΦ).1.mirror.standardEmb.comp standard.leftIncl).toFun t :
      ℝ) = Φ (t - 1 / 3) := by
  show - -Φ (-(-(t : ℝ) + 1 / 3)) = _
  ring_nf

/-- A right collapse on the part of the identity defect, which is black. -/
theorem rightCollapse_black (t) :
    (((isGapCollapse_of_isLeftCollapse hΦ).1.mirror.standardEmb.compBlack
      standard.rightUnit).toFun t : ℝ) = Φ (t + 1 / 3) := by
  show - -Φ (-(-(1 * (t : ℝ) + 2 / 3) + 1 / 3)) = _
  ring_nf

/-- The homomorphism along a right collapse is its isomorphism. -/
theorem isRightCollapseIso {σ} (h : IsMirroredCollapseHom (O.fusion D (Defect.identity B))
      (isGapCollapse_of_isLeftCollapse hΦ) σ) : IsRightCollapseIso O Φ D σ :=
  ⟨h.1, _, _, ⟨rightCollapse_part hΦ, rightCollapse_black hΦ⟩, h.2⟩

end Right

end Supplements.ConformalNets

end
