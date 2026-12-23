/-
Modified trace, integral and twisted automorphisms on the rational lines in a single degree.
-/
import Canon.Lemmas.Lyubashenko.RationalLine
import Canon.ModifiedTrace
import Canon.TensorCat.DualCoendMul
import Canon.TensorCat.ThreeModular

/-!
# The trace and the integrals on lines

## Main results

* `Lyubashenko.RationalLine.isRightTrace`: reading the scalar is a modified trace.
* `Lyubashenko.RationalLine.exists_integral`: every morphism to the coend is a two-sided integral.
* `Lyubashenko.RationalLine.not_isRibbon_twoTwist`: the scalar `2` is not a twist.
-/

open CategoryTheory MonoidalCategory CategoryTheory.SphericalStructureSanity

noncomputable section

namespace Lyubashenko.RationalLine

/-- A negated morphism has the negated scalar. -/
@[simp]
theorem v_neg {X Y : Line} (f : X ⟶ Y) : v (-f) = -v f := rfl

/-- A right mate keeps the scalar. -/
@[simp]
theorem v_rightMate {X Y : Line} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp [rightAdjointMate]

/-- Lines with the identity twist are a ribbon category. -/
theorem isRibbon : TensorCat.IsRibbon (Iso.refl (𝟭 Line)) :=
  ⟨fun X Y => hom_ext (by simp), fun X => hom_ext (by simp)⟩

/-- Reading the scalar is a modified trace on the projectives. -/
theorem isRightTrace :
    ModifiedTrace.IsRightTrace (Iso.refl (𝟭 Line)) (isProjective Line) scalarForm := by
  refine ⟨isRibbon, ⟨⟨fun _ _ => projective _⟩, fun _ _ _ => ⟨projective _, projective _⟩⟩,
    fun V W f g => ?_, fun V W h f => ?_⟩
  · show v (f ≫ g) = v (g ≫ f)
    simp [mul_comm]
  · show v f = v (ModifiedTrace.rightPartialTrace _ W f)
    simp [ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation]

/-- The morphism of scalar `1` multiplies the coend. -/
theorem isDualCoendMul :
    TensorCat.IsDualCoendMul (𝟭 Line) isDualCoend (λ_ (𝟙_ Line)).hom :=
  fun L M => ⟨hom_ext (by
    simp [legs, TensorCat.dualCoendBraidLM, leftDualTensorIso, leftDualIso, leftAdjointMate]
    change (1 : ℚ) = v (_ ≫ _)
    simp [monoidalComp]
    exact (v_id _).symm), hom_ext (by
    simp [legs, TensorCat.dualCoendBraidML, leftDualTensorIso, leftDualIso, leftAdjointMate]
    change (1 : ℚ) = v (_ ≫ _)
    simp [monoidalComp]
    exact (v_id _).symm)⟩

/-- The identity of the unit is the counit of the coend. -/
theorem isCoendCounit :
    TensorCat.IsCoendCounit (𝟭 Line) (𝟙_ Line) legs (𝟙 _) :=
  ⟨isDualCoend, fun X => hom_ext (by simp [legs])⟩

/-- Every morphism to the coend is a two-sided integral. -/
theorem exists_integral (Λ : 𝟙_ Line ⟶ 𝟙_ Line) :
    ∃ (m : 𝟙_ Line ⊗ 𝟙_ Line ⟶ 𝟙_ Line) (ε : 𝟙_ Line ⟶ 𝟙_ Line),
      TensorCat.IsDualCoendMul (𝟭 Line) isDualCoend m ∧
        TensorCat.IsCoendCounit (𝟭 Line) (𝟙_ Line) legs ε ∧
          TensorCat.IsTwoSidedIntegral m ε Λ :=
  ⟨_, _, isDualCoendMul, isCoendCounit, hom_ext (by simp), hom_ext (by simp)⟩

/-- The automorphism of scalar `2` of every line. -/
def twoTwist : 𝟭 Line ≅ 𝟭 Line :=
  NatIso.ofComponents
    (fun X =>
      { hom := ofEq rfl 2
        inv := ofEq rfl 2⁻¹
        hom_inv_id := hom_ext (by simp)
        inv_hom_id := hom_ext (by simp) })
    fun f => hom_ext (by simp [mul_comm])

/-- The scalar `2` is not a twist. -/
theorem not_isRibbon_twoTwist : ¬ TensorCat.IsRibbon twoTwist := by
  intro h
  have e := congrArg v (h.1 (𝟙_ Line) (𝟙_ Line))
  simp [twoTwist] at e

end Lyubashenko.RationalLine

end
