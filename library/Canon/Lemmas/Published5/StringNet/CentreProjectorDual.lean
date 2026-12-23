import Canon.Lemmas.Published5.StringNet.CentreProjector

/-!
# The projector of an object of the centre with the loops in the dual colours

The projector to an object of the Drinfeld centre is a weighted sum of loops in all simple colours.
The loop depends on its colour only up to isomorphism, and the dual of a simple object is simple of
the same dimension, so the same projector comes of the loops in the dual colours.

## Main results

* `Published5.StringNet.centreLoop_eq_of_iso`: the loops in isomorphic colours are equal.
* `Published5.StringNet.centreProjector_eq_dual`: the projector as the sum over the dual colours.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat

noncomputable section

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : CircleValue C} {Y : DrinfeldCenter C}
  (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y)

omit [IsSpherical C] in
/-- The loops around the annulus in isomorphic colours are equal. -/
theorem centreLoop_eq_of_iso {Z W : C} (e : Z ≅ W) : centreLoop k v Z = centreLoop k v W :=
  congrArg (cutAnnulus k (isUnitCentral_of_isFusion k C) V V).symm (Tube.crossLoop_eq_of_iso k v e)

/-- **The projector to an object of the Drinfeld centre, with the loops in the duals of the simple
colours.** -/
theorem centreProjector_eq_dual :
    centreProjector k v = (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ •
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • centreLoop k v (i.outᘁ : C) := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  refine congrArg (_ • ·) ?_
  refine (finsum_comp_equiv (SimpleClass.dual_involutive k).toPerm).symm.trans
    (finsum_congr fun i => ?_)
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k i
  have e : (SimpleClass.dual k i).out ≅ (i.outᘁ : C) := rightDualIso p inferInstance
  change PivotalCategoryB.scalarDim k (SimpleClass.dual k i).out •
    centreLoop k v (SimpleClass.dual k i).out = _
  rw [centreLoop_eq_of_iso k v e, PivotalCategoryB.scalarDim_eq_of_iso k e,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit]

end Published5.StringNet
