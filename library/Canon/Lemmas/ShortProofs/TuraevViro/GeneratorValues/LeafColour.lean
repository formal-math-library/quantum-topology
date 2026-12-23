/-
The colour of a leaf is the colour of its disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere

/-!
# The colours of the leaves

A leaf of a tree sphere carries the right dual of the left dual of the colour of its disc.  The
identification with this colour which is used for the vertices of states makes it that colour,
in the centre.

## Main definitions

* `leafColourIso`: the identification.

## Main results

* `stateVertex_some`: the vertex of a disc through this identification.
* `comp_bendEquiv_leafColour`: the pairing of two leaves across a glued circle.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TensorCat
open TuraevViro.Excision (exists_discHom_rightDual_leftDual)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

omit [RigidCategory C] in
/-- Morphisms inverse beside the unit are inverse. -/
theorem comp_eq_id_of_whiskerRight_unit {A B : C} {f : A ⟶ B} {g : B ⟶ A}
    (h : f ▷ 𝟙_ C ≫ g ▷ 𝟙_ C = 𝟙 (A ⊗ 𝟙_ C)) : f ≫ g = 𝟙 A := by
  rw [← comp_whiskerRight, ← id_whiskerRight] at h
  exact (whiskerRight_iff _ _).1 h

/-- The colour of a leaf at a disc coloured `Z` is `Z`. -/
def leafColourIso (Z : DrinfeldCenter C) :
    (treeColour (some (ᘁZ : DrinfeldCenter C)) : DrinfeldCenter C) ≅ Z where
  hom := (exists_discHom_rightDual_leftDual (some Z)).choose_spec.choose
  inv := (exists_discHom_rightDual_leftDual (some Z)).choose
  hom_inv_id := DrinfeldCenter.hom_ext <| comp_eq_id_of_whiskerRight_unit
    ((exists_discHom_rightDual_leftDual (some Z)).choose_spec.choose_spec.2 (𝟙_ C))
  inv_hom_id := DrinfeldCenter.hom_ext <| comp_eq_id_of_whiskerRight_unit
    ((exists_discHom_rightDual_leftDual (some Z)).choose_spec.choose_spec.1 (𝟙_ C))

variable [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C]

/-- **The vertex of a disc**: the strand of the disc turned back and carried to the colour. -/
theorem stateVertex_some (Z : DrinfeldCenter C) {W : C}
    (φ : (DrinfeldCenter.forget C).obj (ᘁZ : DrinfeldCenter C) ⟶ W) :
    stateVertex k (some Z) φ =
      pivotalCoevaluation ((DrinfeldCenter.forget C).obj (ᘁZ : DrinfeldCenter C)) ≫
        ((DrinfeldCenter.forget C).map (leafColourIso Z).hom ⊗ₘ φ) := by
  have h : (discAdjunctEquiv k (some (ᘁZ : DrinfeldCenter C)) W).symm φ =
      pivotalCoevaluation ((DrinfeldCenter.forget C).obj (ᘁZ : DrinfeldCenter C)) ≫
        (((DrinfeldCenter.forget C).obj (ᘁZ : DrinfeldCenter C))ᘁ : C) ◁ φ := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    exact ((contractLeg_comp_whiskerLeft _ _ φ).trans ((congrArg (· ≫ φ)
      (contractLeg_pivotalEvaluation_pivotalCoevaluation _)).trans (Category.id_comp φ))).symm
  refine (congrArg (· ≫ _) h).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensorHom_def' _ φ).symm)

omit [PivotalCategoryB C] in
/-- **Two leaves across a glued circle**: the mate of a value under the evaluation, carried to
the colours of the leaves, is the bent value. -/
theorem comp_bendEquiv_leafColour (x : DrinfeldCenter C)
    {B B' : DrinfeldCenter C} (u : B ⟶ B')
    (φ : 𝟙_ (DrinfeldCenter C) ⟶
      (treeColour (some (ᘁx : DrinfeldCenter C)) : DrinfeldCenter C) ⊗ B) :
    (leafColourIso (xᘁ : DrinfeldCenter C)).hom ≫
        Pieces.bendEquiv k x B' (φ ≫ ((leafColourIso x).hom ⊗ₘ u)) =
      contractLeg (((leafColourIso (xᘁ : DrinfeldCenter C)).hom ⊗ₘ (leafColourIso x).hom) ≫
        ε_ x (xᘁ : DrinfeldCenter C)) φ ≫ u :=
  comp_bendEquiv _ _ u φ

end ShortProofs.TuraevViroExtended

end
