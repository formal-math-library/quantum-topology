/-
The cells of the constant homomorphism at the unit category of the Deligne product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.ShortProofs.TuraevViro.ConstantTheory.Points

/-!
# The constant pseudofunctor at the unit category and its comparison cells

The constant pseudofunctor at the unit category, and the cells between powers of the unit category
that are identities at the pure tensors of the object `1`.

* `ShortProofs.TuraevViroConstant.constPseudofunctor`: this pseudofunctor.
-/

universe w₁ v₁ u₁ v u

open CategoryTheory Bicategory Limits TensorCat TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open CategoryTheory.FinSemisimpleLinCat
open CategoryTheory.FinSemisimpleLinCat.Deligne hiding unitCat one Line isLinearDense_one denseLeft
  pureLeft
open BordismPresentation.DeligneUnit

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ShortProofs.TuraevViroConstant

variable (k : Type) [Field k] [IsAlgClosed k] (M : SymMonBicat.{w₁, v₁, u₁})

/-- The constant pseudofunctor at the unit category. -/
abbrev constPseudofunctor : M.carrier ⥤ᵖ FinSemisimpleLinCat.{0, v, u} k where
  obj _ := unitCat.{v, u} k
  map _ := 𝟙 (unitCat.{v, u} k)
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 (unitCat.{v, u} k))).symm
  map₂_whisker_left _ := by intros; simp
  map₂_whisker_right _ _ := by simp
  map₂_associator _ _ _ := by
    dsimp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
  map₂_left_unitor _ := by
    dsimp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft
      | with_reducible apply EqAlong.whiskerRight
  map₂_right_unitor _ := by
    dsimp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
    refine EqAlong.ext (denseOnePoint k) ?_ ?_ <;>
    repeat' first
      | with_reducible exact eqAlong_id _ _
      | with_reducible exact eqAlong_refl _ _
      | with_reducible exact eqAlong_associator _ _ _ _
      | with_reducible exact eqAlong_associator_inv _ _ _ _
      | with_reducible exact eqAlong_leftUnitor _ _
      | with_reducible exact eqAlong_leftUnitor_inv _ _
      | with_reducible exact eqAlong_rightUnitor _ _
      | with_reducible exact eqAlong_rightUnitor_inv _ _
      | with_reducible apply EqAlong.comp
      | with_reducible apply EqAlong.whiskerLeft

/-- The source `(F, F) ⊠` of the comparison. -/
abbrev constSource : M.carrier × M.carrier ⥤ᵖ FinSemisimpleLinCat.{0, v, u} k :=
  ((constPseudofunctor.{w₁, v₁, u₁, v, u} k M).prod
    (constPseudofunctor.{w₁, v₁, u₁, v, u} k M)).comp (assocData.{0, v, u} k).tensor

/-- The target `F (⊗)` of the comparison. -/
abbrev constTarget : M.carrier × M.carrier ⥤ᵖ FinSemisimpleLinCat.{0, v, u} k :=
  M.monoidal.tensor.comp (constPseudofunctor.{w₁, v₁, u₁, v, u} k M)

/-- The naturality cell of the comparison: `(1 ⊠ 1) ≫ l ≅ l ≫ 1`. -/
def constChiCell :
    tensorHom (𝟙 (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k)) ≫ leftHom (unitCat.{v, u} k) ≅
      leftHom (unitCat.{v, u} k) ≫ 𝟙 (unitCat.{v, u} k) :=
  pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constChiCell : EqAlong (onePoint₂.{v, u} k) (constChiCell k).hom :=
  eqAlong_pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The naturality cell of the inverse comparison: `1 ≫ l⁻¹ ≅ l⁻¹ ≫ (1 ⊠ 1)`. -/
def constChiInvCell :
    𝟙 (unitCat.{v, u} k) ≫ leftInvHom (unitCat.{v, u} k) ≅
      leftInvHom (unitCat.{v, u} k) ≫ tensorHom (𝟙 (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k)) :=
  pureIso (denseOnePoint.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constChiInvCell : EqAlong (onePoint.{v, u} k) (constChiInvCell k).hom :=
  eqAlong_pureIso (denseOnePoint.{v, u} k) _ _

/-- The unit `1 ≅ l ≫ l⁻¹` at the unit category. -/
def constUnitCell :
    𝟙 (prodObj (unitCat.{v, u} k) (unitCat.{v, u} k)) ≅ leftHom (unitCat.{v, u} k) ≫ leftInvHom (unitCat.{v, u} k) :=
  pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constUnitCell : EqAlong (onePoint₂.{v, u} k) (constUnitCell k).hom :=
  eqAlong_pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The counit `l⁻¹ ≫ l ≅ 1` at the unit category. -/
def constCounitCell : leftInvHom (unitCat.{v, u} k) ≫ leftHom (unitCat.{v, u} k) ≅ 𝟙 (unitCat.{v, u} k) :=
  pureIso (denseOnePoint.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constCounitCell : EqAlong (onePoint.{v, u} k) (constCounitCell k).hom :=
  eqAlong_pureIso (denseOnePoint.{v, u} k) _ _

/-- The associativity cell at the unit category. -/
def constOmegaCell :
    tensorHom (leftHom (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k)) ≫ leftHom (unitCat.{v, u} k) ≫ 𝟙 (unitCat.{v, u} k) ≅
      assocHom (unitCat.{v, u} k) (unitCat.{v, u} k) (unitCat.{v, u} k) ≫
        tensorHom (𝟙 (unitCat.{v, u} k)) (leftHom (unitCat.{v, u} k)) ≫ leftHom (unitCat.{v, u} k) :=
  pureIso (denseOnePoint₃.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constOmegaCell : EqAlong (tens (onePoint₂.{v, u} k) (onePoint k)) (constOmegaCell k).hom :=
  eqAlong_pureIso (denseOnePoint₃.{v, u} k) _ _

/-- The left unit cell at the unit category. -/
def constGammaCell : leftHom (unitCat.{v, u} k) ≅
    tensorHom (𝟙 (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k)) ≫ leftHom (unitCat.{v, u} k) ≫ 𝟙 (unitCat.{v, u} k) :=
  pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constGammaCell : EqAlong (onePoint₂.{v, u} k) (constGammaCell k).hom :=
  eqAlong_pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The right unit cell at the unit category. -/
def constDeltaCell :
    tensorHom (𝟙 (unitCat.{v, u} k)) (𝟙 (unitCat.{v, u} k)) ≫ leftHom (unitCat.{v, u} k) ≫ 𝟙 (unitCat.{v, u} k) ≅
      rightHom (unitCat.{v, u} k) :=
  pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constDeltaCell : EqAlong (onePoint₂.{v, u} k) (constDeltaCell k).hom :=
  eqAlong_pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The braiding cell at the unit category. -/
def constBraidCell : braidHom (unitCat.{v, u} k) (unitCat.{v, u} k) ≫ leftHom (unitCat.{v, u} k) ≅
    leftHom (unitCat.{v, u} k) ≫ 𝟙 (unitCat.{v, u} k) :=
  pureIso (denseOnePoint₂.{v, u} k) _ _

/-- The cell is the identity at `1`. -/
theorem eqAlong_constBraidCell : EqAlong (onePoint₂.{v, u} k) (constBraidCell k).hom :=
  eqAlong_pureIso (denseOnePoint₂.{v, u} k) _ _

end ShortProofs.TuraevViroConstant
