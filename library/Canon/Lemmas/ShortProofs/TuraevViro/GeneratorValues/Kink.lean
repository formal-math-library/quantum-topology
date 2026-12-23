/-
The kink of an object of the Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.TensorCat.TwistedPairing
import Canon.StringNet.Loop
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.PivotalTwist

/-!
# A leg carried once around the other legs of its vertex

In the string nets of a spherical fusion category a vertex colour of an embedded disc has a leg
coloured by an object `y` of the Drinfeld centre in front of the sides of the disc.  Turning this
leg to the end of the word and bringing it back in front through the half-braiding is a positive
kink of the leg, that is the twist of `y`.

## Main results

* `ShortProofs.TuraevViroExtended.coevaluation_comp_twist_braiding`: the kink of a coevaluation in
  a ribbon category.
* `ShortProofs.TuraevViroExtended.turnEquiv_eq_twist_comp_halfBraiding`: turning the leg of a disc
  is the twist followed by the half-braiding.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Braided

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [RightRigidCategory A] [PivotalCategoryB A]

/-- In a ribbon category a coevaluation with a positive kink is that of the left duality. -/
theorem coevaluation_comp_twist_braiding
    (hθ : IsRibbon (pivotalTwist A pivotalIso pivotalIso_naturality)) (X : A) :
    η_ X (Xᘁ : A) ≫ (pivotalTwist A pivotalIso pivotalIso_naturality).hom.app X ▷ (Xᘁ : A) ≫
        (β_ X (Xᘁ : A)).hom = pivotalCoevaluation X := by
  let f : X ⟶ X := (pivotalTwist A pivotalIso pivotalIso_naturality).hom.app X
  have e : f ▷ (Xᘁ : A) ≫ (β_ X (Xᘁ : A)).hom = (β_ X (Xᘁ : A)).hom ≫ (Xᘁ : A) ◁ f :=
    BraidedCategory.braiding_naturality_left f _
  dsimp only [f] at e
  refine (congrArg (η_ X (Xᘁ : A) ≫ ·) e).trans ?_
  rw [
    ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X, pivotalCoevaluation]
  exact (coevaluation_comp_whiskerLeft_inv_of_hom_eq _ (pivotalIso X)
    (pivotalTwist_hom_app_comp_drinfeldMorphism A X).symm).symm

end Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The leg `y` of a vertex, turned to the end of the word, is the twist of `y` followed by the
half-braiding with the other legs. -/
theorem turnEquiv_eq_twist_comp_halfBraiding
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (y : DrinfeldCenter C) (B : C) (v : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj y ⊗ B) :
    turnEquiv ((DrinfeldCenter.forget C).obj y) B v =
      v ≫ (DrinfeldCenter.forget C).map
          ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app y) ▷ B ≫
        (DrinfeldCenter.halfBraiding y B).hom := by
  obtain ⟨g, rfl⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq
    (W' := (((DrinfeldCenter.forget C).obj y)ᘁ : C)) v
  have h := congrArg (DrinfeldCenter.forget C).map (coevaluation_comp_twist_braiding hθ y)
  rw [turnEquiv_coevaluation_comp]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  simp only [Functor.map_comp] at h
  erw [DrinfeldCenter.halfBraiding_naturality]
  have h' : η_ ((DrinfeldCenter.forget C).obj y) (((DrinfeldCenter.forget C).obj y)ᘁ : C) ≫
      (DrinfeldCenter.forget C).map
          ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app y) ▷
        (((DrinfeldCenter.forget C).obj y)ᘁ : C) ≫
        (DrinfeldCenter.halfBraiding y (((DrinfeldCenter.forget C).obj y)ᘁ : C)).hom =
      pivotalCoevaluation ((DrinfeldCenter.forget C).obj y) := h
  refine (congrArg (· ≫ g ▷ (DrinfeldCenter.forget C).obj y) h').symm.trans ?_
  simp only [Category.assoc]
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]

/-- The twist of the centre of a spherical fusion category of nonzero dimension is a ribbon
structure. -/
theorem isRibbon_pivotalTwist_centre (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
  (DrinfeldCenter.isModular_pivotalTwist k hC hdim).1.2

end ShortProofs.TuraevViroExtended
