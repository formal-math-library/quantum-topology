import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TensorCat.GRibbon

/-!
# The self-duality of the crossed twist is natural

* `BraidedGCrossed.crossedTwist_eq_rightPartialTrace`: the twist is a partial trace of the crossed
  self-braiding.
* `BraidedGCrossed.crossedTwist_naturality`: the twist is natural.
* `BraidedGCrossed.dualTwist`: the twist of `T_g(Xᘁ)`, carried back to `Xᘁ`; it is natural.
* `BraidedGCrossed.dualTwist_whiskerRight_evaluation_of_cover`: that it is the inverse braiding
  followed by an evaluation can be checked on objects that cover a given one.
-/

universe w w' v u

noncomputable section

namespace TensorCat.BraidedGCrossed

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C)

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The twist is the partial trace of the crossed self-braiding. -/
theorem crossedTwist_eq_rightPartialTrace (g : G) (X : C) (hX : S.grading.component g X) :
    S.crossedTwist g X hX =
      Pivotal.rightPartialTrace X (Xᘁ : C) (S.braiding g X hX X).hom :=
  rfl

/-- The crossed twist is natural. -/
theorem crossedTwist_naturality (g : G) {X Y : C} (hX : S.grading.component g X)
    (hY : S.grading.component g Y) (f : X ⟶ Y) :
    f ≫ S.crossedTwist g Y hY = S.crossedTwist g X hX ≫ (S.action.F g).map f := by
  rw [crossedTwist_eq_rightPartialTrace, crossedTwist_eq_rightPartialTrace,
    ← Pivotal.rightPartialTrace_comp_left, S.braiding_naturality_left g hX hY f Y,
    ← Pivotal.rightPartialTrace_cyclic _ _ _ _ f (PivotalCategoryB.matesAgree f),
    S.braiding_naturality_right g X hX f, Pivotal.rightPartialTrace_comp_right]

/-- The isomorphism `T_{g⁻¹} T_g ⟶ 𝟭` of the action at an object. -/
def invComp (g : G) (X : C) : (S.action.F g⁻¹).obj ((S.action.F g).obj X) ⟶ X :=
  (S.action.γ g⁻¹ g).hom.app X ≫
    eqToHom (congrArg (fun m => (S.action.F m).obj X) (inv_mul_cancel g)) ≫
      S.action.unitIso.hom.app X

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The isomorphism `T_{g⁻¹} T_g ⟶ 𝟭` is natural. -/
theorem invComp_naturality (g : G) {X Y : C} (f : X ⟶ Y) :
    (S.action.F g⁻¹).map ((S.action.F g).map f) ≫ S.invComp g Y = S.invComp g X ≫ f := by
  have h1 := (S.action.γ g⁻¹ g).hom.naturality f
  have h2 := (S.action.congrIso (inv_mul_cancel g)).hom.naturality f
  have h3 := S.action.unitIso.hom.naturality f
  simp only [GroupAction.congrIso_hom_app] at h2
  simp only [Functor.comp_map] at h1
  simp only [Functor.id_map] at h3
  simp only [invComp, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3]

/-- The twist of `T_g(Xᘁ)`, carried back to `Xᘁ`. -/
def dualTwist (g : G) (X : C) (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))) :
    (S.action.F g).obj (Xᘁ : C) ⟶ (Xᘁ : C) :=
  S.crossedTwist g⁻¹ ((S.action.F g).obj (Xᘁ : C)) hY ≫ S.invComp g (Xᘁ : C)

/-- The twist carried back to the dual is natural. -/
theorem dualTwist_naturality (g : G) {X Z : C}
    (hX : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C)))
    (hZ : S.grading.component g⁻¹ ((S.action.F g).obj (Zᘁ : C))) (f : Z ⟶ X) :
    (S.action.F g).map (fᘁ) ≫ S.dualTwist g Z hZ = S.dualTwist g X hX ≫ fᘁ := by
  simp only [dualTwist, Category.assoc]
  rw [reassoc_of% S.crossedTwist_naturality g⁻¹ hX hZ ((S.action.F g).map (fᘁ)),
    S.invComp_naturality]

/-- The inverse braiding followed by an evaluation is natural. -/
theorem braiding_inv_evaluation_naturality (g : G) {X Z : C} (hX : S.grading.component g X)
    (hZ : S.grading.component g Z) (f : Z ⟶ X) :
    (S.action.F g).obj (Xᘁ : C) ◁ f ≫ (S.braiding g X hX (Xᘁ : C)).inv ≫ ε_ (Xᘁ : C) X =
      (S.action.F g).map (fᘁ) ▷ Z ≫ (S.braiding g Z hZ (Zᘁ : C)).inv ≫ ε_ (Zᘁ : C) Z := by
  have h1 : (S.action.F g).obj (Xᘁ : C) ◁ f ≫ (S.braiding g X hX (Xᘁ : C)).inv =
      (S.braiding g Z hZ (Xᘁ : C)).inv ≫ f ▷ (Xᘁ : C) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      S.braiding_naturality_left g hZ hX f]
  have h2 : f ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) X = Z ◁ (fᘁ) ≫ ε_ (Zᘁ : C) Z := by
    have hf : (fᘁ : (Xᘁ : C) ⟶ (Zᘁ : C)) = Pivotal.rightMate Z (Zᘁ : C) X (Xᘁ : C) f := rfl
    rw [hf, PivotalCategoryB.matesAgree f]
    exact (Pivotal.leftMate_evaluation Z (Zᘁ : C) X (Xᘁ : C) f).symm
  have h3 : (S.action.F g).map (fᘁ) ▷ Z ≫ (S.braiding g Z hZ (Zᘁ : C)).inv =
      (S.braiding g Z hZ (Xᘁ : C)).inv ≫ Z ◁ (fᘁ) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      S.braiding_naturality_right g Z hZ (fᘁ)]
  rw [reassoc_of% h1, h2, reassoc_of% h3]

/-- Whether the twist carried back to the dual is the inverse braiding followed by an evaluation
can be checked on objects that cover `X`. -/
theorem dualTwist_whiskerRight_evaluation_of_cover [MonoidalPreadditive C] (g : G) (X : C)
    (hX : S.grading.component g X)
    (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))) {n : ℕ} (Z : Fin n → C)
    (ι : ∀ l, Z l ⟶ X) (π : ∀ l, X ⟶ Z l) (hsum : ∑ l, π l ≫ ι l = 𝟙 X)
    (hZ : ∀ l, S.grading.component g (Z l))
    (hZY : ∀ l, S.grading.component g⁻¹ ((S.action.F g).obj ((Z l)ᘁ : C)))
    (h : ∀ l, S.dualTwist g (Z l) (hZY l) ▷ Z l ≫ ε_ (Z l) ((Z l)ᘁ : C) =
      (S.braiding g (Z l) (hZ l) ((Z l)ᘁ : C)).inv ≫ ε_ ((Z l)ᘁ : C) (Z l)) :
    S.dualTwist g X hY ▷ X ≫ ε_ X (Xᘁ : C) =
      (S.braiding g X hX (Xᘁ : C)).inv ≫ ε_ (Xᘁ : C) X := by
  set Y := (S.action.F g).obj (Xᘁ : C)
  have key : ∀ M : Y ⊗ X ⟶ 𝟙_ C, M = ∑ l, Y ◁ π l ≫ Y ◁ ι l ≫ M := fun M => by
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← Preadditive.sum_comp,
      ← whiskerLeft_sum, hsum, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [key (S.dualTwist g X hY ▷ X ≫ _),
    key ((S.braiding g X hX (Xᘁ : C)).inv ≫ _)]
  refine Finset.sum_congr rfl fun l _ => congrArg (Y ◁ π l ≫ ·) ?_
  rw [S.braiding_inv_evaluation_naturality g hX (hZ l) (ι l), ← h l, ← comp_whiskerRight_assoc,
    S.dualTwist_naturality g hY (hZY l) (ι l), comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

end TensorCat.BraidedGCrossed
