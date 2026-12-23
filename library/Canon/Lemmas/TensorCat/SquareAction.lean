/-
The square of a category, with componentwise actions.
-/
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.PairCategory
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Products.Basic

/-!
# The square of a finite category with componentwise actions

If a monoidal category acts on `M`, it acts on `M × M` componentwise, and two commuting
actions give two commuting actions. If `M` is a finite linear abelian category, so is
`M × M`, and componentwise functors into it are right exact linear when their components are.

* `TensorCat.Square.leftAction`, `TensorCat.Square.rightAction`, `TensorCat.Square.bimodule`:
  the componentwise actions.
* `TensorCat.Square.isFiniteAbelian`: finiteness.
* `TensorCat.Square.isRightExactBilinear_leftAction`,
  `TensorCat.Square.isRightExactBilinear_rightAction`: bilinearity.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat.Square

section Action

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
  (D : Type u) [Category.{v} D] [MonoidalCategory D]
  (M : Type u) [Category.{v} M]

/-- The componentwise left action on the square. -/
@[reducible]
def leftAction [MonoidalLeftAction C M] : MonoidalLeftAction C (M × M) where
  actionObj c X := (c ⊙ₗ X.1, c ⊙ₗ X.2)
  actionHomLeft f X := (f ⊵ₗ X.1, f ⊵ₗ X.2)
  actionHomRight c _ _ g := (c ⊴ₗ g.1, c ⊴ₗ g.2)
  actionHom f g := (f ⊙ₗₘ g.1, f ⊙ₗₘ g.2)
  actionAssocIso c c' X := Iso.prod (αₗ c c' X.1) (αₗ c c' X.2)
  actionUnitIso X := Iso.prod (λₗ X.1) (λₗ X.2)
  actionHom_def f g := Prod.ext (MonoidalLeftAction.actionHom_def f g.1)
    (MonoidalLeftAction.actionHom_def f g.2)
  actionHomRight_id _ _ := Prod.ext (MonoidalLeftAction.actionHomRight_id _ _)
    (MonoidalLeftAction.actionHomRight_id _ _)
  id_actionHomLeft _ _ := Prod.ext (MonoidalLeftAction.id_actionHomLeft _ _)
    (MonoidalLeftAction.id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Prod.ext (MonoidalLeftAction.actionHom_comp ..)
    (MonoidalLeftAction.actionHom_comp ..)
  actionAssocIso_hom_naturality _ _ _ :=
    Prod.ext (MonoidalLeftAction.actionAssocIso_hom_naturality ..)
      (MonoidalLeftAction.actionAssocIso_hom_naturality ..)
  actionUnitIso_hom_naturality _ := Prod.ext (MonoidalLeftAction.actionUnitIso_hom_naturality _)
    (MonoidalLeftAction.actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft _ _ _ _ _ := Prod.ext (MonoidalLeftAction.whiskerLeft_actionHomLeft ..)
    (MonoidalLeftAction.whiskerLeft_actionHomLeft ..)
  whiskerRight_actionHomLeft _ _ _ := Prod.ext (MonoidalLeftAction.whiskerRight_actionHomLeft ..)
    (MonoidalLeftAction.whiskerRight_actionHomLeft ..)
  associator_actionHom _ _ _ _ := Prod.ext (MonoidalLeftAction.associator_actionHom ..)
    (MonoidalLeftAction.associator_actionHom ..)
  leftUnitor_actionHom _ _ := Prod.ext (MonoidalLeftAction.leftUnitor_actionHom ..)
    (MonoidalLeftAction.leftUnitor_actionHom ..)
  rightUnitor_actionHom _ _ := Prod.ext (MonoidalLeftAction.rightUnitor_actionHom ..)
    (MonoidalLeftAction.rightUnitor_actionHom ..)

/-- The componentwise right action on the square. -/
@[reducible]
def rightAction [MonoidalRightAction D M] : MonoidalRightAction D (M × M) where
  actionObj X d := (X.1 ⊙ᵣ d, X.2 ⊙ᵣ d)
  actionHomLeft f d := (f.1 ⊵ᵣ d, f.2 ⊵ᵣ d)
  actionHomRight X _ _ g := (X.1 ⊴ᵣ g, X.2 ⊴ᵣ g)
  actionHom f g := (f.1 ⊙ᵣₘ g, f.2 ⊙ᵣₘ g)
  actionAssocIso X a b := Iso.prod (αᵣ X.1 a b) (αᵣ X.2 a b)
  actionUnitIso X := Iso.prod (ρᵣ X.1) (ρᵣ X.2)
  actionHom_def _ _ := Prod.ext (MonoidalRightAction.actionHom_def ..)
    (MonoidalRightAction.actionHom_def ..)
  actionHomRight_id _ _ := Prod.ext (MonoidalRightAction.actionHomRight_id _ _)
    (MonoidalRightAction.actionHomRight_id _ _)
  id_actionHomLeft _ _ := Prod.ext (MonoidalRightAction.id_actionHomLeft _ _)
    (MonoidalRightAction.id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Prod.ext (MonoidalRightAction.actionHom_comp ..)
    (MonoidalRightAction.actionHom_comp ..)
  actionAssocIso_hom_naturality _ _ _ :=
    Prod.ext (MonoidalRightAction.actionAssocIso_hom_naturality ..)
      (MonoidalRightAction.actionAssocIso_hom_naturality ..)
  actionUnitIso_hom_naturality _ := Prod.ext (MonoidalRightAction.actionUnitIso_hom_naturality _)
    (MonoidalRightAction.actionUnitIso_hom_naturality _)
  actionHom_associator _ _ _ _ := Prod.ext (MonoidalRightAction.actionHom_associator ..)
    (MonoidalRightAction.actionHom_associator ..)
  actionHom_leftUnitor _ _ := Prod.ext (MonoidalRightAction.actionHom_leftUnitor ..)
    (MonoidalRightAction.actionHom_leftUnitor ..)
  actionHom_rightUnitor _ _ := Prod.ext (MonoidalRightAction.actionHom_rightUnitor ..)
    (MonoidalRightAction.actionHom_rightUnitor ..)

attribute [local instance] leftAction rightAction

/-- The componentwise middle associator on the square. -/
@[reducible]
def bimodule [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] :
    BimoduleCategory C D (M × M) where
  middleAssocIso c X d := Iso.prod (BimoduleCategory.middleAssocIso c X.1 d)
    (BimoduleCategory.middleAssocIso c X.2 d)
  middleAssocIso_hom_naturality _ _ _ :=
    Prod.ext (BimoduleCategory.middleAssocIso_hom_naturality ..)
      (BimoduleCategory.middleAssocIso_hom_naturality ..)
  pentagon_left _ _ _ _ := Prod.ext (BimoduleCategory.pentagon_left ..)
    (BimoduleCategory.pentagon_left ..)
  pentagon_right _ _ _ _ := Prod.ext (BimoduleCategory.pentagon_right ..)
    (BimoduleCategory.pentagon_right ..)
  triangle_left _ _ := Prod.ext (BimoduleCategory.triangle_left ..)
    (BimoduleCategory.triangle_left ..)
  triangle_right _ _ := Prod.ext (BimoduleCategory.triangle_right ..)
    (BimoduleCategory.triangle_right ..)

end Action

section Linear

variable (M : Type u) [Category.{v} M] [Preadditive M]

/-- The square is preadditive componentwise. -/
@[reducible]
def preadditive : Preadditive (M × M) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

attribute [local instance] preadditive

variable (k : Type w) [Field k] [Linear k M]

/-- The square is linear componentwise. -/
@[reducible]
def linear : Linear k (M × M) where
  homModule X Y := inferInstanceAs (Module k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

attribute [local instance] linear

/-- The square is the category of functors from the walking pair. -/
def pairEquivalence : (Discrete WalkingPair ⥤ M) ≌ M × M where
  functor :=
    { obj := fun F => (F.obj ⟨.left⟩, F.obj ⟨.right⟩)
      map := fun α => (α.app ⟨.left⟩, α.app ⟨.right⟩) }
  inverse :=
    { obj := fun X => pair X.1 X.2
      map := fun f => mapPair f.1 f.2
      map_id := fun _ => pair_hom_ext rfl rfl
      map_comp := fun _ _ => pair_hom_ext rfl rfl }
  unitIso := NatIso.ofComponents (fun F => diagramIsoPair F)
    fun _ => pair_hom_ext (by simp; exact (Category.id_comp _).symm)
      (by simp; exact (Category.id_comp _).symm)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Prod.ext (by simp) (by simp)

omit [Linear k M] in
instance additive_pairEquivalence : (pairEquivalence M).functor.Additive where
  map_add := Prod.ext rfl rfl

instance linear_pairEquivalence : (pairEquivalence M).functor.Linear k where
  map_smul _ _ := Prod.ext rfl rfl

/-- The square of a finite linear abelian category is finite linear abelian. -/
theorem isFiniteAbelian [IsFiniteAbelian k M] : IsFiniteAbelian k (M × M) := by
  let := IsLocallyFinite.toAbelian k M
  have := IsFiniteAbelian.enoughProjectives k (C := M)
  have : IsFiniteAbelian k (Discrete WalkingPair ⥤ M) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := pair_finite_hom k fun X Y => IsLocallyFinite.finite_hom X Y
      hasFiniteLength := pair_induction_simple_extension
        (fun P zero step X => by
          induction (IsLocallyFinite.hasFiniteLength (k := k) X) with
          | zero Y hY => exact zero Y hY
          | step i p w hi hp _ hZ ih => exact step i p w hi hp ih hZ)
        HasFiniteLength.zero HasFiniteLength.step
      enoughProjectives := pair_enoughProjectives
      finite_simples := pair_finite_simples (IsFiniteAbelian.finite_simples k) }
  exact IsFiniteAbelian.of_equivalence k (pairEquivalence M)

variable {M k} {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

/-- A functor into the square with right exact linear components is right exact linear. -/
theorem isRightExactLinear_prod' {F G : A ⥤ M} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) : IsRightExactLinear k (F.prod' G) := by
  obtain ⟨hFa, hFl, hFc⟩ := hF
  obtain ⟨hGa, hGl, hGc⟩ := hG
  refine ⟨⟨Prod.ext hFa.map_add hGa.map_add⟩,
    ⟨fun f r => Prod.ext (hFl.map_smul f r) (hGl.map_smul f r)⟩, ⟨fun J _ _ => ?_⟩⟩
  have : PreservesColimitsOfShape J (F.prod' G ⋙ (pairEquivalence M).inverse) :=
    preservesColimitsOfShape_of_evaluation _ J fun j => by
      obtain ⟨_ | _⟩ := j
      · exact (hFc.preservesFiniteColimits J : PreservesColimitsOfShape J F)
      · exact (hGc.preservesFiniteColimits J : PreservesColimitsOfShape J G)
  exact preservesColimitsOfShape_of_reflects_of_preserves (F.prod' G)
    (pairEquivalence M).inverse

variable [IsLocallyFinite k M]

/-- Applying a right exact linear functor to each component is right exact linear. -/
theorem isRightExactLinear_map {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    {F : M ⥤ N} (hF : IsRightExactLinear k F) :
    IsRightExactLinear k (CategoryTheory.Prod.fst M M ⋙ F) ∧
      IsRightExactLinear k (CategoryTheory.Prod.snd M M ⋙ F) := by
  let := IsLocallyFinite.toAbelian k M
  have hproj : ∀ j : Discrete WalkingPair,
      IsRightExactLinear k
        ((pairEquivalence M).inverse ⋙ (evaluation _ M).obj j) := fun ⟨j⟩ => by
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨fun J _ _ => inferInstance⟩⟩
    · intro X Y f g
      cases j <;> exact rfl
    · intro X Y f r
      cases j <;> exact rfl
  exact ⟨IsRightExactLinear.comp (hproj ⟨.left⟩) hF, IsRightExactLinear.comp (hproj ⟨.right⟩) hF⟩

end Linear

section Bilinear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
  [IsLocallyFinite k M]

attribute [local instance] leftAction rightAction preadditive linear

/-- The componentwise left action is right exact bilinear when the action is. -/
theorem isRightExactBilinear_leftAction [MonoidalLeftAction C M]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M)) :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C (M × M)) := by
  refine ⟨fun c => ?_, fun X => ?_⟩
  · exact isRightExactLinear_prod' (isRightExactLinear_map (h.1 c)).1
      (isRightExactLinear_map (h.1 c)).2
  · exact isRightExactLinear_prod' (h.2 X.1) (h.2 X.2)

/-- The componentwise right action is right exact bilinear when the action is. -/
theorem isRightExactBilinear_rightAction [MonoidalRightAction C M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction C (M × M)) := by
  refine ⟨fun c => ?_, fun X => ?_⟩
  · exact isRightExactLinear_prod' (isRightExactLinear_map (h.1 c)).1
      (isRightExactLinear_map (h.1 c)).2
  · exact isRightExactLinear_prod' (h.2 X.1) (h.2 X.2)

end Bilinear

end TensorCat.Square
