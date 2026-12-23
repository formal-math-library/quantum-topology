/-
The two-sided actions of a monoidal category and its monoidal opposite on the category.
-/
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The two-sided actions on a monoidal category

A monoidal category `C` acts on itself from both sides. The two actions together are

* `TensorCat.twoSidedLeftAction C`: a left action of `C × Cᴹᵒᵖ` on `C`, with
  `(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d`;
* `TensorCat.twoSidedRightAction C`: a right action of `Cᴹᵒᵖ × C` on `C`, with
  `m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c`.

When the tensor product of `C` is right exact linear in each variable, so are these actions
in each of their three variables. For a finite tensor category, the first is the action
underlying the evaluation and the second the one underlying the coevaluation of the
duality between `C` and its monoidal opposite.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

universe w v u

section Action

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The left action of `C × Cᴹᵒᵖ` on a monoidal category `C`, by tensoring on the left with
the first component and on the right with the second: `(c, d) ⊙ₗ m = (c ⊗ m) ⊗ d`. -/
@[reducible]
def twoSidedLeftAction : MonoidalLeftAction (C × Cᴹᵒᵖ) C where
  actionObj x m := (x.1 ⊗ m) ⊗ x.2.unmop
  actionHomLeft f m := (f.1 ▷ m) ⊗ₘ f.2.unmop
  actionHomRight x _ _ g := (x.1 ◁ g) ▷ x.2.unmop
  actionAssocIso x y m := (α_ ((x.1 ⊗ y.1) ⊗ m) y.2.unmop x.2.unmop).symm ≪≫
    whiskerRightIso (whiskerRightIso (α_ x.1 y.1 m) y.2.unmop ≪≫ α_ x.1 (y.1 ⊗ m) y.2.unmop)
      x.2.unmop
  actionUnitIso m := ρ_ (𝟙_ C ⊗ m) ≪≫ λ_ m
  actionHom_def f g := rfl
  actionHomRight_id x m := by
    simp
  id_actionHomLeft x m := by
    simp
  actionHom_comp f₁ f₂ g₁ g₂ := by
    dsimp
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  actionAssocIso_hom_naturality f g h := by
    dsimp
    rw [tensorHom_def f.1 g.1, tensorHom_def' g.2.unmop f.2.unmop, comp_whiskerRight,
      ← tensorHom_comp_tensorHom]
    simp only [Iso.trans_hom, whiskerRightIso_hom, tensorHom_def]
    monoidal
  actionUnitIso_hom_naturality f := by
    dsimp
    simp
  whiskerLeft_actionHomLeft x _ _ f m := by
    dsimp
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
      tensorHom_def]
    monoidal
  whiskerRight_actionHomLeft y f m := by
    dsimp
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
      tensorHom_def]
    monoidal
  associator_actionHom x y z m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_associator, Iso.trans_hom, whiskerRightIso_hom,
      tensorHom_def]
    monoidal
  leftUnitor_actionHom x m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_leftUnitor, Iso.trans_hom, whiskerRightIso_hom,
      tensorHom_def]
    monoidal
  rightUnitor_actionHom x m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_rightUnitor, Iso.trans_hom, whiskerRightIso_hom,
      tensorHom_def]
    monoidal

/-- The right action of `Cᴹᵒᵖ × C` on a monoidal category `C`, by tensoring on the left with
the first component and on the right with the second: `m ⊙ᵣ (d, c) = (d ⊗ m) ⊗ c`. -/
@[reducible]
def twoSidedRightAction : MonoidalRightAction (Cᴹᵒᵖ × C) C where
  actionObj m y := (y.1.unmop ⊗ m) ⊗ y.2
  actionHomRight m _ _ f := (f.1.unmop ▷ m) ⊗ₘ f.2
  actionHomLeft g y := (y.1.unmop ◁ g) ▷ y.2
  actionAssocIso m y z := (α_ ((z.1.unmop ⊗ y.1.unmop) ⊗ m) y.2 z.2).symm ≪≫
    whiskerRightIso (whiskerRightIso (α_ z.1.unmop y.1.unmop m) y.2 ≪≫
      α_ z.1.unmop (y.1.unmop ⊗ m) y.2) z.2
  actionUnitIso m := ρ_ (𝟙_ C ⊗ m) ≪≫ λ_ m
  actionHom_def f g := rfl
  actionHomRight_id x m := by
    simp
  id_actionHomLeft x m := by
    simp
  actionHom_comp f₁ f₂ g₁ g₂ := by
    dsimp
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  actionAssocIso_hom_naturality h f g := by
    dsimp
    rw [tensorHom_def' g.1.unmop f.1.unmop, tensorHom_def f.2 g.2, comp_whiskerRight,
      ← tensorHom_comp_tensorHom]
    simp only [Iso.trans_hom, whiskerRightIso_hom, tensorHom_def]
    monoidal
  actionUnitIso_hom_naturality f := by
    dsimp
    simp
  actionHomRight_whiskerRight f z m := by
    dsimp
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
      tensorHom_def]
    monoidal
  whiskerRight_actionHomLeft x _ _ f m := by
    dsimp
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
      tensorHom_def]
    monoidal
  actionHom_associator x y z m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_associator, Iso.trans_hom, whiskerRightIso_hom,
      tensorHom_def]
    monoidal
  actionHom_leftUnitor x m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_leftUnitor, Iso.trans_hom, whiskerRightIso_hom,
      tensorHom_def]
    monoidal
  actionHom_rightUnitor x m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_rightUnitor, Iso.trans_hom, whiskerRightIso_hom,
      tensorHom_def]
    monoidal

/-- The two-sided left action as a functor of two variables:
`(c, d) ↦ (m ↦ (c ⊗ m) ⊗ d)`. -/
def twoSidedLeftActionFunctor : C × Cᴹᵒᵖ ⥤ C ⥤ C :=
  @MonoidalLeftAction.curriedAction (C × Cᴹᵒᵖ) C _ _ _ (twoSidedLeftAction C)

/-- The two-sided right action as a functor of two variables:
`(d, c) ↦ (m ↦ (d ⊗ m) ⊗ c)`. -/
def twoSidedRightActionFunctor : Cᴹᵒᵖ × C ⥤ C ⥤ C :=
  @MonoidalRightAction.curriedAction (Cᴹᵒᵖ × C) C _ _ _ (twoSidedRightAction C)

end Action

section Exact

variable {k : Type w} [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

attribute [local instance] mopPreadditiveStructure mopLinearStructure

/-- For a fixed object `(c, d)`, the functor `m ↦ (c ⊗ m) ⊗ d` of the two-sided left
action is right exact linear when the tensor product is so in each variable. -/
theorem isRightExactLinear_twoSidedLeftActionFunctor_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (x : C × Cᴹᵒᵖ) :
    IsRightExactLinear k ((twoSidedLeftActionFunctor C).obj x) :=
  IsRightExactLinear.of_iso
    (F := (curriedTensor C).obj x.1 ⋙ (curriedTensor C).flip.obj x.2.unmop)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ((h.1 _).comp (h.2 _))

/-- For a fixed object `m`, the functor `(c, d) ↦ (c ⊗ m) ⊗ d` of the two-sided left
action is right exact linear in each of the variables `c` and `d` when the tensor product is
so in each variable. -/
theorem isRightExactBilinear_curry_twoSidedLeftActionFunctor_flip_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (m : C) :
    IsRightExactBilinear k (Functor.curry.obj ((twoSidedLeftActionFunctor C).flip.obj m)) := by
  refine ⟨fun c => ?_, fun d => ?_⟩
  · exact IsRightExactLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).obj (c ⊗ m))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (((id_tensorHom _ _).symm.trans
          (congrArg (fun t => t ⊗ₘ f.unmop) (id_whiskerRight c m).symm)).trans
            (Category.id_comp _).symm)))
      ((isRightExactLinear_unmopFunctor C).comp (h.1 _))
  · exact IsRightExactLinear.of_iso
      (F := (curriedTensor C).flip.obj m ⋙ (curriedTensor C).flip.obj d.unmop)
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (((tensorHom_id _ _).symm).trans
          (Category.id_comp _).symm)))
      ((h.2 _).comp (h.2 _))

/-- For a fixed object `(d, c)`, the functor `m ↦ (d ⊗ m) ⊗ c` of the two-sided right
action is right exact linear when the tensor product is so in each variable. -/
theorem isRightExactLinear_twoSidedRightActionFunctor_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (y : Cᴹᵒᵖ × C) :
    IsRightExactLinear k ((twoSidedRightActionFunctor C).obj y) :=
  IsRightExactLinear.of_iso
    (F := (curriedTensor C).obj y.1.unmop ⋙ (curriedTensor C).flip.obj y.2)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ((h.1 _).comp (h.2 _))

/-- For a fixed object `m`, the functor `(d, c) ↦ (d ⊗ m) ⊗ c` of the two-sided right
action is right exact linear in each of the variables `d` and `c` when the tensor product is
so in each variable. -/
theorem isRightExactBilinear_curry_twoSidedRightActionFunctor_flip_obj
    (h : IsRightExactBilinear k (curriedTensor C)) (m : C) :
    IsRightExactBilinear k (Functor.curry.obj ((twoSidedRightActionFunctor C).flip.obj m)) := by
  refine ⟨fun d => ?_, fun c => ?_⟩
  · exact IsRightExactLinear.of_iso
      (F := (curriedTensor C).obj (d.unmop ⊗ m))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (((id_tensorHom _ _).symm.trans
          (congrArg (fun t => t ⊗ₘ f) (id_whiskerRight d.unmop m).symm)).trans
            (Category.id_comp _).symm)))
      (h.1 _)
  · exact IsRightExactLinear.of_iso
      (F := unmopFunctor C ⋙ (curriedTensor C).flip.obj m ⋙ (curriedTensor C).flip.obj c)
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
        (Category.comp_id _).trans (((tensorHom_id _ _).symm).trans
          (Category.id_comp _).symm)))
      ((isRightExactLinear_unmopFunctor C).comp ((h.2 _).comp (h.2 _)))

end Exact

end TensorCat
