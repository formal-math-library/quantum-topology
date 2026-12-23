import Canon.Lemmas.RibbonDiagram.GraphCategory
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Nested cups and caps make the dual row a right dual

In the category of coloured ribbon graphs every row `X` has the dual row as a right dual, by the
nested cups and caps, so that this category is right rigid, and the closure of a diagram is its
trace there (`RibbonDiagramB.Row.mk_closure`).  The identities of traces in a braided category
with a twist therefore hold for closures up to isotopy.  Evaluating with a ribbon structure `θ`,
the closure of a diagram on any row has the value of the trace of its value
(`RibbonDiagramB.eval_closure_row`).
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Row

/-- The dual row, as an object of the category of ribbon graphs. -/
abbrev dual (X : Row C) : Row C := dualRow X

/-- The nested cups of two rows side by side are the coevaluation of a tensor product of
duals. -/
theorem mk_nestedCup_tensor (X Y : Row C) [ExactPairing X (dual X)]
    [ExactPairing Y (dual Y)]
    (hX : η_ X (dual X) = mk (nestedCup X))
    (hY : η_ Y (dual Y) = mk (nestedCup Y)) :
    η_ (X ⊗ Y) ((dual Y) ⊗ (dual X)) = mk (nestedCup (.tensor X Y)) := by
  change _ = mk (X := 𝟙_ (Row C)) (Y := X ⊗ dual X) (nestedCup X) ≫ (((ρ_ X).inv ≫ X ◁ mk (X := 𝟙_ (Row C)) (Y := Y ⊗ dual Y) (nestedCup Y) ≫
      (α_ X Y (dual Y)).inv) ▷ (dual X)) ≫
        (α_ (X ⊗ Y) (dual Y) (dual X)).hom
  rw [← hX, ← hY, ExactPairing.tensor_coevaluation]
  monoidal

/-- The nested caps of two rows side by side are the evaluation of a tensor product of
duals. -/
theorem mk_nestedCap_tensor (X Y : Row C) [ExactPairing X (dual X)]
    [ExactPairing Y (dual Y)]
    (hX : ε_ X (dual X) = mk (nestedCap X))
    (hY : ε_ Y (dual Y) = mk (nestedCap Y)) :
    ε_ (X ⊗ Y) ((dual Y) ⊗ (dual X)) = mk (nestedCap (.tensor X Y)) := by
  change _ = ((α_ (dual Y) (dual X) (X ⊗ Y)).hom ≫
      (dual Y) ◁ ((α_ (dual X) X Y).inv ≫ mk (X := dual X ⊗ X) (Y := 𝟙_ (Row C)) (nestedCap X) ▷ Y ≫
        (λ_ Y).hom)) ≫ mk (X := dual Y ⊗ Y) (Y := 𝟙_ (Row C)) (nestedCap Y)
  rw [← hX, ← hY, ExactPairing.tensor_evaluation]
  monoidal

/-- Every row has the dual row as a right dual, by the nested cups and the nested caps. -/
theorem exists_exactPairing_dualRow : ∀ X : FreeMonoidalCategory (C × Bool),
    ∃ p : @ExactPairing (Row C) _ _ X (dualRow X),
      @ExactPairing.coevaluation (Row C) _ _ X (dualRow X) p = mk (nestedCup X) ∧
        @ExactPairing.evaluation (Row C) _ _ X (dualRow X) p = mk (nestedCap X)
  | .of (V, true) => ⟨exactPairing V, rfl, rfl⟩
  | .of (V, false) =>
    ⟨Pivotal.twistedSwap (pos V) (neg V) (twist.app (pos V)), rfl, rfl⟩
  | .unit => ⟨(inferInstance : ExactPairing (𝟙_ (Row C)) (𝟙_ (Row C))),
      by
        change (ρ_ (𝟙_ (Row C))).inv = (λ_ (𝟙_ (Row C))).inv
        monoidal,
      by
        change (ρ_ (𝟙_ (Row C))).hom = (λ_ (𝟙_ (Row C))).hom
        monoidal⟩
  | .tensor X Y => by
    obtain ⟨p, hp, hp'⟩ := exists_exactPairing_dualRow X
    obtain ⟨q, hq, hq'⟩ := exists_exactPairing_dualRow Y
    exact ⟨@ExactPairing.tensor (Row C) _ _ X Y (dualRow X) (dualRow Y) p q,
      @mk_nestedCup_tensor C _ _ _ X Y p q hp hq,
      @mk_nestedCap_tensor C _ _ _ X Y p q hp' hq'⟩

/-- The dual row of a row, as a right dual in the category of ribbon graphs, by the nested cups
and the nested caps. -/
@[instance_reducible]
def dualRowPairing (X : Row C) : ExactPairing X (dual X) where
  coevaluation' := mk (nestedCup X)
  evaluation' := mk (nestedCap X)
  coevaluation_evaluation' := by
    obtain ⟨p, hp, hp'⟩ := exists_exactPairing_dualRow (C := C) X
    rw [← hp, ← hp']
    exact @ExactPairing.coevaluation_evaluation (Row C) _ _ X (dualRow X) p
  evaluation_coevaluation' := by
    obtain ⟨p, hp, hp'⟩ := exists_exactPairing_dualRow (C := C) X
    rw [← hp, ← hp']
    exact @ExactPairing.evaluation_coevaluation (Row C) _ _ X (dualRow X) p

/-- The category of coloured ribbon graphs is right rigid, with the dual rows as duals. -/
@[instance_reducible]
def rightRigid : RightRigidCategory (Row C) where
  rightDual X := { rightDual := dualRow X, exact := dualRowPairing X }

attribute [local instance] rightRigid

/-- The closure of a diagram is its trace in the category of coloured ribbon graphs. -/
theorem mk_closure {X : Row C} (T : RibbonDiagramB C X X) :
    mk (RibbonDiagramB.closure T) = TensorCat.ribbonTrace (twist (C := C)) (mk T) := by
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  rfl

end Row

variable [BraidedCategory C]

/-- With a ribbon structure `θ`, the nested cups and caps of a row evaluate to a right duality
between the object of the row and the object of its dual row. -/
@[instance_reducible]
def objDualRowPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (X : FreeMonoidalCategory (C × Bool)) : ExactPairing (obj X) (obj (dualRow X)) where
  coevaluation' := eval θ (nestedCup X)
  evaluation' := eval θ (nestedCap X)
  coevaluation_evaluation' := by
    have h : IsotopicB
        (((RibbonDiagramB.id (dualRow X)).tensor (nestedCup X)).comp
          ((RibbonDiagramB.struct (α_ (dualRow X) X (dualRow X)).inv).comp
            ((nestedCap X).tensor (RibbonDiagramB.id (dualRow X)))))
        ((RibbonDiagramB.struct (ρ_ (dualRow X)).hom).comp
          (RibbonDiagramB.struct (λ_ (dualRow X)).inv)) :=
      Row.isotopic (@ExactPairing.coevaluation_evaluation (Row C) _ _ X (dualRow X)
        (Row.dualRowPairing X))
    have h' := eval_eq_of_isotopic hθ h
    simp only [eval_comp, eval_tensor, eval_id, eval_struct, id_tensorHom, tensorHom_id,
      project_map_associator_inv, project_map_rightUnitor_hom, project_map_leftUnitor_inv] at h'
    exact h'
  evaluation_coevaluation' := by
    have h : IsotopicB
        (((nestedCup X).tensor (RibbonDiagramB.id X)).comp
          ((RibbonDiagramB.struct (α_ X (dualRow X) X).hom).comp
            ((RibbonDiagramB.id X).tensor (nestedCap X))))
        ((RibbonDiagramB.struct (λ_ X).hom).comp (RibbonDiagramB.struct (ρ_ X).inv)) :=
      Row.isotopic (@ExactPairing.evaluation_coevaluation (Row C) _ _ X (dualRow X)
        (Row.dualRowPairing X))
    have h' := eval_eq_of_isotopic hθ h
    simp only [eval_comp, eval_tensor, eval_id, eval_struct, id_tensorHom, tensorHom_id,
      project_map_associator_hom, project_map_leftUnitor_hom, project_map_rightUnitor_inv] at h'
    exact h'

/-- For a ribbon structure, the closure of a diagram on any row evaluates to the trace of the
value of the diagram. -/
theorem eval_closure_row {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    {X : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X X) :
    eval θ (closure T) = TensorCat.ribbonTrace θ (eval θ T) := by
  let _ := objDualRowPairing hθ X
  rw [TensorCat.ribbonTrace_eq_rightTrace_of_exactPairing θ (obj X) (obj (dualRow X)),
    Pivotal.rightTrace, Pivotal.twistedSwap_evaluation]
  simp only [closure, eval_comp, eval_tensor, eval_crossing, eval_twist, eval_id,
    tensorHom_id, comp_whiskerRight, Iso.app_hom, Pivotal.swapEvaluation]
  exact congrArg (η_ (obj X) (obj (dualRow X)) ≫ ·) (Category.assoc _ _ _)

end RibbonDiagramB
