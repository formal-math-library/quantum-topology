import Canon.Lemmas.MainEquivalence.Families.LabelActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalFamilies
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# The operations of a colour that acts with permuted labels

The permutations of the labels of a Hecke colour act on the action of this colour.  The operations
of this action from its source to its target are isomorphic to the action of the colour, and those
at its target to the identity of the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.actionWhole`: the action of the colour maps to all operations.
* `SatakeTheory.MainEquivalence.isIso_actionWhole`: operations from the source to the target.
* `SatakeTheory.MainEquivalence.exists_actionWhole_eq`: operations at the target.
-/

noncomputable section

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad InfinityCat
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

/-- The maps of an action are isomorphisms. -/
instance Deck.Action.isIso_act {G : Type} [Group G] {S O : Type w} [Category.{0} S]
    [Category.{0} O] {F : S ⥤ O} (h : Deck.Action G F) (σ : G) : IsIso (h.act σ) :=
  ⟨h.act σ⁻¹, by rw [← h.act_mul, mul_inv_cancel, h.act_one],
    by rw [← h.act_mul, inv_mul_cancel, h.act_one]⟩

variable {n : ℕ}

/-- **The action of a colour maps to all operations** of the action of the permutations. -/
@[reducible] def actionWhole (i : Operation (Deck.functor (labelsAction.{w} n) ⋙ toFinPtd.{w})) :
    ModuleOperation.toOperation.obj (mapOperation (colourAction.{w} n id)) ⟶
      (Operation.along (Deck.functor (labelsAction n)) toFinPtd).obj i :=
  (Deck.wholeCone (labelsAction n) Ends.isInitial Ends.isTerminal positionMap_labelsAction).app i

/-- **Operations from the source to the target** are isomorphic to the action. -/
theorem isIso_actionWhole {i : Operation (Deck.functor (labelsAction.{w} n) ⋙ toFinPtd.{w})}
    (h₀ : i.src.2 = ⟨0⟩) (h₁ : i.tgt.2 = ⟨1⟩) : IsIso (actionWhole i) := by
  obtain ⟨⟨g, _⟩, ⟨g', _⟩, a, o⟩ := i
  obtain rfl := h₀
  obtain rfl := h₁
  have e₀ : Ends.isInitial.{w}.to ⟨0⟩ = 𝟙 _ := Ends.isInitial.hom_ext _ _
  have e₁ : Ends.isTerminal.{w}.from ⟨1⟩ = 𝟙 _ := Ends.isTerminal.hom_ext _ _
  have : IsIso (actionWhole ⟨(g, ⟨0⟩), (g', ⟨1⟩), a, o⟩).pre := by
    change IsIso (((labelsAction n).act g.elem).app ⟨0⟩ ≫
      (Ends.arrow (colourAction n id)).map (Ends.isInitial.to ⟨0⟩))
    rw [e₀]
    infer_instance
  have : IsIso (actionWhole ⟨(g, ⟨0⟩), (g', ⟨1⟩), a, o⟩).post := by
    change IsIso (((labelsAction n).act g'.elem⁻¹).app ⟨1⟩ ≫
      (Ends.arrow (colourAction n id)).map (Ends.isTerminal.from ⟨1⟩))
    rw [e₁]
    infer_instance
  exact isIso_operation_of_isIso _

/-- **Operations at the target** are isomorphic to the identity of the module. -/
theorem exists_actionWhole_eq {j : Operation (Deck.functor (labelsAction.{w} n) ⋙ toFinPtd.{w})}
    (h₀ : j.src.2 = ⟨1⟩) (h₁ : j.tgt.2 = ⟨1⟩) :
    ∃ β : ModuleOperation.toOperation.obj (identityOperation (moduleObject.{w} (n + 1))) ⟶
        (Operation.along (Deck.functor (labelsAction n)) toFinPtd).obj j, IsIso β ∧
      actionWhole j = ModuleOperation.toOperation.map (toEnd (colourAction n id)) ≫ β := by
  obtain ⟨⟨g, _⟩, ⟨g', _⟩, a, o⟩ := j
  obtain rfl := h₀
  obtain rfl := h₁
  let A := labelsAction.{w} n
  let F := Ends.arrow (colourAction.{w} n id)
  have e (b : (⟨1⟩ : Ends.{w}) ⟶ ⟨1⟩) : F.map b = 𝟙 _ := by
    rw [Ends.isTerminal.hom_ext b (𝟙 _), F.map_id]
  have e' : a.1.1 * g'.elem⁻¹ = g.elem⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← mul_assoc, a.1.2, mul_inv_cancel])
  let β : ModuleOperation.toOperation.obj (identityOperation (moduleObject.{w} (n + 1))) ⟶
      (Operation.along (Deck.functor A) toFinPtd).obj ⟨(g, ⟨1⟩), (g', ⟨1⟩), a, o⟩ :=
    { pre := (A.act g.elem).app ⟨1⟩
      post := (A.act g'.elem⁻¹).app ⟨1⟩ ≫ F.map (Ends.isTerminal.from ⟨1⟩)
      fac := by
        change (A.act g.elem).app ⟨1⟩ ≫ ((A.act a.1.1).app ⟨1⟩ ≫ F.map a.2) ≫
          (A.act g'.elem⁻¹).app ⟨1⟩ ≫ F.map (Ends.isTerminal.from ⟨1⟩) = 𝟙 _
        rw [e, e, Category.comp_id, Category.comp_id, ← NatTrans.comp_app, ← A.act_mul, e',
          ← NatTrans.comp_app, ← A.act_mul, mul_inv_cancel, A.act_one]
        rfl
      map_root := positionMap_labelsAction g'.elem⁻¹ ⟨1⟩ o }
  have h₂ : IsIso β.pre := inferInstanceAs (IsIso ((A.act g.elem).app ⟨1⟩))
  have h₃ : IsIso β.post := by
    change IsIso ((A.act g'.elem⁻¹).app ⟨1⟩ ≫ F.map (Ends.isTerminal.from ⟨1⟩))
    rw [e]
    infer_instance
  refine ⟨β, isIso_operation_of_isIso β, Operation.Hom.ext ?_ ?_⟩
  · exact ((A.act g.elem).naturality (Ends.isInitial.to ⟨1⟩)).symm
  · exact (Category.comp_id _).symm

end SatakeTheory.MainEquivalence

end
