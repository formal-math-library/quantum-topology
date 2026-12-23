import Canon.Bridge.Proofs.CGP.Exists.Cut
import Canon.Lyubashenko.Proofs.Bichrome.CutWord
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# The little arcs of a cut graph as minima of a word

The bottom row of a cut graph consists of the ends of the pairs and of the cut edge, the little
arcs are read as the minima of the pairs, and so the closure of the arcs followed by the
expression of a cut word has the bracketed class of the closed up word.

## Main definitions

* `Lyubashenko.Bichrome.rowToNest`: a rebracketing of a row to the nested row of its ends.
* `Lyubashenko.Bichrome.cutExpression`: the expression of a cut word from the bottom row.

## Main results

* `Lyubashenko.Bichrome.rowsValue_bottomArcs`: the little arcs are read as minima.
* `Lyubashenko.Bichrome.rowsValue_closure_bottomArcs`: the closure as a closed up word.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Lyubashenko.Bichrome

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A rebracketing of a row to the nested row of its ends. -/
def rowToNest : ∀ X : FreeMonoidalCategory (C × Bool), X ⟶ nest (RibbonDiagramB.ends X)
  | .of a => (nestSingle a).inv
  | .unit => 𝟙 _
  | .tensor X Y => (rowToNest X ⊗ₘ rowToNest Y) ≫
      (nestAppend (RibbonDiagramB.ends X) (RibbonDiagramB.ends Y)).inv

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of the bottom row are the pairs and the cut edge. -/
theorem ends_bottomRow :
    ∀ (n : ℕ) (X : Fin n → C) (V : C),
      RibbonDiagramB.ends (bottomRow n X V) = redPairs (List.ofFn X) ++ [(V, true)]
  | 0, X, V => by simp [bottomRow, redPairs, RibbonDiagramB.ends]
  | n + 1, X, V => by
    show [(X 0, false), (X 0, true)] ++ RibbonDiagramB.ends (bottomRow n (fun j => X j.succ) V) = _
    rw [ends_bottomRow n (fun j => X j.succ) V, List.ofFn_succ, redPairs]
    rfl

/-- The minimum to the left over a row of one downward end. -/
theorem rowsValue_nestedCup_down (c : C) :
    rowsReading.value (RibbonDiagramB.nestedCup (.of (c, false))) =
      generatorHom (Coupon := BracketedColour C) (.cup (c, false)) := by
  refine Eq.trans ?_ (generatorHom_cup_down (Coupon := BracketedColour C) c).symm
  rw [Canon.RibbonCategory.leftCoevaluation_eq, ← generatorHom_cup_up]
  show ((homMk (ofGenerator (.cup (c, true))) ≫ (β_ (endLine (c, false)) (endLine (c, true))).inv) ≫
      (𝟙 (endLine (c, false)) ⊗ₘ (RibbonCategory.twist (endLine (c, true))).inv)) = _
  rw [id_tensorHom]
  exact Category.assoc _ _ _

/-- **The little arcs are read as the minima of the pairs.** -/
theorem rowsValue_bottomArcs : ∀ (n : ℕ) (X : Fin n → C) (V : C),
    rowsReading.value (bottomArcs n X V) =
      homMk (X := ⟨[(V, true)]⟩) (Y := ⟨redPairs (List.ofFn X) ++ [(V, true)]⟩)
          ⟨pairCups (List.ofFn X) [(V, true)], isPath_pairCups _ _⟩ ≫
        eqToHom (lineRow_eq (ends_bottomRow n X V)).symm
  | 0, X, V => by
    show 𝟙 _ = _
    rw [eqToHom_eq_homMk, homMk_comp, id_eq_homMk]
    exact homMk_eq_of_slices (by simp [pairCups, SlicedTangle.comp])
  | n + 1, X, V => by
    obtain ⟨h, hs⟩ := exists_project_eq_eqToHom (K := BracketedColour C)
      (λ_ (FreeMonoidalCategory.of (V, true))).inv
    refine Eq.trans (congrArg₂ (· ≫ ·) hs ((congrArg₂ (· ⊗ₘ ·)
      (rowsValue_nestedCup_down (X 0)) (rowsValue_bottomArcs n (fun j => X j.succ) V)).trans
        (tensorHom_def' _ _))) ?_
    erw [eqToHom_eq_homMk, eqToHom_eq_homMk, eqToHom_eq_homMk, homMk_comp, homMk_comp]
    refine homMk_eq_of_slices ?_
    simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator,
      pairCups, List.ofFn_succ, Slice.whisker]
    exact ⟨List.map_id' _,
      (ends_lineRow (K := BracketedColour C) _).trans (ends_bottomRow n (fun j => X j.succ) V)⟩

/-- The expression of a word on the ends of the bottom row, between the bottom row and the cut
edge. -/
def cutExpression {n : ℕ} {X : Fin n → C} {V : C}
    (W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)]) :
    RibbonDiagramB C (bottomRow n X V) (.of (V, true)) :=
  (RibbonDiagramB.struct
      (rowToNest (bottomRow n X V) ≫ eqToHom (congrArg nest (ends_bottomRow n X V)))).comp
    ((rowsExpression W.slices W.isPath).comp (RibbonDiagramB.struct (nestSingle (V, true)).hom))

/-- **The closure of the little arcs and a cut word has the class of the closed up word.** -/
theorem rowsValue_closure_bottomArcs {n : ℕ} {X : Fin n → C} {V : C}
    (W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)]) :
    rowsReading.value (RibbonDiagramB.closure ((bottomArcs n X V).comp (cutExpression W))) =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _)
        (SlicedTangle.closeUp ⟨pairCups (List.ofFn X) [(V, true)] ++ W.slices,
          (isPath_pairCups _ _).append W.isPath⟩) := by
  let T : SlicedTangle C (BracketedColour C) [(V, true)] [(V, true)] :=
    ⟨pairCups (List.ofFn X) [(V, true)] ++ W.slices, (isPath_pairCups _ _).append W.isPath⟩
  have hW : rowsReading.value (cutExpression W) =
      eqToHom (lineRow_eq (ends_bottomRow n X V)) ≫
        homMk (X := ⟨redPairs (List.ofFn X) ++ [(V, true)]⟩) (Y := ⟨[(V, true)]⟩) W :=
    (value_conj (fun {_ _} box => box) _ _ _
      (homMk (X := ⟨redPairs (List.ofFn X) ++ [(V, true)]⟩) (Y := ⟨[(V, true)]⟩) W)
      (lineRow_eq (ends_bottomRow n X V)) rfl
      (lineRow_eq (ends_nest _)) (lineRow_eq (ends_nest _)) (rowsValue_rowsExpression W)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  have hT : rowsReading.value ((bottomArcs n X V).comp (cutExpression W)) =
      rowsReading.value (endExpression T) := by
    refine Eq.trans ?_ ((value_conj (fun {_ _} box => box) _ _ _
      (homMk (X := ⟨[(V, true)]⟩) (Y := ⟨[(V, true)]⟩) T) rfl rfl
      (lineRow_eq (ends_nest _)) (lineRow_eq (ends_nest _)) (rowsValue_rowsExpression T)).trans
        ((Category.id_comp _).trans (Category.comp_id _))).symm
    refine Eq.trans (congrArg₂ (· ≫ ·) (rowsValue_bottomArcs n X V) hW) ?_
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  refine Eq.trans ?_ (rowsValue_closure T)
  unfold RibbonDiagramB.closure
  simp only [Interpretation.value]
  exact congrArg (fun f => _ ≫ ((f ≫ _) ⊗ₘ _) ≫ _) hT

end Lyubashenko.Bichrome

end
