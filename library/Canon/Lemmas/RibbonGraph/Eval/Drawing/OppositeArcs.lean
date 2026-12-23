/-
The values of the plain arcs of a colour that is directed downwards on the left.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Arcs

/-!
# The values of opposite arcs

The cup `RibbonDiagramB.cup X` is drawn as one arc that is directed upwards on its left side. The
same arc with the opposite direction has the value of the nested cup over `(X, -)`, the cup of the
other side, and likewise for caps.

* `RibbonDiagramB.presentedVal_oppositeCup`, `RibbonDiagramB.presentedVal_oppositeCap`: the values.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat

noncomputable section

namespace RibbonDiagramB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The value of the opposite cup.** -/
theorem presentedVal_oppositeCup (hθ : TensorCat.IsRibbon θ) (X : V)
    (E : Diagram (boundary FreeMonoidalCategory.unit)
      (boundary ((FreeMonoidalCategory.of (X, false)).tensor (FreeMonoidalCategory.of (X, true)))))
    (hE : E.figure = Boundary.arcsFigure true 0 (point (X, false))) :
    E.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫ eval θ (nestedCup (FreeMonoidalCategory.of (X, false))) ≫
        (rowEval _).inv := by
  have hnear : (if true then boundary ((FreeMonoidalCategory.of (X, false)).tensor
      (FreeMonoidalCategory.of (X, true))) else boundary FreeMonoidalCategory.unit).pts =
      ⋃ _ : Fin 1,
        {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, false == true),
          (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, !false == true)} := by
    rw [iUnion_const]
    ext z
    simp only [if_true, boundary]
    rw [Boundary.mem_tensor_pts_iff]
    simp [point]
  have hfar : (if true then boundary FreeMonoidalCategory.unit else
      boundary ((FreeMonoidalCategory.of (X, false)).tensor
        (FreeMonoidalCategory.of (X, true)))).pts = ∅ := rfl
  have hfig : (Diagram.centreArc true false X _ _ hfar hnear).figure = E.figure := by
    rw [hE]
    refine (figure_arcsDiagram true le_rfl _ _ _ _ _ _ _ _ _ _ hfar hnear).trans ?_
    simp [Boundary.arcsFigure, point]
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _ hfig.symm,
    Diagram.presentedVal_centreArc true false X _ _ hfar hnear hθ, if_pos rfl]
  rw [evalObjIso_conj_boundary (fun vb vt =>
    (TangleB.RibbonCat.genClass (Gen.cup (S := TangleB.RibbonCat.sig) false)).cval hθ vb vt)]
  refine congrArg (fun m => (rowEval _).hom ≫ m ≫ (rowEval _).inv) ?_
  have e : (TangleB.FramedHom.cup false).cval hθ [] [(X, false), (X, true)] = _ :=
    TangleB.FramedHom.cval_cup hθ false X
  refine (congrArg (fun m => (rowListIso FreeMonoidalCategory.unit).hom ≫ m ≫
    (rowListIso ((FreeMonoidalCategory.of (X, false)).tensor
      (FreeMonoidalCategory.of (X, true)))).inv) e).trans ?_
  have er : rowListIso ((FreeMonoidalCategory.of (X, false)).tensor
      (FreeMonoidalCategory.of (X, true))) = whiskerLeftIso (Xᘁ : V) (ρ_ X).symm := by
    ext
    show ((𝟙 (Xᘁ : V) ⊗ₘ 𝟙 X) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      𝟙 _ ≫ (Xᘁ : V) ◁ ((ρ_ X).inv ≫ X ◁ 𝟙 (𝟙_ V)) = (Xᘁ : V) ◁ (ρ_ X).inv
    simp
  rw [er]
  show (𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ 𝟙 _) ≫ (((η_ X (Xᘁ : V) ≫ (β_ (Xᘁ : V) X).inv) ≫
    (Xᘁ : V) ◁ (θ.app X).inv) ≫ (Xᘁ : V) ◁ (ρ_ X).inv) ≫ (Xᘁ : V) ◁ (ρ_ X).hom =
      (η_ X (Xᘁ : V) ≫ (β_ (Xᘁ : V) X).inv) ≫ (𝟙 (Xᘁ : V) ⊗ₘ θ.inv.app X)
  simp

/-- **The value of the opposite cap.** -/
theorem presentedVal_oppositeCap (hθ : TensorCat.IsRibbon θ) (X : V)
    (E : Diagram (boundary ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X, false)))) (boundary FreeMonoidalCategory.unit))
    (hE : E.figure = Boundary.arcsFigure false 0 (point (X, false))) :
    E.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫ eval θ (nestedCap (FreeMonoidalCategory.of (X, false))) ≫
        (rowEval _).inv := by
  have hnear : (if false then boundary FreeMonoidalCategory.unit else
      boundary ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X, false)))).pts =
      ⋃ _ : Fin 1,
        {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, false == false),
          (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, !false == false)} := by
    rw [iUnion_const]
    ext z
    simp only [Bool.false_eq_true, if_false, boundary]
    rw [Boundary.mem_tensor_pts_iff]
    simp [point]
  have hfar : (if false then boundary ((FreeMonoidalCategory.of (X, true)).tensor
        (FreeMonoidalCategory.of (X, false))) else
      boundary FreeMonoidalCategory.unit).pts = ∅ := rfl
  have hfig : (Diagram.centreArc false false X _ _ hfar hnear).figure = E.figure := by
    rw [hE]
    refine (figure_arcsDiagram false le_rfl _ _ _ _ _ _ _ _ _ _ hfar hnear).trans ?_
    simp [Boundary.arcsFigure, point]
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _ hfig.symm,
    Diagram.presentedVal_centreArc false false X _ _ hfar hnear hθ, if_neg Bool.false_ne_true]
  rw [evalObjIso_conj_boundary (fun vb vt =>
    (TangleB.RibbonCat.genClass (Gen.cap (S := TangleB.RibbonCat.sig) false)).cval hθ vb vt)]
  refine congrArg (fun m => (rowEval _).hom ≫ m ≫ (rowEval _).inv) ?_
  have e : (TangleB.FramedHom.cap false).cval hθ [(X, true), (X, false)] [] = _ :=
    TangleB.FramedHom.cval_cap hθ false X
  refine (congrArg (fun m => (rowListIso ((FreeMonoidalCategory.of (X, true)).tensor
    (FreeMonoidalCategory.of (X, false)))).hom ≫ m ≫
      (rowListIso FreeMonoidalCategory.unit).inv) e).trans ?_
  have er : rowListIso ((FreeMonoidalCategory.of (X, true)).tensor
      (FreeMonoidalCategory.of (X, false))) = whiskerLeftIso X (ρ_ (Xᘁ : V)).symm := by
    ext
    show ((𝟙 X ⊗ₘ 𝟙 (Xᘁ : V)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      𝟙 _ ≫ X ◁ ((ρ_ (Xᘁ : V)).inv ≫ (Xᘁ : V) ◁ 𝟙 (𝟙_ V)) = X ◁ (ρ_ (Xᘁ : V)).inv
    simp
  rw [er]
  show X ◁ (ρ_ (Xᘁ : V)).inv ≫ (X ◁ (ρ_ (Xᘁ : V)).hom ≫
    ((θ.app X).hom ▷ (Xᘁ : V) ≫ (β_ X (Xᘁ : V)).hom ≫ ε_ X (Xᘁ : V))) ≫
    ((𝟙 (𝟙_ V) ≫ 𝟙 _) ≫ 𝟙 _) =
      (θ.hom.app X ⊗ₘ 𝟙 (Xᘁ : V)) ≫ (β_ X (Xᘁ : V)).hom ≫ ε_ X (Xᘁ : V)
  simp

end RibbonDiagramB

end
