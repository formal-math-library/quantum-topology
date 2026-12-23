import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide
import Canon.Lemmas.FurtherTheorems.AnnularNets.OneStrand
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The colour of a crossing with an object of the Drinfeld centre

On the annulus a strand runs down and a loop to the right. The strand is coloured by an object of
the Drinfeld centre, and the vertex where they cross by its half-braiding. Seen from below, with the
direction of all edges reversed, the vertex is the one of Kirillov's Figure 18 for the dual object
of the centre.

## Main definitions and results

* `Published5.StringNet.crossColour`: the colour of the vertex.
* `Published5.StringNet.strandEquiv_crossColour`: it is the half-braiding, read from the upper left
  to the lower right.
* `Published5.StringNet.letterCrossing_rightDual`: it is the crossing for the dual object, with all
  edges reversed.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

noncomputable section

universe w v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The half-braiding of the dual of an object of the Drinfeld centre. -/
theorem halfBraiding_rightDual (Y : DrinfeldCenter C) (X : C) :
    (DrinfeldCenter.halfBraiding (Yᘁ : DrinfeldCenter C) X).hom =
      (𝟙 _ ⊗≫ (((DrinfeldCenter.forget C).obj Y)ᘁ ⊗ X) ◁
          η_ ((DrinfeldCenter.forget C).obj Y) ((DrinfeldCenter.forget C).obj Y)ᘁ ⊗≫
        ((DrinfeldCenter.forget C).obj Y)ᘁ ◁ (DrinfeldCenter.halfBraiding Y X).inv ▷
          ((DrinfeldCenter.forget C).obj Y)ᘁ ⊗≫
        ε_ ((DrinfeldCenter.forget C).obj Y) ((DrinfeldCenter.forget C).obj Y)ᘁ ▷
          (X ⊗ ((DrinfeldCenter.forget C).obj Y)ᘁ) ⊗≫ 𝟙 _ :
        ((DrinfeldCenter.forget C).obj Y)ᘁ ⊗ X ⟶ X ⊗ ((DrinfeldCenter.forget C).obj Y)ᘁ) :=
  rfl

/-- The colour of the vertex at which a loop coloured `X` crosses a strand coloured by an object `Y`
of the Drinfeld centre. The strand runs down and the loop to the right; the half-edges are the lower
one, the right one, the upper one and the left one. -/
def crossColour (Y : DrinfeldCenter C) (X : C) :
    𝟙_ C ⟶ lineObj [((DrinfeldCenter.forget C).obj Y, true), (X, true),
      ((DrinfeldCenter.forget C).obj Y, false), (X, false)] :=
  let P := (DrinfeldCenter.forget C).obj Y
  show 𝟙_ C ⟶ P ⊗ X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C from
    𝟙 _ ⊗≫ η_ X (Xᘁ : C) ⊗≫ X ◁ η_ P (Pᘁ : C) ▷ (Xᘁ : C) ⊗≫
      (DrinfeldCenter.halfBraiding Y X).inv ▷ ((Pᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _

/-- The crossing as a coevaluation of the strand whose dual half crosses the loop. -/
theorem crossColour_eq (Y : DrinfeldCenter C) (X : C) :
    crossColour Y X =
      η_ ((DrinfeldCenter.forget C).obj Y) (((DrinfeldCenter.forget C).obj Y)ᘁ : C) ≫
        (DrinfeldCenter.forget C).obj Y ◁
          (𝟙 _ ⊗≫ (((DrinfeldCenter.forget C).obj Y)ᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫
            (show (((DrinfeldCenter.forget C).obj Y)ᘁ : C) ⊗ X ⟶
                X ⊗ (((DrinfeldCenter.forget C).obj Y)ᘁ : C) from
              (DrinfeldCenter.halfBraiding (Yᘁ : DrinfeldCenter C) X).hom) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ :
            (((DrinfeldCenter.forget C).obj Y)ᘁ : C) ⟶
              X ⊗ (((DrinfeldCenter.forget C).obj Y)ᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C) := by
  set P := (DrinfeldCenter.forget C).obj Y with hP
  let c : 𝟙_ C ⟶ P ⊗ X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C :=
    𝟙 _ ⊗≫ η_ X (Xᘁ : C) ⊗≫ X ◁ η_ P (Pᘁ : C) ▷ (Xᘁ : C) ⊗≫
      (DrinfeldCenter.halfBraiding Y X).inv ▷ ((Pᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _
  have hc : crossColour Y X = c := rfl
  rw [hc]
  symm
  rw [halfBraiding_rightDual]
  calc
    _ = 𝟙 _ ⊗≫ (η_ P (Pᘁ : C) ▷ 𝟙_ C ≫ (P ⊗ (Pᘁ : C)) ◁ c) ⊗≫
          P ◁ ε_ P (Pᘁ : C) ▷ (X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C) ⊗≫ 𝟙 _ := by
      dsimp only [c]
      monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ (η_ P (Pᘁ : C) ▷ P ⊗≫ P ◁ ε_ P (Pᘁ : C)) ▷
          (X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = c := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

variable [PivotalCategoryB C]

/-- The crossing is parallel strands with the half-braiding between them. -/
theorem crossColour_eq_squareVal (Y : DrinfeldCenter C) (X : C) :
    crossColour Y X = squareVal [(X, true)] [((DrinfeldCenter.forget C).obj Y, true)]
      [((DrinfeldCenter.forget C).obj Y, true)] [(X, true)] rfl
      (X ◁ (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom ≫ (DrinfeldCenter.halfBraiding Y X).inv ≫
        (DrinfeldCenter.forget C).obj Y ◁ (ρ_ X).inv) := by
  set P := (DrinfeldCenter.forget C).obj Y with hP
  set f : lineObj [(X, true), (P, true)] ⟶ lineObj [(P, true), (X, true)] :=
    X ◁ (ρ_ P).hom ≫ (DrinfeldCenter.halfBraiding Y X).inv ≫ P ◁ (ρ_ X).inv with hf
  have h1 : linePairing.cup [(X, false)] = η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv :=
    cup_singleton _
  have h2 : linePairing.unit (P, false) = η_ P (Pᘁ : C) ≫ P ◁ (ρ_ (Pᘁ : C)).inv :=
    turnOn_opposite (P, false) rfl
  change _ = (linePairing.cup [(X, false)] ≫ inWord (o := lineLetter) [(X, true)] [(X, false)]
    (L := [(X, true), (X, false)]) (L' := [(X, true), (P, true), (P, false), (X, false)]) rfl rfl
    (linePairing.unit (P, false))) ≫ inWord (o := lineLetter) [] [(P, false), (X, false)] rfl rfl f
  rw [h1, h2]
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
    onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv,
    appIso_nil_inv, hf]
  dsimp only [lineLetter, listObj, opposite, _root_.StringNet.signed, Bool.not_true, Bool.not_false]
  unfold crossColour
  dsimp only
  monoidal

/-- **The crossing is the half-braiding**, read from the upper left to the lower right. -/
theorem strandEquiv_crossColour (k : Type w) [CommRing k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (Y : DrinfeldCenter C) (X : C)
    (h : [((DrinfeldCenter.forget C).obj Y, true), (X, true),
      ((DrinfeldCenter.forget C).obj Y, false), (X, false)] =
        ([((DrinfeldCenter.forget C).obj Y, true)] ++ [(X, true)]) ++
          oppositeLine ([(X, true)] ++ [((DrinfeldCenter.forget C).obj Y, true)])) :
    strandEquiv k X X _ _ h (crossColour Y X) =
      X ◁ (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom ≫ (DrinfeldCenter.halfBraiding Y X).inv ≫
        (ρ_ ((DrinfeldCenter.forget C).obj Y)).inv ▷ X := by
  let f : lineObj ([(X, true)] ++ [((DrinfeldCenter.forget C).obj Y, true)]) ⟶
      lineObj ([((DrinfeldCenter.forget C).obj Y, true)] ++ [(X, true)]) :=
    X ◁ (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom ≫ (DrinfeldCenter.halfBraiding Y X).inv ≫
      (DrinfeldCenter.forget C).obj Y ◁ (ρ_ X).inv
  have e : squareHom _ _ _ _ h (crossColour Y X) = f :=
    (congrArg (squareHom _ _ _ _ h) (crossColour_eq_squareVal Y X)).trans (squareHom_squareVal h f)
  rw [strandEquiv_apply, e]
  simp only [splitHom, strandIso, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv,
    f]
  dsimp only [lineLetter, listObj, _root_.StringNet.signed, List.cons_append, List.nil_append]
  monoidal

/-- A coevaluation with both ends reversed. -/
theorem turnOn_rightDual (X : C) : turnOn ((Xᘁ : C), false) =
    turnOn (X, true) ≫ (PivotalCategoryB.pivotalIso X).hom ▷ lineObj [(X, false)] := by
  change η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫ ((Xᘁ : C)ᘁ : C) ◁
    ((PivotalCategoryB.pivotalIso (Xᘁ : C)).inv ≫ (ρ_ (Xᘁ : C)).inv) =
      (η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv) ≫
        (PivotalCategoryB.pivotalIso X).hom ▷ ((Xᘁ : C) ⊗ 𝟙_ C)
  rw [show (PivotalCategoryB.pivotalIso (Xᘁ : C)).inv = ((PivotalCategoryB.pivotalIso X).hom)ᘁ from
      Iso.inv_ext (PivotalCategoryB.pivotalIso_rightDual_hom_comp X),
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange, ← Category.assoc,
    ← Category.assoc, ← coevaluation_comp_rightAdjointMate]

/-- **The crossing with all edges reversed** is the crossing for the dual object of the centre. -/
theorem letterCrossing_rightDual (Y : DrinfeldCenter C) (X : C) :
    letterCrossing (show Center C from (Yᘁ : DrinfeldCenter C)) ((Xᘁ : C), false) =
      crossColour Y X ≫
        ((PivotalCategoryB.pivotalIso ((DrinfeldCenter.forget C).obj Y)).hom ▷ _ ≫
          _ ◁ ((PivotalCategoryB.pivotalIso X).hom ▷ _) :
        lineObj [((DrinfeldCenter.forget C).obj Y, true), (X, true),
          ((DrinfeldCenter.forget C).obj Y, false), (X, false)] ⟶
        lineObj [(((DrinfeldCenter.forget C).obj Y)ᘁ, false), ((Xᘁ : C), false),
          (((DrinfeldCenter.forget C).obj Y)ᘁ, true), ((Xᘁ : C), true)]) := by
  set P := (DrinfeldCenter.forget C).obj Y with hP
  let b : ∀ U : C, (Pᘁ : C) ⊗ U ⟶ U ⊗ (Pᘁ : C) := fun U =>
    (DrinfeldCenter.halfBraiding (Yᘁ : DrinfeldCenter C) U).hom
  have hb : (Pᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).hom ≫ b ((Xᘁ : C)ᘁ : C) =
      b X ≫ (PivotalCategoryB.pivotalIso X).hom ▷ (Pᘁ : C) :=
    (show Center C from (Yᘁ : DrinfeldCenter C)).2.naturality (PivotalCategoryB.pivotalIso X).hom
  rw [crossColour_eq]
  change turnOn ((Pᘁ : C), false) ≫ insertLine [((Pᘁ : C), false), ((Pᘁ : C), true)] []
    (turnOn ((Xᘁ : C), false)) ≫ ((Pᘁ : C)ᘁ : C) ◁ ((α_ (Pᘁ : C) ((Xᘁ : C)ᘁ : C)
      ((Xᘁ : C) ⊗ 𝟙_ C)).inv ≫ b ((Xᘁ : C)ᘁ : C) ▷ ((Xᘁ : C) ⊗ 𝟙_ C) ≫
        (α_ ((Xᘁ : C)ᘁ : C) (Pᘁ : C) ((Xᘁ : C) ⊗ 𝟙_ C)).hom) =
    (η_ P (Pᘁ : C) ≫ P ◁ (𝟙 _ ⊗≫ (Pᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ b X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ :
      (Pᘁ : C) ⟶ X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C)) ≫
      (PivotalCategoryB.pivotalIso P).hom ▷ (X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C) ≫
        ((Pᘁ : C)ᘁ : C) ◁ ((PivotalCategoryB.pivotalIso X).hom ▷ ((Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C))
  rw [turnOn_rightDual, turnOn_rightDual,
    show turnOn (P, true) = η_ P (Pᘁ : C) ≫ P ◁ (ρ_ (Pᘁ : C)).inv from rfl,
    show turnOn (X, true) = η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv from rfl]
  simp only [insertLine, appIso_cons_hom, appIso_nil_hom, appIso_cons_inv, appIso_nil_inv]
  dsimp only [lineLetter, listObj, opposite, _root_.StringNet.signed, Bool.not_true, Bool.not_false]
  generalize (PivotalCategoryB.pivotalIso P).hom = p
  generalize (PivotalCategoryB.pivotalIso X).hom = x at hb
  calc
    _ = η_ P (Pᘁ : C) ≫ p ▷ (Pᘁ : C) ≫ ((Pᘁ : C)ᘁ : C) ◁ (𝟙 _ ⊗≫ (Pᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫
          ((Pᘁ : C) ◁ x ≫ b ((Xᘁ : C)ᘁ : C)) ▷ (Xᘁ : C) ⊗≫ 𝟙 _) := by
      monoidal
    _ = η_ P (Pᘁ : C) ≫ p ▷ (Pᘁ : C) ≫ ((Pᘁ : C)ᘁ : C) ◁ ((𝟙 _ ⊗≫ (Pᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫
          b X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ : (Pᘁ : C) ⟶ X ⊗ (Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C) ≫
            x ▷ ((Pᘁ : C) ⊗ (Xᘁ : C) ⊗ 𝟙_ C)) := by
      rw [hb]
      monoidal
    _ = _ := by
      rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, Category.assoc]

end Published5.StringNet
