/-
Insertion of plaquette loops at the vertices of a lattice with a boundary.
-/
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.LoopStrandSlide
import Canon.Lemmas.StringNet.LoopUnit
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Loops at the corners of a vertex

An edge with the label `X` between plaquettes with the colours `s` (on the left) and `t` (on the
right) carries, with the loops inserted, the label `s ⊗ (X ⊗ tᘁ)`; a boundary edge with the label
`m` next to a plaquette with the colour `s` carries `s ⊙ m`. Inserting the loops at a vertex
composes the vertex with one cup or cap, and two insertions are one insertion of the tensor
products of the colours.

* `TensorCat.GappedBoundary.bulkEdge`, `TensorCat.GappedBoundary.bulkMap`: the label of an edge
  and its functoriality in the colours and the label.
* `TensorCat.GappedBoundary.splitInsert`, `mergeInsert`, `inInsert`, `outInsert`: the insertion
  at the four kinds of vertices.
* `TensorCat.GappedBoundary.splitInsert_comp`, `mergeInsert_comp`, `inInsert_comp`: two insertions
  compose to one.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction StringNet

noncomputable section

namespace TensorCat.GappedBoundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Action

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] {M : Type u'} [Category.{v'} M]
  [MonoidalLeftAction C' M]

/-- The action of an associator. -/
theorem associator_hom_actionHomLeft (P Q R : C') (d : M) :
    (α_ P Q R).hom ⊵ₗ d = (αₗ (P ⊗ Q) R d).hom ≫ (αₗ P Q (R ⊙ₗ d)).hom ≫
      P ⊴ₗ (αₗ Q R d).inv ≫ (αₗ P (Q ⊗ R) d).inv := by
  rw [← associator_actionHom_assoc]
  simp

/-- The action of an inverse associator. -/
theorem associator_inv_actionHomLeft (P Q R : C') (d : M) :
    (α_ P Q R).inv ⊵ₗ d = (αₗ P (Q ⊗ R) d).hom ≫ P ⊴ₗ (αₗ Q R d).hom ≫
      (αₗ P Q (R ⊙ₗ d)).inv ≫ (αₗ (P ⊗ Q) R d).inv := by
  rw [← cancel_epi ((α_ P Q R).hom ⊵ₗ d), hom_inv_actionHomLeft, associator_hom_actionHomLeft]
  simp

end Action

/-- The label of a bulk edge between loops coloured `s` on its left and `t` on its right. -/
abbrev bulkEdge (s t X : C) : C := s ⊗ (X ⊗ (tᘁ : C))

/-- The map of labels of bulk edges: covariant in the left colour and the label, contravariant
in the right colour. -/
def bulkMap {s s' t t' X X' : C} (f : s ⟶ s') (g : t' ⟶ t) (h : X ⟶ X') :
    bulkEdge s t X ⟶ bulkEdge s' t' X' :=
  f ⊗ₘ (h ⊗ₘ gᘁ)

/-- Two pairs of loops along an edge are one pair of loops. -/
def bulkComp (s s' t t' X : C) :
    bulkEdge s t (bulkEdge s' t' X) ≅ bulkEdge (s ⊗ s') (t ⊗ t') X where
  hom := 𝟙 _ ⊗≫ (s ⊗ s') ◁ X ◁ (rightDualTensorIso t t').inv
  inv := (s ⊗ s') ◁ X ◁ (rightDualTensorIso t t').hom ⊗≫ 𝟙 _
  hom_inv_id := by
    calc
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ X ◁ ((rightDualTensorIso t t').inv ≫
            (rightDualTensorIso t t').hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  inv_hom_id := by
    calc
      _ = (s ⊗ s') ◁ X ◁ ((rightDualTensorIso t t').hom ≫ (rightDualTensorIso t t').inv) := by
        monoidal
      _ = _ := by rw [Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]

variable [PivotalCategoryB C]

/-- The insertion at a vertex that splits `a` into `b` and `c`, between the colours `sL`, `sM`,
`sR` of the three plaquettes. -/
def splitInsert (sL sM sR : C) {a b c : C} (φ : a ⟶ b ⊗ c) :
    bulkEdge sL sR a ⟶ bulkEdge sL sM b ⊗ bulkEdge sM sR c :=
  sL ◁ φ ▷ (sRᘁ : C) ⊗≫ (sL ⊗ b) ◁ pivotalCoevaluation sM ▷ (c ⊗ (sRᘁ : C)) ⊗≫ 𝟙 _

/-- The insertion at a vertex that merges `b` and `c` into `a`. -/
def mergeInsert (sL sM sR : C) {a b c : C} (φ : b ⊗ c ⟶ a) :
    bulkEdge sL sM b ⊗ bulkEdge sM sR c ⟶ bulkEdge sL sR a :=
  𝟙 _ ⊗≫ (sL ⊗ b) ◁ ε_ sM (sMᘁ : C) ▷ (c ⊗ (sRᘁ : C)) ⊗≫ sL ◁ φ ▷ (sRᘁ : C)

variable {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

/-- The cap at a boundary vertex whose bulk edge enters. -/
def capAt (A B x : C) : bulkEdge A B x ⊗ B ⟶ A ⊗ x :=
  𝟙 _ ⊗≫ (A ⊗ x) ◁ ε_ B (Bᘁ : C) ⊗≫ 𝟙 _

/-- The cup at a boundary vertex whose bulk edge leaves. -/
def cupAt (B A x : C) : B ⊗ x ⟶ bulkEdge B A x ⊗ A :=
  𝟙 _ ⊗≫ (B ⊗ x) ◁ pivotalCoevaluation A ⊗≫ 𝟙 _

/-- The insertion at a boundary vertex where the bulk edge `x` enters, between the colours `A`
after it and `B` before it along the boundary. -/
def inInsert (A B : C) {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    bulkEdge A B x ⊙ₗ B ⊙ₗ m ⟶ A ⊙ₗ n :=
  (αₗ (bulkEdge A B x) B m).inv ≫ capAt A B x ⊵ₗ m ≫ (αₗ A x m).hom ≫ A ⊴ₗ φ

/-- The insertion at a boundary vertex where the bulk edge `x` leaves. -/
def outInsert (B A : C) {x : C} {m n : M} (φ : m ⟶ x ⊙ₗ n) :
    B ⊙ₗ m ⟶ bulkEdge B A x ⊙ₗ A ⊙ₗ n :=
  B ⊴ₗ φ ≫ (αₗ B x n).inv ≫ cupAt B A x ⊵ₗ n ≫ (αₗ (bulkEdge B A x) A n).hom

/-- Two insertions at a splitting vertex are one. -/
theorem splitInsert_comp (sL sM sR tL tM tR : C) {a b c : C} (φ : a ⟶ b ⊗ c) :
    splitInsert sL sM sR (splitInsert tL tM tR φ) ≫
        ((bulkComp sL tL sM tM b).hom ⊗ₘ (bulkComp sM tM sR tR c).hom) =
      (bulkComp sL tL sR tR a).hom ≫ splitInsert (sL ⊗ tL) (sM ⊗ tM) (sR ⊗ tR) φ := by
  have hn : pivotalCoevaluation (sM ⊗ tM) = nestCorner (pivotalCoevaluation tM)
      (pivotalCoevaluation sM) ≫ (rightDualTensorIso sM tM).inv ▷ (sM ⊗ tM) := by
    rw [← pivotalCoevaluation_comp_rightDualTensorIso, Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  let F : (sL ⊗ tL) ⊗ a ⟶ ((sL ⊗ tL) ⊗ b ⊗ ((sM ⊗ tM)ᘁ : C)) ⊗ (sM ⊗ tM) ⊗ c :=
    (sL ⊗ tL) ◁ φ ⊗≫ ((sL ⊗ tL) ⊗ b) ◁ pivotalCoevaluation (sM ⊗ tM) ▷ c ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (F ▷ ((tRᘁ : C) ⊗ (sRᘁ : C)) ≫ _ ◁ (rightDualTensorIso sR tR).inv) ⊗≫ 𝟙 _ := by
      dsimp only [F, splitInsert, bulkComp, bulkEdge]
      rw [hn, tensorHom_def]
      dsimp only [nestCorner, insertCorner]
      monoidal
    _ = 𝟙 _ ⊗≫ (((sL ⊗ tL) ⊗ a) ◁ (rightDualTensorIso sR tR).inv ≫ F ▷ _) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [F, splitInsert, bulkComp, bulkEdge]
      monoidal

omit [PivotalCategoryB C] in
/-- Two insertions at a merging vertex are one. -/
theorem mergeInsert_comp (sL sM sR tL tM tR : C) {a b c : C} (φ : b ⊗ c ⟶ a) :
    mergeInsert sL sM sR (mergeInsert tL tM tR φ) ≫ (bulkComp sL tL sR tR a).hom =
      ((bulkComp sL tL sM tM b).hom ⊗ₘ (bulkComp sM tM sR tR c).hom) ≫
        mergeInsert (sL ⊗ tL) (sM ⊗ tM) (sR ⊗ tR) φ := by
  have hn : ε_ (sM ⊗ tM) ((sM ⊗ tM)ᘁ : C) = (rightDualTensorIso sM tM).hom ▷ (sM ⊗ tM) ≫
      nestEval (ε_ tM (tMᘁ : C)) (ε_ sM (sMᘁ : C)) :=
    (rightDualTensorIso_comp_nestEval sM tM).symm
  let F : ((sL ⊗ tL) ⊗ b ⊗ ((sM ⊗ tM)ᘁ : C)) ⊗ (sM ⊗ tM) ⊗ c ⟶ (sL ⊗ tL) ⊗ a :=
    𝟙 _ ⊗≫ ((sL ⊗ tL) ⊗ b) ◁ ε_ (sM ⊗ tM) ((sM ⊗ tM)ᘁ : C) ▷ c ⊗≫ (sL ⊗ tL) ◁ φ
  let G : ((sL ⊗ tL) ⊗ b ⊗ ((tMᘁ : C) ⊗ (sMᘁ : C))) ⊗ (sM ⊗ tM) ⊗ c ⟶ (sL ⊗ tL) ⊗ a :=
    𝟙 _ ⊗≫ ((sL ⊗ tL) ⊗ b) ◁ nestEval (ε_ tM (tMᘁ : C)) (ε_ sM (sMᘁ : C)) ▷ c ⊗≫
      (sL ⊗ tL) ◁ φ
  have hG : ((sL ⊗ tL) ◁ b ◁ (rightDualTensorIso sM tM).inv) ▷ ((sM ⊗ tM) ⊗ c) ≫ F = G := by
    have he : (rightDualTensorIso sM tM).inv ▷ (sM ⊗ tM) ≫ ε_ (sM ⊗ tM) ((sM ⊗ tM)ᘁ : C) =
        nestEval (ε_ tM (tMᘁ : C)) (ε_ sM (sMᘁ : C)) := by
      rw [hn, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    calc
      _ = 𝟙 _ ⊗≫ ((sL ⊗ tL) ⊗ b) ◁ ((rightDualTensorIso sM tM).inv ▷ (sM ⊗ tM) ≫
            ε_ (sM ⊗ tM) ((sM ⊗ tM)ᘁ : C)) ▷ c ⊗≫ (sL ⊗ tL) ◁ φ := by
        dsimp only [F]; monoidal
      _ = G := by rw [he]
  calc
    _ = 𝟙 _ ⊗≫ (G ▷ ((tRᘁ : C) ⊗ (sRᘁ : C)) ≫ _ ◁ (rightDualTensorIso sR tR).inv) ⊗≫ 𝟙 _ := by
      dsimp only [G, mergeInsert, bulkComp, bulkEdge, nestEval]
      monoidal
    _ = 𝟙 _ ⊗≫ (_ ◁ (rightDualTensorIso sR tR).inv ≫ G ▷ _) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      rw [← hG]
      dsimp only [F, mergeInsert, bulkComp, bulkEdge]
      rw [tensorHom_def']
      monoidal

omit [PivotalCategoryB C] in
/-- Two caps are one cap. -/
theorem capAt_comp (A B A' B' x : C) :
    (α_ (bulkEdge A B (bulkEdge A' B' x)) B B').inv ≫ capAt A B (bulkEdge A' B' x) ▷ B' ≫
        (α_ A (bulkEdge A' B' x) B').hom ≫ A ◁ capAt A' B' x ≫ (α_ A A' x).inv =
      (bulkComp A A' B B' x).hom ▷ (B ⊗ B') ≫ capAt (A ⊗ A') (B ⊗ B') x := by
  have he : (rightDualTensorIso B B').inv ▷ (B ⊗ B') ≫ ε_ (B ⊗ B') ((B ⊗ B')ᘁ : C) =
      nestEval (ε_ B' (B'ᘁ : C)) (ε_ B (Bᘁ : C)) := by
    rw [← rightDualTensorIso_comp_nestEval, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ A') ⊗ x) ◁ ((rightDualTensorIso B B').inv ▷ (B ⊗ B') ≫
          ε_ (B ⊗ B') ((B ⊗ B')ᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [capAt, bulkComp, bulkEdge]; monoidal
    _ = _ := by
      rw [he]
      dsimp only [capAt, nestEval, bulkEdge]
      monoidal

omit [PivotalCategoryB C] in
/-- Two insertions at a boundary vertex where the bulk edge enters are one. -/
theorem inInsert_comp (A B A' B' : C) {x : C} {m n : M} (φ : x ⊙ₗ m ⟶ n) :
    inInsert A B (inInsert A' B' φ) ≫ (αₗ A A' n).inv =
      (bulkComp A A' B B' x).hom ⊵ₗ (B ⊙ₗ B' ⊙ₗ m) ≫ _ ⊴ₗ (αₗ B B' m).inv ≫
        inInsert (A ⊗ A') (B ⊗ B') φ := by
  dsimp only [inInsert]
  conv_rhs => rw [← action_exchange_assoc, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_actionHomLeft_assoc, ← capAt_comp]
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    associator_hom_actionHomLeft, associator_inv_actionHomLeft, tensor_actionHomRight,
    actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc,
    actionHomRight_inv_hom_assoc]
  simp only [← actionHomRight_comp_assoc, ← actionHomRight_comp, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc]

end TensorCat.GappedBoundary
