/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphStrands
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.VertexMates
import Canon.Lemmas.FurtherTheory.RelativeModular.CutRow
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJDrawing

/-!
# Cutting presentations of coloured graphs on the sphere

A coloured graph on the sphere, cut at a point of an edge, becomes a graph in a strip with one
input and one output, both the end of the strand at the cut. Its closure is the given graph, and
it denotes the endomorphism `MarkedDrawing.cutEnd`
(`CategoryTheory.PivotalCategoryB.MarkedDrawing.exists_closeRight_eq`).

For the proof the strands on the left of the cut are carried round the sphere, one after the
other, to the right end of the row through the cut. When no strand is left there, the lower and
the upper part of the drawing are joined along all strands but the one that is cut.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u

namespace CategoryTheory.PivotalCategoryB

open FurtherTheory.GraphCut GraphParts

/-! ### Bending the first leg -/

section Bend

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X Y R : D}

/-- A morphism to the unit object with its first leg bent up on the left. -/
private def raiseFirst (Y : D) [ExactPairing Y X] (p : X ⊗ R ⟶ 𝟙_ D) : R ⟶ Y :=
  (λ_ R).inv ≫ η_ Y X ▷ R ≫ (α_ Y X R).hom ≫ Y ◁ p ≫ (ρ_ Y).hom

private theorem raiseFirst_evaluation (Y : D) [ExactPairing Y X] (p : X ⊗ R ⟶ 𝟙_ D) :
    X ◁ raiseFirst Y p ≫ ε_ Y X = p := by
  refine Eq.trans ?_ ((tensorLeftHomEquiv R Y X (𝟙_ D)).symm_apply_apply p)
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, raiseFirst]
  monoidal

variable [ExactPairing X Y] [ExactPairing Y X]

/-- A composite through the unit object, with the first legs bent and the strand closed. -/
private theorem coevaluation_bent_evaluation (i : 𝟙_ D ⟶ X ⊗ R) (p : X ⊗ R ⟶ 𝟙_ D) :
    η_ X Y ≫ X ◁ (Pivotal.splitFirst Y i ≫ raiseFirst Y p) ≫ ε_ Y X = i ≫ p := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, raiseFirst_evaluation,
    ← Category.assoc, Pivotal.coevaluation_splitFirst]

/-- The first strand, closed on the left. -/
private theorem leftPartialTrace_through_unit (i : 𝟙_ D ⟶ X ⊗ R) (p : X ⊗ R ⟶ 𝟙_ D) :
    Pivotal.leftPartialTrace X Y (p ≫ i) = raiseFirst Y p ≫ Pivotal.splitFirst Y i := by
  dsimp only [Pivotal.leftPartialTrace, raiseFirst, Pivotal.splitFirst]
  monoidal

/-- A bent strand, closed on the right. -/
private theorem rightPartialTrace_bent {S : D} (f : S ⟶ Y) (g : Y ⟶ R) :
    Pivotal.rightPartialTrace X Y ((f ▷ X ≫ ε_ X Y) ≫ η_ Y X ≫ g ▷ X) = f ≫ g := by
  have h : Pivotal.rightPartialTrace X Y (ε_ X Y ≫ η_ Y X) = 𝟙 Y := by
    dsimp only [Pivotal.rightPartialTrace]
    calc
      _ = 𝟙 _ ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ (η_ Y X ▷ Y ⊗≫ Y ◁ ε_ Y X) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
        monoidal
  rw [Category.assoc, Pivotal.rightPartialTrace_comp_left, ← Category.assoc,
    Pivotal.rightPartialTrace_comp_right, h, Category.id_comp]

end Bend

/-! ### Bent parts of drawings -/

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {T : Type w} (K : T → SignedCoupon obj) (x : L) (b : Bool) {R : List (L × Bool)}

/-- The upper part of a drawing with its first strand bent up on the left. -/
private def raised (p : drawingRow K ((x, b) :: R) ⟶ drawingRow K []) :
    drawingRow K R ⟶ drawingRow K [(x, !b)] :=
  (rightStrands R).map (cupLeft K x b) ≫ (leftStrands [(x, !b)]).map p

/-- The lower part of a drawing with its first strand bent down on the left. -/
private def lowered (i : drawingRow K [] ⟶ drawingRow K ((x, b) :: R)) :
    drawingRow K [(x, !b)] ⟶ drawingRow K R :=
  (leftStrands [(x, !b)]).map i ≫ (rightStrands R).map (capLeft K x b)

/-- A part with one end below and one above, turned upside down. -/
private def turned (d : drawingRow K [(x, !b)] ⟶ drawingRow K [(x, !b)]) :
    drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)] :=
  (leftStrands [(x, b)]).map (cupLeft K x b) ≫
    (leftStrands [(x, b)]).map ((rightStrands [(x, b)]).map d) ≫
      (rightStrands [(x, b)]).map (capRight K x b)

variable [PivotalCategoryB C]

@[instance_reducible]
private def strandDual : ExactPairing (strand K (x, b)) (strand K (x, !b)) :=
  strandPairing K rfl

@[instance_reducible]
private def strandDual' : ExactPairing (strand K (x, !b)) (strand K (x, b)) :=
  strandPairing K (by simp)

attribute [local instance] strandDual strandDual'

private theorem part_cupRight : (part K).map (cupRight K x b) =
    η_ (strand K (x, b)) (strand K (x, !b)) := by
  cases b <;> rfl

private theorem part_capLeft : (part K).map (capLeft K x b) =
    ε_ (strand K (x, b)) (strand K (x, !b)) := by
  cases b <;> rfl

private theorem part_cupLeft : (part K).map (cupLeft K x b) =
    η_ (strand K (x, !b)) (strand K (x, b)) := by
  cases b <;> rfl

private theorem part_capRight : (part K).map (capRight K x b) =
    ε_ (strand K (x, !b)) (strand K (x, b)) := by
  cases b <;> rfl

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem comp_eq_of_id {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    f ≫ g = 𝟙 A ≫ f ≫ 𝟙 B ≫ g ≫ 𝟙 E := by
  simp

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem comp_comp_eq_of_id {A B E F : C} (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ F) :
    f ≫ g ≫ h = 𝟙 A ≫ f ≫ g ≫ 𝟙 E ≫ h ≫ 𝟙 F := by
  simp

private theorem part_raised (p : drawingRow K ((x, b) :: R) ⟶ drawingRow K []) :
    (part K).map (raised K x b p) = raiseFirst (X := strand K (x, b)) (R := (R : GraphParts K))
      (strand K (x, !b)) ((part K).map p) := by
  have h : (part K).map (raised K x b p) = (part K).map (cupLeft K x b) ▷ (R : GraphParts K) ≫
      strand K (x, !b) ◁ (part K).map p := rfl
  rw [h, part_cupLeft]
  exact comp_eq_of_id _ _

private theorem part_lowered (i : drawingRow K [] ⟶ drawingRow K ((x, b) :: R)) :
    (part K).map (lowered K x b i) = Pivotal.splitFirst (A := strand K (x, b))
      (W := (R : GraphParts K)) (strand K (x, !b)) ((part K).map i) := by
  have h : (part K).map (lowered K x b i) = strand K (x, !b) ◁ (part K).map i ≫
      (part K).map (capLeft K x b) ▷ (R : GraphParts K) := rfl
  rw [h, part_capLeft]
  exact comp_eq_of_id _ _

private theorem part_turned (d : drawingRow K [(x, !b)] ⟶ drawingRow K [(x, !b)]) :
    (part K).map (turned K x b d) = Pivotal.rightMate (strand K (x, !b)) (strand K (x, b))
      (strand K (x, !b)) (strand K (x, b)) ((part K).map d) := by
  have h : (part K).map (turned K x b d) = strand K (x, b) ◁ (part K).map (cupLeft K x b) ≫
      strand K (x, b) ◁ ((part K).map d ▷ strand K (x, b)) ≫
        (part K).map (capRight K x b) ▷ strand K (x, b) := rfl
  rw [h, part_cupLeft, part_capRight]
  exact comp_comp_eq_of_id _ _ _

private theorem part_close (i : drawingRow K [] ⟶ drawingRow K ((x, b) :: R))
    (p : drawingRow K ((x, b) :: R) ⟶ drawingRow K []) :
    (part K).map (cupRight K x b ≫ (leftStrands [(x, b)]).map (lowered K x b i ≫ raised K x b p) ≫
      capRight K x b) = (part K).map (i ≫ p) := by
  have h := coevaluation_bent_evaluation (X := strand K (x, b)) (Y := strand K (x, !b))
    (R := (R : GraphParts K)) ((part K).map i) ((part K).map p)
  rw [← part_lowered, ← part_raised, ← part_cupRight, ← part_capRight] at h
  exact h

/-- The first strand of a row may be carried round the sphere to the last place. -/
private theorem mk_carried (i : drawingRow K [] ⟶ drawingRow K ((x, b) :: R))
    (p : drawingRow K ((x, b) :: R) ⟶ drawingRow K []) :
    Quot.mk (SphereMove K) ((cupLeft K x b ≫ (rightStrands [(x, b)]).map (lowered K x b i)) ≫
      (rightStrands [(x, b)]).map (raised K x b p) ≫ capLeft K x b) =
      Quot.mk (SphereMove K) (i ≫ p) := by
  have h := Quot.sound (r := SphereMove K) (.inr (.inr (.inr (.inr
    ⟨x, !b, lowered K x b i ≫ raised K x b p, rfl, rfl⟩))))
  refine Eq.trans (congrArg (Quot.mk _) (?_ : _ = cupLeft K x b ≫
    (rightStrands [(x, b)]).map (lowered K x b i ≫ raised K x b p) ≫ capLeft K x b))
    (Eq.trans ?_ (congrArg graph (part_close K x b i p)))
  · have hm := (rightStrands [(x, b)]).map_comp (lowered K x b i) (raised K x b p)
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ capLeft K x b) hm.symm)
  · cases b
    · exact h
    · exact h

/-- A drawing cut at the first strand of a row, closed again. -/
private theorem mk_closeRight (i : drawingRow K [] ⟶ drawingRow K ((x, b) :: R))
    (p : drawingRow K ((x, b) :: R) ⟶ drawingRow K []) :
    Quot.mk (SphereMove K)
      (closeRight K x b (turned K x b (lowered K x b i ≫ raised K x b p))) =
      Quot.mk (SphereMove K) (i ≫ p) := by
  have h := Pivotal.rightMate_evaluation (X := strand K (x, !b)) (X' := strand K (x, b))
    (Y := strand K (x, !b)) (Y' := strand K (x, b))
    ((part K).map (lowered K x b i ≫ raised K x b p))
  have h' := (congrArg₂ (fun s t => s ▷ strand K (x, !b) ≫ t)
    (part_turned K x b (lowered K x b i ≫ raised K x b p)) (part_capRight K x b)).trans (h.trans
      (congrArg (fun t => strand K (x, b) ◁ (part K).map (lowered K x b i ≫ raised K x b p) ≫ t)
        (part_capRight K x b).symm))
  have h'' : (part K).map (closeRight K x b (turned K x b (lowered K x b i ≫ raised K x b p))) =
      (part K).map (i ≫ p) :=
    Eq.trans (congrArg (fun t => (part K).map (cupRight K x b) ≫ t) h') (part_close K x b i p)
  exact congrArg graph h''

end Drawing

/-! ### The morphisms of the bent parts -/

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (x : C)
  (b : Bool) {R : List (C × Bool)}

private theorem joinIso_nil (a : List (C × Bool)) : joinIso [] a = (λ_ (rowOf a)).symm :=
  Iso.ext (Category.id_comp _)

private theorem joinIso_pair_hom (e e' : C × Bool) (a : List (C × Bool)) :
    (joinIso [e, e'] a).hom = (joinIso [e] (e' :: a)).hom ≫
      signedEnd id e ◁ (consIso e' a).hom ≫ (α_ _ _ _).inv := by
  have h := joinIso_assoc [e] [e'] a
  have h1 : (joinIso [e] [e']).hom = 𝟙 _ := Category.id_comp _
  rw [joinIso_singleton e' a, h1, id_whiskerRight, Category.comp_id] at h
  exact h.trans (Category.id_comp _)

omit [RightRigidCategory C] in
private theorem raised_aux {A B J T S : C} (η' : 𝟙_ C ⟶ B ⊗ A) (p : T ⟶ 𝟙_ C) (i₁ : S ≅ 𝟙_ C ⊗ S)
    (i₂ : J ≅ (B ⊗ A) ⊗ S) (i₃ : J ≅ B ⊗ T) (i₄ : B ≅ B ⊗ 𝟙_ C) (c : T ≅ A ⊗ S)
    (h₁ : i₁ = (λ_ S).symm) (h₂ : i₂.hom = i₃.hom ≫ B ◁ c.hom ≫ (α_ B A S).inv)
    (h₄ : i₄ = (ρ_ B).symm) :
    (i₁.hom ≫ η' ▷ S ≫ i₂.inv) ≫ i₃.hom ≫ B ◁ p ≫ i₄.inv =
      (λ_ S).inv ≫ η' ▷ S ≫ (α_ B A S).hom ≫ B ◁ (c.inv ≫ p) ≫ (ρ_ B).hom := by
  have h : i₂.inv ≫ i₃.hom = (α_ B A S).hom ≫ B ◁ c.inv := by
    rw [Iso.inv_comp_eq, h₂]
    simp
  subst h₁ h₄
  simp [reassoc_of% h]

omit [RightRigidCategory C] in
private theorem lowered_aux {A B J T S : C} (ε' : B ⊗ A ⟶ 𝟙_ C) (i : 𝟙_ C ⟶ T)
    (i₁ : S ≅ 𝟙_ C ⊗ S) (i₂ : J ≅ (B ⊗ A) ⊗ S) (i₃ : J ≅ B ⊗ T) (i₄ : B ≅ B ⊗ 𝟙_ C)
    (c : T ≅ A ⊗ S) (h₁ : i₁ = (λ_ S).symm)
    (h₂ : i₂.hom = i₃.hom ≫ B ◁ c.hom ≫ (α_ B A S).inv) (h₄ : i₄ = (ρ_ B).symm) :
    (i₄.hom ≫ B ◁ i ≫ i₃.inv) ≫ i₂.hom ≫ ε' ▷ S ≫ i₁.inv =
      (ρ_ B).inv ≫ B ◁ (i ≫ c.hom) ≫ (α_ B A S).inv ≫ ε' ▷ S ≫ (λ_ S).hom := by
  subst h₁ h₄
  simp [h₂]

omit [RightRigidCategory C] in
private theorem turned_aux {A B J : C} (η' : 𝟙_ C ⟶ B ⊗ A) (ε' : A ⊗ B ⟶ 𝟙_ C) (d : B ⟶ B)
    (i₁ : A ≅ A ⊗ 𝟙_ C) (i₂ : J ≅ A ⊗ (B ⊗ A)) (i₃ : B ⊗ A ≅ B ⊗ A) (i₄ : J ≅ (A ⊗ B) ⊗ A)
    (i₅ : A ≅ 𝟙_ C ⊗ A) (h₁ : i₁ = (ρ_ A).symm) (h₃ : i₃ = Iso.refl _)
    (h₄ : i₄.hom = i₂.hom ≫ (α_ A B A).inv) (h₅ : i₅ = (λ_ A).symm) :
    (i₁.hom ≫ A ◁ η' ≫ i₂.inv) ≫ (i₂.hom ≫ A ◁ (i₃.hom ≫ d ▷ A ≫ i₃.inv) ≫ i₂.inv) ≫
        i₄.hom ≫ ε' ▷ A ≫ i₅.inv =
      (ρ_ A).inv ≫ A ◁ η' ≫ A ◁ (d ▷ A) ≫ (α_ A B A).inv ≫ ε' ▷ A ≫ (λ_ A).hom := by
  subst h₁ h₃ h₅
  simp [h₄]

omit [RightRigidCategory C] in
private theorem carried_aux {A B J S : C} (ε' : B ⊗ A ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ B ⊗ A) (f : S ⟶ B)
    (g : B ⟶ S) (i₁ : J ≅ S ⊗ A) (i₂ : B ⊗ A ≅ B ⊗ A) (h₂ : i₂ = Iso.refl _) :
    i₁.inv ≫ ((i₁.hom ≫ f ▷ A ≫ i₂.inv) ≫ ε' ≫ η' ≫ i₂.hom ≫ g ▷ A ≫ i₁.inv) ≫ i₁.hom =
      (f ▷ A ≫ ε') ≫ η' ≫ g ▷ A := by
  subst h₂
  simp

variable [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- All strands but the first one, closed on the right. -/
private theorem ptrRight_through_unit {V W S : C} [ExactPairing V W] [ExactPairing W V]
    (h : Pivotal.MatesAgree W V W (Wᘁ : C) (𝟙 W)) (i : 𝟙_ C ⟶ V ⊗ S) (p : V ⊗ S ⟶ 𝟙_ C) :
    ptrRight S (p ≫ i) = Pivotal.rightMate W V W V (Pivotal.splitFirst W i ≫ raiseFirst W p) := by
  have h1 : ptrRight W (ε_ W V ≫ η_ V W) = 𝟙 V := by
    rw [ptrRight, ← Pivotal.rightPartialTrace_eq_of_matesAgree W V _ h]
    simpa using rightPartialTrace_bent (X := W) (Y := V) (𝟙 V) (𝟙 V)
  conv_lhs => rw [← raiseFirst_evaluation W p, ← Pivotal.coevaluation_splitFirst W i]
  rw [Category.assoc, ptrRight_cyclic, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc (ε_ W V), ← ptrRight_cyclic,
    ← Category.assoc, ← Pivotal.rightMate_evaluation (X := W) (X' := V), Category.assoc,
    ptrRight_comp_left, h1, Category.comp_id]

@[instance_reducible]
private def endDual : ExactPairing (signedEnd id (x, b)) (signedEnd id (x, !b)) :=
  endPairing (e := (x, b)) (e' := (x, !b)) rfl

@[instance_reducible]
private def endDual' : ExactPairing (signedEnd id (x, !b)) (signedEnd id (x, b)) :=
  endPairing (e := (x, !b)) (e' := (x, b)) (by simp)

attribute [local instance] endDual endDual'

private theorem map_cupLeft : (denote (graphCoupons C)).map (cupLeft (graphCoupons C) x b) =
    η_ (signedEnd id (x, !b)) (signedEnd id (x, b)) := by
  cases b
  · exact (denote_map_turn_false (K := graphCoupons C) x).2.2.1
  · exact denote_map_cupLeft_true x

private theorem map_capLeft : (denote (graphCoupons C)).map (capLeft (graphCoupons C) x b) =
    ε_ (signedEnd id (x, b)) (signedEnd id (x, !b)) := by
  cases b
  · exact (denote_map_turn_false (K := graphCoupons C) x).2.1
  · exact denote_map_capLeft_true x

private theorem map_capRight : (denote (graphCoupons C)).map (capRight (graphCoupons C) x b) =
    ε_ (signedEnd id (x, !b)) (signedEnd id (x, b)) := by
  cases b
  · exact (denote_map_turn_false (K := graphCoupons C) x).2.2.2
  · exact denote_map_capRight_true x

private theorem map_raised (p : drawingRow (graphCoupons C) ((x, b) :: R) ⟶
    drawingRow (graphCoupons C) []) :
    (denote (graphCoupons C)).map (raised (graphCoupons C) x b p) =
      raiseFirst (signedEnd id (x, !b))
        ((consIso (x, b) R).inv ≫ (denote (graphCoupons C)).map p) := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    ((map_rightStrands R _).trans (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (map_cupLeft x b)))
    (map_leftStrands [(x, !b)] p))).trans ?_
  exact raised_aux _ _ _ _ _ _ _ (joinIso_nil R) (joinIso_pair_hom _ _ _)
    (Iso.ext (Category.id_comp _))

private theorem map_lowered (i : drawingRow (graphCoupons C) [] ⟶
    drawingRow (graphCoupons C) ((x, b) :: R)) :
    (denote (graphCoupons C)).map (lowered (graphCoupons C) x b i) =
      Pivotal.splitFirst (signedEnd id (x, !b))
        ((denote (graphCoupons C)).map i ≫ (consIso (x, b) R).hom) := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (map_leftStrands [(x, !b)] i)
    ((map_rightStrands R _).trans (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (map_capLeft x b))))).trans ?_
  exact lowered_aux _ _ _ _ _ _ _ (joinIso_nil R) (joinIso_pair_hom _ _ _)
    (Iso.ext (Category.id_comp _))

private theorem map_turned (d : drawingRow (graphCoupons C) [(x, !b)] ⟶
    drawingRow (graphCoupons C) [(x, !b)]) :
    (denote (graphCoupons C)).map (turned (graphCoupons C) x b d) =
      Pivotal.rightMate (signedEnd id (x, !b)) (signedEnd id (x, b)) (signedEnd id (x, !b))
        (signedEnd id (x, b)) ((denote (graphCoupons C)).map d) := by
  refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    ((map_leftStrands [(x, b)] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _) (map_cupLeft x b)))
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (map_among [(x, b)] [(x, b)] d)
      ((map_rightStrands [(x, b)] _).trans
        (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (map_capRight x b))))))).trans ?_
  refine turned_aux (A := signedEnd id (x, b)) (B := signedEnd id (x, !b)) _ _ _
    (joinIso [(x, b)] []) (joinIso [(x, b)] ([(x, !b)] ++ [(x, b)])) (joinIso [(x, !b)] [(x, b)])
    (joinIso [(x, b), (x, !b)] [(x, b)]) (joinIso [] [(x, b)]) (Iso.ext (Category.id_comp _))
    (Iso.ext (Category.id_comp _)) ?_ (joinIso_nil [(x, b)])
  refine (joinIso_pair_hom (x, b) (x, !b) [(x, b)]).trans (congrArg _ ?_)
  exact (congrArg (· ≫ (α_ _ _ _).inv) (MonoidalCategory.whiskerLeft_id _ _)).trans
    (Category.id_comp _)

private theorem endPairing_matesAgree : Pivotal.MatesAgree (signedEnd id (x, b))
    (signedEnd id (x, !b)) (signedEnd id (x, b)) ((signedEnd id (x, b))ᘁ : C)
      (𝟙 (signedEnd id (x, b))) :=
  endPairing_compatible (e := (x, b)) (e' := (x, !b)) rfl (by simp)

private theorem endPairing_matesAgree' : Pivotal.MatesAgree (signedEnd id (x, !b))
    (signedEnd id (x, b)) (signedEnd id (x, !b)) ((signedEnd id (x, !b))ᘁ : C)
      (𝟙 (signedEnd id (x, !b))) :=
  endPairing_compatible (e := (x, !b)) (e' := (x, b)) (by simp) rfl

/-- The first strand of a row, closed on the left. -/
private theorem ptrLeft_consIso (p : rowOf ((x, b) :: R) ⟶ 𝟙_ C)
    (i : 𝟙_ C ⟶ rowOf ((x, b) :: R)) :
    ptrLeft (signedEnd id (x, b)) ((consIso (x, b) R).inv ≫ (p ≫ i) ≫ (consIso (x, b) R).hom) =
      raiseFirst (signedEnd id (x, !b)) ((consIso (x, b) R).inv ≫ p) ≫
        Pivotal.splitFirst (signedEnd id (x, !b)) (i ≫ (consIso (x, b) R).hom) := by
  rw [← leftPartialTrace_through_unit,
    Pivotal.leftPartialTrace_eq_of_matesAgree _ _ _ (endPairing_matesAgree x b)]
  simp [ptrLeft]

/-- The strands after the first one, closed on the right. -/
private theorem ptrRight_consIso (p : rowOf ((x, b) :: R) ⟶ 𝟙_ C)
    (i : 𝟙_ C ⟶ rowOf ((x, b) :: R)) :
    ptrRight (rowOf R) ((consIso (x, b) R).inv ≫ (p ≫ i) ≫ (consIso (x, b) R).hom) =
      Pivotal.rightMate (signedEnd id (x, !b)) (signedEnd id (x, b)) (signedEnd id (x, !b))
        (signedEnd id (x, b))
        (Pivotal.splitFirst (signedEnd id (x, !b)) (i ≫ (consIso (x, b) R).hom) ≫
          raiseFirst (signedEnd id (x, !b)) ((consIso (x, b) R).inv ≫ p)) := by
  rw [← ptrRight_through_unit (endPairing_matesAgree' x b)]
  simp

/-- A strand carried round to the right end of a row, closed there. -/
private theorem closeRightRow_carried (f : rowOf R ⟶ signedEnd id (x, !b))
    (g : signedEnd id (x, !b) ⟶ rowOf R) :
    closeRightRow [(x, b)] (((joinIso R [(x, b)]).hom ≫ f ▷ signedEnd id (x, b) ≫
          (joinIso [(x, !b)] [(x, b)]).inv) ≫ ε_ (signedEnd id (x, b)) (signedEnd id (x, !b)) ≫
        η_ (signedEnd id (x, !b)) (signedEnd id (x, b)) ≫ (joinIso [(x, !b)] [(x, b)]).hom ≫
          g ▷ signedEnd id (x, b) ≫ (joinIso R [(x, b)]).inv) = f ≫ g := by
  have h := Pivotal.rightPartialTrace_eq_of_matesAgree _ _ _ (endPairing_matesAgree x b)
    ((f ▷ signedEnd id (x, b) ≫ ε_ (signedEnd id (x, b)) (signedEnd id (x, !b))) ≫
      η_ (signedEnd id (x, !b)) (signedEnd id (x, b)) ≫ g ▷ signedEnd id (x, b))
  refine Eq.trans (congrArg (ptrRight (signedEnd id (x, b))) ?_)
    (h.symm.trans (rightPartialTrace_bent f g))
  exact carried_aux _ _ f g (joinIso R [(x, b)]) (joinIso [(x, !b)] [(x, b)])
    (Iso.ext (Category.id_comp _))

end Value

/-! ### The graph with one input and one output -/

section Cut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] endDual endDual'

/-- A strand on the left of the cut may be carried round to the right end of the row. -/
private theorem cutRow_carried (x : C) (s : Bool) (e : C × Bool) (b a : List (C × Bool))
    (i : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) ((x, s) :: (b ++ e :: a)))
    (p : drawingRow (graphCoupons C) ((x, s) :: (b ++ e :: a)) ⟶ drawingRow (graphCoupons C) [])
    {E : rowOf ((x, s) :: (b ++ e :: a)) ⟶ rowOf ((x, s) :: (b ++ e :: a))}
    (hE : E = (denote (graphCoupons C)).map p ≫ (denote (graphCoupons C)).map i)
    {F : rowOf ((b ++ e :: a) ++ [(x, s)]) ⟶ rowOf ((b ++ e :: a) ++ [(x, s)])}
    (hF : F = (denote (graphCoupons C)).map
        ((rightStrands [(x, s)]).map (raised (graphCoupons C) x s p) ≫
          capLeft (graphCoupons C) x s) ≫
      (denote (graphCoupons C)).map (cupLeft (graphCoupons C) x s ≫
        (rightStrands [(x, s)]).map (lowered (graphCoupons C) x s i))) :
    cutRow b e a (closeRightRow [(x, s)] F) = cutRow ((x, s) :: b) e a E := by
  have h1 : closeRightRow [(x, s)] F =
      (denote (graphCoupons C)).map (raised (graphCoupons C) x s p) ≫
        (denote (graphCoupons C)).map (lowered (graphCoupons C) x s i) := by
    refine (congrArg (closeRightRow [(x, s)]) (hF.trans ?_)).trans
      (closeRightRow_carried x s (R := b ++ e :: a) _ _)
    refine (congrArg₂ (· ≫ ·) ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      (map_rightStrands [(x, s)] (raised (graphCoupons C) x s p)) (map_capLeft x s)))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (map_cupLeft x s)
        (map_rightStrands [(x, s)] (lowered (graphCoupons C) x s i))))).trans ?_
    exact Category.assoc _ _ _
  have h2 : ptrLeft (signedEnd id (x, s)) ((consIso (x, s) (b ++ e :: a)).inv ≫ E ≫
      (consIso (x, s) (b ++ e :: a)).hom) =
        (denote (graphCoupons C)).map (raised (graphCoupons C) x s p) ≫
          (denote (graphCoupons C)).map (lowered (graphCoupons C) x s i) := by
    subst hE
    exact (ptrLeft_consIso x s (R := b ++ e :: a) _ _).trans
      (congrArg₂ (· ≫ ·) (map_raised x s p) (map_lowered x s i)).symm
  rw [cutRow_cons, h1, h2]

private theorem exists_closeRight_eq_aux (e : C × Bool) :
    ∀ (b a r : List (C × Bool)) (hr : r = b ++ e :: a)
      (i : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
      (p : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []),
      ∃ d : drawingRow (graphCoupons C) [e] ⟶ drawingRow (graphCoupons C) [e],
        Quot.mk (SphereMove (graphCoupons C)) (closeRight (graphCoupons C) e.1 e.2 d) =
          Quot.mk (SphereMove (graphCoupons C)) (i ≫ p) ∧
        (denote (graphCoupons C)).map d = cutRow b e a (eqToHom (congrArg rowOf hr.symm) ≫
          ((denote (graphCoupons C)).map p ≫ (denote (graphCoupons C)).map i) ≫
            eqToHom (congrArg rowOf hr))
  | [], a, r, hr, i, p => by
    obtain ⟨x, s⟩ := e
    subst hr
    refine ⟨turned _ x s (lowered _ x s i ≫ raised _ x s p), mk_closeRight _ x s i p,
      (map_turned x s _).trans ?_⟩
    refine Eq.trans (congrArg (Pivotal.rightMate _ (signedEnd id (x, s)) _ (signedEnd id (x, s)))
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (map_lowered x s i) (map_raised x s p))))
      ((ptrRight_consIso x s (R := a) _ _).symm.trans
        (Eq.trans ?_ (cutRow_nil (x, s) a _).symm))
    refine congrArg (fun t => ptrRight (rowOf a) ((consIso (x, s) a).inv ≫ t ≫
      (consIso (x, s) a).hom)) ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | (x, s) :: b, a, r, hr, i, p => by
    subst hr
    obtain ⟨d, h₁, h₂⟩ := exists_closeRight_eq_aux e b (a ++ [(x, s)])
      ((b ++ e :: a) ++ [(x, s)]) (List.append_assoc b (e :: a) [(x, s)])
      (cupLeft _ x s ≫ (rightStrands [(x, s)]).map (lowered _ x s i))
      ((rightStrands [(x, s)]).map (raised _ x s p) ≫ capLeft _ x s)
    refine ⟨d, h₁.trans (mk_carried _ x s i p), h₂.trans
      ((cutRow_append_right b e a [(x, s)] _).trans (cutRow_carried x s e b a i p ?_ rfl))⟩
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- **Cutting presentations.** A coloured graph on the sphere with a point of an edge is the
closure of a graph with one input and one output, both the end of the edge at this point, and that
graph denotes the endomorphism `cutEnd`. -/
theorem MarkedDrawing.exists_closeRight_eq (P : MarkedDrawing C) :
    ∃ d : drawingRow (graphCoupons C) [P.edge] ⟶ drawingRow (graphCoupons C) [P.edge],
      Quot.mk (SphereMove (graphCoupons C)) (closeRight (graphCoupons C) P.edge.1 P.edge.2 d) =
        Quot.mk (SphereMove (graphCoupons C)) (P.lower ≫ P.upper) ∧
      (denote (graphCoupons C)).map d = P.cutEnd := by
  obtain ⟨d, h₁, h₂⟩ := exists_closeRight_eq_aux P.edge P.before P.after _ rfl P.lower P.upper
  refine ⟨d, h₁, h₂.trans (Eq.trans ?_ (cutEnd_eq_cutRow P).symm)⟩
  exact congrArg (cutRow P.before P.edge P.after) ((Category.id_comp _).trans (Category.comp_id _))

end Cut

end CategoryTheory.PivotalCategoryB
