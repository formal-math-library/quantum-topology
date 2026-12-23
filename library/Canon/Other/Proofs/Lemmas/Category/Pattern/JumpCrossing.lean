import Canon.Other.Proofs.FactorizationHomology.GluingPattern
import Canon.Other.Proofs.Lemmas.Category.Pattern.Jump

/-!
# Jumps round two handles and their crossing

Two objects at the feet of two handles jump in either order. For unlinked, nested and linked
handles, the first jumping first, the two composites differ by exactly the braiding, the nested and
the linked crossing of the coend algebra, so jumps into an algebra commute if and only if the two
copies are exchanged by that crossing. An object comes to the front beneath the others by inverse
braidings and goes back beneath them by braidings.

## Main results

* `Canon.CoendAlgebra.unlinked_jumps_commute_iff`
* `Canon.CoendAlgebra.nested_jumps_commute_iff`
* `Canon.CoendAlgebra.linked_jumps_commute_iff`
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object braided past `Z` draws its coevaluation to the other side. -/
theorem coevaluation_comp_braiding (V x Z : C) [ExactPairing V x] :
    (λ_ Z).inv ≫ η_ V x ▷ Z ≫ (α_ _ _ _).hom ≫ V ◁ (β_ x Z).hom =
      (ρ_ Z).inv ≫ Z ◁ η_ V x ≫ (α_ _ _ _).inv ≫ (β_ V Z).inv ▷ x ≫ (α_ _ _ _).hom := by
  have h : V ◁ (β_ x Z).hom =
      (α_ _ _ _).inv ≫ (β_ (V ⊗ x) Z).hom ≫ (α_ _ _ _).inv ≫ (β_ V Z).inv ▷ x ≫
        (α_ _ _ _).hom := by
    simp [BraidedCategory.braiding_tensor_left_hom]
  rw [h, Iso.hom_inv_id_assoc, BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left]
  simp

/-- Braiding two objects under the nested coevaluation is braiding their duals. -/
theorem tensor_coevaluation_comp_braiding (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    @coevaluation C _ _ (W ⊗ V) (x ⊗ y) ExactPairing.tensor ≫ (W ⊗ V) ◁ (β_ x y).hom =
      @coevaluation C _ _ (V ⊗ W) (y ⊗ x) ExactPairing.tensor ≫ (β_ V W).hom ▷ (y ⊗ x) := by
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  have h₂ : V ◁ η_ W y ≫ (α_ _ _ _).inv ≫ (β_ V W).hom ▷ y =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ η_ W y ▷ V ≫ (α_ _ _ _).hom ≫ W ◁ (β_ V y).inv ≫
        (α_ _ _ _).inv := by
    have h : (β_ V W).hom ▷ y =
        (α_ _ _ _).hom ≫ (β_ V (W ⊗ y)).hom ≫ (α_ _ _ _).hom ≫ W ◁ (β_ V y).inv ≫
          (α_ _ _ _).inv := by
      simp [BraidedCategory.braiding_tensor_right_hom]
    rw [h, Iso.inv_hom_id_assoc, BraidedCategory.braiding_naturality_right_assoc,
      braiding_tensorUnit_right]
    simp
  calc
    _ = η_ W y ⊗≫ W ◁ ((λ_ y).inv ≫ η_ V x ▷ y ≫ (α_ _ _ _).hom ≫ V ◁ (β_ x y).hom) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ W y ▷ 𝟙_ C ≫ (W ⊗ y) ◁ η_ V x) ⊗≫ W ◁ (β_ V y).inv ▷ x ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_braiding]; monoidal
    _ = η_ V x ⊗≫ ((ρ_ V).hom ≫ (λ_ V).inv ≫ η_ W y ▷ V ≫ (α_ _ _ _).hom ≫
          W ◁ (β_ V y).inv ≫ (α_ _ _ _).inv) ▷ x ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← h₂]; monoidal

namespace CoendCowedge

variable (c : CoendCowedge C)

/-- The jumps of two objects, the first first, after which it passes beneath the second. -/
def jumpThenJump (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    x ⊗ y ⟶ (c.pt ⊗ c.pt) ⊗ (y ⊗ x) :=
  c.pairJump V x ▷ y ≫ (α_ _ _ _).hom ≫
    c.pt ◁ ((β_ x y).hom ≫ c.pairJump W y ▷ x ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- The jumps of two objects, the first first, which then stays in front. -/
def jumpBeforeJump (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    x ⊗ y ⟶ (c.pt ⊗ c.pt) ⊗ (x ⊗ y) :=
  c.pairJump V x ▷ y ≫ (α_ _ _ _).hom ≫
    c.pt ◁ (x ◁ c.pairJump W y ≫ (α_ _ _ _).inv ≫ (β_ c.pt x).inv ▷ y ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv

/-- If the first jumps first and stays in front, the two copies are braided. -/
theorem jumpBeforeJump_eq (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    c.jumpBeforeJump V x W y = c.doubleJump V x W y ≫ (β_ c.pt c.pt).hom ▷ (x ⊗ y) := by
  simp only [jumpBeforeJump, doubleJump]
  symm
  calc
    _ = x ◁ c.pairJump W y ⊗≫
          ((β_ c.pt x).inv ≫ c.pt ◁ c.pairJump V x) ▷ y ⊗≫ (β_ c.pt c.pt).hom ▷ x ▷ y ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (x ◁ c.pairJump W y ≫ c.pairJump V x ▷ (c.pt ⊗ y)) ⊗≫
          c.pt ◁ (β_ c.pt x).inv ▷ y ⊗≫
            ((β_ c.pt c.pt).inv ≫ (β_ c.pt c.pt).hom) ▷ x ▷ y ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_inv_naturality_left,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = _ := by
      rw [whisker_exchange, Iso.inv_hom_id]; monoidal

/-- The jumps of two objects, the first first, as one nested jump. -/
theorem jumpThenJump_eq (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    c.jumpThenJump V x W y =
      @tensorRightHomEquiv C _ _ (x ⊗ y) (W ⊗ V) (x ⊗ y) (c.pt ⊗ c.pt) ExactPairing.tensor
          ((x ⊗ y) ◁ (β_ V W).inv ≫ tensorδ x V y W ≫ (c.ιPair V x ⊗ₘ c.ιPair W y)) ≫
        (c.pt ⊗ c.pt) ◁ (β_ x y).hom := by
  show _ = ((ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ @coevaluation C _ _ (W ⊗ V) (x ⊗ y) ExactPairing.tensor ≫
    (α_ _ _ _).inv ≫ _ ▷ (x ⊗ y)) ≫ _
  simp only [jumpThenJump, pairJump_eq, tensorδ, ExactPairing.tensor_coevaluation, tensorHom_def]
  symm
  calc
    _ = 𝟙 _ ⊗≫ x ◁ y ◁ η_ W y ⊗≫
          x ◁ ((ρ_ (y ⊗ W)).inv ≫ (y ⊗ W) ◁ η_ V x ≫ (α_ _ _ _).inv ≫
            (β_ V (y ⊗ W)).inv ▷ x ≫ (α_ _ _ _).hom) ▷ y ⊗≫
          ((c.ιPair V x ▷ (y ⊗ W) ≫ c.pt ◁ c.ιPair W y) ▷ (x ⊗ y) ≫
            (c.pt ⊗ c.pt) ◁ (β_ x y).hom) := by
      rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ y ◁ η_ W y ⊗≫
          x ◁ ((λ_ (y ⊗ W)).inv ≫ η_ V x ▷ (y ⊗ W) ≫ (α_ _ _ _).hom ≫
            V ◁ (β_ x (y ⊗ W)).hom) ▷ y ⊗≫
          (((x ⊗ V) ⊗ (y ⊗ W)) ◁ (β_ x y).hom ≫
            (c.ιPair V x ▷ (y ⊗ W) ≫ c.pt ◁ c.ιPair W y) ▷ (y ⊗ x)) := by
      rw [coevaluation_comp_braiding, whisker_exchange]
    _ = 𝟙 _ ⊗≫ x ◁ (𝟙_ C ◁ (y ◁ η_ W y) ≫ η_ V x ▷ (y ⊗ (W ⊗ y))) ⊗≫
          (x ⊗ V) ◁ (β_ x ((y ⊗ W) ⊗ y)).hom ⊗≫
          (c.ιPair V x ▷ (y ⊗ W) ≫ c.pt ◁ c.ιPair W y) ▷ (y ⊗ x) := by
      rw [BraidedCategory.braiding_tensor_right_hom x (y ⊗ W) y]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ η_ V x ▷ y ⊗≫
          (x ⊗ V) ◁ (x ◁ ((ρ_ y).inv ≫ y ◁ η_ W y ≫ (α_ _ _ _).inv) ≫
            (β_ x ((y ⊗ W) ⊗ y)).hom) ⊗≫
          (c.ιPair V x ▷ (y ⊗ W) ≫ c.pt ◁ c.ιPair W y) ▷ (y ⊗ x) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ η_ V x ▷ y ⊗≫
          ((x ⊗ V) ◁ ((β_ x y).hom ≫ ((ρ_ y).inv ≫ y ◁ η_ W y ≫ (α_ _ _ _).inv) ▷ x) ≫
            c.ιPair V x ▷ (((y ⊗ W) ⊗ y) ⊗ x)) ⊗≫
          c.pt ◁ c.ιPair W y ▷ (y ⊗ x) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end CoendCowedge

namespace CoendAlgebra

variable {F : CoendAlgebra C}

/-- Jumps round nested handles differ by the nested crossing. -/
theorem nested_eq {N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hN : IsNestedCrossing F N)
    (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    F.jumpThenJump V x W y =
      F.doubleJump V x W y ≫ N.hom ▷ (x ⊗ y) ≫ (F.pt ⊗ F.pt) ◁ (β_ x y).hom := by
  have h : inv (CoendCowedge.crossing y W x V) ≫ (@nestedComponent C _ _ _ V W ⟨x⟩ ⟨y⟩).hom =
      (x ⊗ y) ◁ (β_ V W).inv ≫ tensorδ x V y W := by
    rw [IsIso.inv_comp_eq]
    simp [nestedComponent, CoendCowedge.crossing, tensorδ,
      BraidedCategory.braiding_tensor_right_inv]
  have hc : (F.ιPair W y ⊗ₘ F.ιPair V x) ≫ N.hom =
      (@nestedComponent C _ _ _ V W ⟨x⟩ ⟨y⟩).hom ≫ (F.ιPair V x ⊗ₘ F.ιPair W y) :=
    @hN V W ⟨x⟩ ⟨y⟩
  rw [CoendCowedge.doubleJump_eq, CoendCowedge.jumpThenJump_eq,
    ← Category.assoc (f := tensorRightHomEquiv _ _ _ _ _),
    ← @tensorRightHomEquiv_naturality C _ _ _ _ _ _ _ ExactPairing.tensor, Category.assoc, hc,
    reassoc_of% h]

/-- Jumps round linked handles differ by the linked crossing. -/
theorem linked_eq {L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hL : IsLinkedCrossing F L)
    (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    F.jumpThenJump V x W y ≫ (F.pt ⊗ F.pt) ◁ (β_ y x).hom =
      F.doubleJump V x W y ≫ L.hom ▷ (x ⊗ y) := by
  have h : inv (CoendCowedge.crossing y W x V) ≫ (@linkedComponent C _ _ _ V W ⟨x⟩ ⟨y⟩).hom =
      (x ⊗ y) ◁ (β_ W V).hom ≫ tensorδ x V y W := by
    rw [IsIso.inv_comp_eq]
    simp [linkedComponent, CoendCowedge.crossing, tensorμ, tensorHom_def,
      BraidedCategory.braiding_tensor_left_hom]
  have hc : (F.ιPair W y ⊗ₘ F.ιPair V x) ≫ L.hom =
      (@linkedComponent C _ _ _ V W ⟨x⟩ ⟨y⟩).hom ≫ (F.ιPair V x ⊗ₘ F.ιPair W y) :=
    @hL V W ⟨x⟩ ⟨y⟩
  rw [CoendCowedge.doubleJump_eq, CoendCowedge.jumpThenJump_eq,
    ← @tensorRightHomEquiv_naturality C _ _ _ _ _ _ _ ExactPairing.tensor]
  simp only [Category.assoc]
  rw [hc, reassoc_of% h, ← whiskerLeft_comp]
  have hm := tensor_coevaluation_comp_braiding V x W y
  have hm' := tensor_coevaluation_comp_braiding W y V x
  generalize tensorδ x V y W ≫ (F.ιPair V x ⊗ₘ F.ιPair W y) = g
  set E := @coevaluation C _ _ (W ⊗ V) (x ⊗ y) ExactPairing.tensor
  set E' := @coevaluation C _ _ (V ⊗ W) (y ⊗ x) ExactPairing.tensor
  show ((ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ E ≫ (α_ _ _ _).inv ≫
      ((x ⊗ y) ◁ (β_ V W).inv ≫ g) ▷ (x ⊗ y)) ≫ _ =
    (ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ E ≫ (α_ _ _ _).inv ≫ ((x ⊗ y) ◁ (β_ W V).hom ≫ g) ▷ (x ⊗ y)
  calc
    _ = (ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ ((E ≫ (W ⊗ V) ◁ (β_ x y).hom) ≫
          (β_ V W).inv ▷ (y ⊗ x) ≫ (V ⊗ W) ◁ (β_ y x).hom) ≫
            (α_ _ _ _).inv ≫ g ▷ (x ⊗ y) := by
      simp only [Category.assoc]
      rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, comp_whiskerRight,
        ← associator_inv_naturality_middle_assoc, whiskerLeft_comp (W ⊗ V) (β_ x y).hom,
        ← whisker_exchange]
      simp only [whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [hm, Category.assoc, hom_inv_whiskerRight_assoc, hm', comp_whiskerRight]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_middle_assoc]

/-- For unlinked handles jumps commute exactly when the copies are exchanged by the braiding. -/
theorem unlinked_jumps_commute_iff {Z : C} (g g' : F.pt ⊗ F.pt ⟶ Z) :
    (∀ (V x W y : C) [ExactPairing V x] [ExactPairing W y],
      F.jumpBeforeJump V x W y ≫ g ▷ (x ⊗ y) = F.doubleJump V x W y ≫ g' ▷ (x ⊗ y)) ↔
      g' = (β_ F.pt F.pt).hom ≫ g := by
  constructor
  · intro h
    refine F.doubleJump_hom_ext fun V x W y _ _ => ?_
    rw [← h V x W y, CoendCowedge.jumpBeforeJump_eq, comp_whiskerRight, Category.assoc]
  · rintro rfl V x W y _ _
    rw [CoendCowedge.jumpBeforeJump_eq, comp_whiskerRight, Category.assoc]

/-- For nested handles jumps commute exactly when the copies are exchanged by the nested crossing.
-/
theorem nested_jumps_commute_iff {N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hN : IsNestedCrossing F N)
    {Z : C} (g g' : F.pt ⊗ F.pt ⟶ Z) :
    (∀ (V x W y : C) [ExactPairing V x] [ExactPairing W y],
      F.jumpThenJump V x W y ≫ g ▷ (y ⊗ x) =
        F.doubleJump V x W y ≫ g' ▷ (x ⊗ y) ≫ Z ◁ (β_ x y).hom) ↔
      g' = N.hom ≫ g := by
  constructor
  · intro h
    refine F.doubleJump_hom_ext fun V x W y _ _ => ?_
    rw [← cancel_mono (Z ◁ (β_ x y).hom), Category.assoc, ← h V x W y, nested_eq hN,
      comp_whiskerRight]
    simp only [Category.assoc]
    rw [whisker_exchange]
  · rintro rfl V x W y _ _
    rw [nested_eq hN, comp_whiskerRight]
    simp only [Category.assoc]
    rw [whisker_exchange]

/-- For linked handles jumps commute exactly when the copies are exchanged by the linked crossing.
-/
theorem linked_jumps_commute_iff {L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hL : IsLinkedCrossing F L)
    {Z : C} (g g' : F.pt ⊗ F.pt ⟶ Z) :
    (∀ (V x W y : C) [ExactPairing V x] [ExactPairing W y],
      F.jumpThenJump V x W y ≫ g ▷ (y ⊗ x) ≫ Z ◁ (β_ y x).hom =
        F.doubleJump V x W y ≫ g' ▷ (x ⊗ y)) ↔
      g' = L.hom ≫ g := by
  have hl (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
      F.jumpThenJump V x W y ≫ g ▷ (y ⊗ x) ≫ Z ◁ (β_ y x).hom =
        F.doubleJump V x W y ≫ (L.hom ≫ g) ▷ (x ⊗ y) := by
    rw [← whisker_exchange, reassoc_of% (linked_eq hL V x W y), comp_whiskerRight]
  constructor
  · intro h
    exact F.doubleJump_hom_ext fun V x W y _ _ => (h V x W y).symm.trans (hl V x W y)
  · rintro rfl V x W y _ _
    exact hl V x W y

end CoendAlgebra

end Canon

end
