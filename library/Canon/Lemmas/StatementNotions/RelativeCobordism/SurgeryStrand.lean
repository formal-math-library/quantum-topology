/-
Strands of surgery in a ribbon category: slides and cancelling pairs.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.StatementNotions.RelativeCobordism.LinkedFamily

/-!
# Surgery strands in a ribbon category

A strand `X` of a ribbon category is a surgery strand when its closure, twisted once in either
sense with any bundle, is the identity of the bundle.  This is the twist relation of the surgery
calculus of framed tangles.  From it follow the slide of a strand over the closure of a linked
family and the erasure of a closed strand that has a circle round it.

## Main definitions

* `CategoryTheory.LinkedFamily.IsSurgeryStrand`: surgery strands.
* `CategoryTheory.LinkedFamily.ring`: a circle round a bundle.

## Main results

* `CategoryTheory.LinkedFamily.IsSurgeryStrand.slide`: slides.
* `CategoryTheory.LinkedFamily.IsSurgeryStrand.cancel`: cancelling pairs.
-/

universe v u

open CategoryTheory MonoidalCategory Pivotal

namespace CategoryTheory.LinkedFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Twist

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The twist of an object. -/
def twist (A : C) : A ≅ A :=
  θ.app A

omit [MonoidalCategory C] [BraidedCategory C] in
@[reassoc]
theorem twist_naturality {A B : C} (f : A ⟶ B) : f ≫ (twist θ B).hom = (twist θ A).hom ≫ f :=
  θ.hom.naturality f

omit [MonoidalCategory C] [BraidedCategory C] in
@[reassoc]
theorem twist_inv_naturality {A B : C} (f : A ⟶ B) :
    f ≫ (twist θ B).inv = (twist θ A).inv ≫ f :=
  θ.inv.naturality f

variable {θ}

theorem twist_tensor (hθ : TensorCat.IsTwist θ) (A B : C) :
    (twist θ (A ⊗ B)).hom = clasp A B ≫ ((twist θ A).hom ⊗ₘ (twist θ B).hom) :=
  (hθ A B).trans (Category.assoc _ _ _).symm

theorem twist_tensor_inv (hθ : TensorCat.IsTwist θ) (A B : C) :
    (twist θ (A ⊗ B)).inv = ((β_ B A).inv ≫ (β_ A B).inv) ≫
      ((twist θ A).inv ⊗ₘ (twist θ B).inv) := by
  rw [← cancel_epi (twist θ (A ⊗ B)).hom, Iso.hom_inv_id, ← Category.assoc,
    ← twist_naturality, Category.assoc, twist_tensor hθ, Category.assoc (clasp A B),
    tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id,
    inv_clasp]

variable (θ) in
/-- A closed strand `X`, running in the direction of `X` or of `Y`, which is twisted with a
bundle once in either sense can be erased. -/
structure IsSurgeryStrand (X Y : C) [ExactPairing X Y] [ExactPairing Y X] : Prop where
  pos : ∀ A : C, rightPartialTrace X Y (twist θ (A ⊗ X)).hom = 𝟙 A
  neg : ∀ A : C, rightPartialTrace X Y (twist θ (A ⊗ X)).inv = 𝟙 A

section Strand

variable {X Y : C} [ExactPairing X Y] [ExactPairing Y X]

/-- A circle round a bundle with one twist of its own twists the bundle backwards. -/
theorem IsSurgeryStrand.trace_clasp (hX : IsSurgeryStrand θ X Y) (hθ : TensorCat.IsTwist θ)
    (A : C) : rightPartialTrace X Y (clasp A X ≫ A ◁ (twist θ X).hom) = (twist θ A).inv := by
  have h := hX.pos A
  rw [twist_tensor hθ, tensorHom_def', ← Category.assoc, rightPartialTrace_comp_right] at h
  rw [← cancel_mono (twist θ A).hom, h, Iso.inv_hom_id]

theorem IsSurgeryStrand.trace_clasp_inv (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) (A : C) :
    rightPartialTrace X Y (((β_ X A).inv ≫ (β_ A X).inv) ≫ A ◁ (twist θ X).inv) =
      (twist θ A).hom := by
  have h := hX.neg A
  rw [twist_tensor_inv hθ, tensorHom_def', ← Category.assoc, rightPartialTrace_comp_right] at h
  rw [← cancel_mono (twist θ A).inv, h, Iso.hom_inv_id]

/-- The twists of the marked bundle. -/
theorem IsSurgeryStrand.isLinked_twist_inv [LeftRigidCategory C] (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) (L : C) : IsLinked fun B => L ◁ (twist θ B).inv := by
  refine (isLinked_rightPartialTrace (Y := Y) L
    (F := fun B => clasp X B ≫ (twist θ X).hom ▷ B) ?_).congr fun B => ?_
  · refine ((isLinked_clasp (L ⊗ Y) X).comp
      (isLinked_whiskerRight ((L ⊗ Y) ◁ (twist θ X).hom))).congr fun B => ?_
    monoidal
  · rw [← hX.trace_clasp hθ]
    simp [clasp]

theorem IsSurgeryStrand.isLinked_twist [LeftRigidCategory C] (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) (L : C) : IsLinked fun B => L ◁ (twist θ B).hom := by
  refine (isLinked_rightPartialTrace (Y := Y) L (F := fun B => ((β_ B X).inv ≫ (β_ X B).inv) ≫
    (twist θ X).inv ▷ B) ?_).congr fun B => ?_
  · refine ((isLinked_clasp_inv (L ⊗ Y) X).comp
      (isLinked_whiskerRight ((L ⊗ Y) ◁ (twist θ X).inv))).congr fun B => ?_
    monoidal
  · rw [← hX.trace_clasp_inv hθ]
    simp

/-- Every linked family winds once round an object, with a full twist of the two. -/
theorem IsSurgeryStrand.exists_twisted [LeftRigidCategory C] (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) {L M : C} {Φ : ∀ B : C, L ⊗ B ⟶ M ⊗ B} (hΦ : IsLinked Φ) :
    ∃ (N A : C) (u : L ⟶ N ⊗ A) (v : N ⊗ A ⟶ M), ∀ B,
      Φ B = u ▷ B ⊗≫ N ◁ (twist θ (A ⊗ B)).hom ⊗≫ v ▷ B := by
  obtain ⟨N, A, u, v, h⟩ := hΦ.comp (hX.isLinked_twist_inv hθ M)
  refine ⟨N, A, u ≫ N ◁ (twist θ A).inv, v, fun B => ?_⟩
  have h' : Φ B = (u ▷ B ⊗≫ N ◁ clasp A B ⊗≫ v ▷ B) ≫ M ◁ (twist θ B).hom := by
    rw [← h B, Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [h']
  calc _ = u ▷ B ⊗≫ N ◁ clasp A B ⊗≫ (v ▷ B ≫ M ◁ (twist θ B).hom) := by monoidal
    _ = u ▷ B ⊗≫ N ◁ (clasp A B ≫ ((twist θ A).inv ≫ (twist θ A).hom) ▷ B ≫
        A ◁ (twist θ B).hom) ⊗≫ v ▷ B := by
        rw [← whisker_exchange, Iso.inv_hom_id]
        monoidal
    _ = u ▷ B ⊗≫ N ◁ ((twist θ A).inv ▷ B ≫ clasp A B ≫
        ((twist θ A).hom ⊗ₘ (twist θ B).hom)) ⊗≫ v ▷ B := by
        rw [comp_whiskerRight, Category.assoc,
          reassoc_of% (clasp_naturality_left (twist θ A).inv B), tensorHom_def]
    _ = _ := by
        rw [twist_tensor hθ]
        monoidal

omit [BraidedCategory C] in
/-- The closure of a linked family. -/
theorem IsSurgeryStrand.trace_twisted (hX : IsSurgeryStrand θ X Y) {L M N A : C}
    (u : L ⟶ N ⊗ A) (v : N ⊗ A ⟶ M) :
    rightPartialTrace X Y (u ▷ X ⊗≫ N ◁ (twist θ (A ⊗ X)).hom ⊗≫ v ▷ X) = u ≫ v := by
  have h : u ▷ X ⊗≫ N ◁ (twist θ (A ⊗ X)).hom ⊗≫ v ▷ X =
      u ▷ X ≫ ((α_ N A X).hom ≫ N ◁ (twist θ (A ⊗ X)).hom ≫ (α_ N A X).inv) ≫ v ▷ X := by
    monoidal
  rw [h, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
    rightPartialTrace_whiskerLeft, hX.pos, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Slide.** A strand beside the closure of a linked family becomes parallel to the closed
strand. -/
theorem IsSurgeryStrand.slide [LeftRigidCategory C] (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) {L M : C} {Φ : ∀ B : C, L ⊗ B ⟶ M ⊗ B} (hΦ : IsLinked Φ) (Z : C) :
    rightPartialTrace X Y ((α_ L Z X).hom ≫ Φ (Z ⊗ X) ≫ (α_ M Z X).inv) =
      rightPartialTrace X Y (Φ X) ▷ Z := by
  obtain ⟨N, A, u, v, h⟩ := hX.exists_twisted hθ hΦ
  have hn : (twist θ (A ⊗ (Z ⊗ X))).hom =
      (α_ A Z X).inv ≫ (twist θ ((A ⊗ Z) ⊗ X)).hom ≫ (α_ A Z X).hom := by
    rw [← twist_naturality, Iso.inv_hom_id_assoc]
  rw [h, h, hX.trace_twisted, hn]
  refine Eq.trans (congrArg (rightPartialTrace X Y) ?_)
    ((hX.trace_twisted (N := N) (A := A ⊗ Z) (u ▷ Z ≫ (α_ N A Z).hom)
      ((α_ N A Z).inv ≫ v ▷ Z)).trans ?_)
  · monoidal
  · simp

variable (X Y) in
/-- A circle without twists round a bundle. -/
def ring (B : C) : B ⟶ B :=
  rightPartialTrace X Y (clasp B X)

/-- A strand with a circle round it passes through every other strand. -/
theorem IsSurgeryStrand.clasp_ring [LeftRigidCategory C] (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) (A B : C) : clasp A B ≫ ring X Y A ▷ B = ring X Y A ▷ B := by
  have hΦ : IsLinked fun B => clasp A B :=
    (((isLinked_whiskerRight (λ_ A).inv).comp (isLinked_clasp (𝟙_ C) A)).comp
      (isLinked_whiskerRight (λ_ A).hom)).congr fun B => by monoidal
  have e := hX.slide hθ hΦ B
  have h : (α_ A B X).hom ≫ clasp A (B ⊗ X) ≫ (α_ A B X).inv =
      (β_ A B).hom ▷ X ≫ ((α_ B A X).hom ≫ B ◁ clasp A X ≫ (α_ B A X).inv) ≫
        (β_ B A).hom ▷ X := by
    simp only [clasp, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  rw [h, rightPartialTrace_comp_left, rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft,
    BraidedCategory.braiding_naturality_right, ← Category.assoc] at e
  exact e

omit [BraidedCategory C] in
/-- A loop with a coupon, beside an object. -/
theorem rightPartialTrace_whiskerLeft_coupon (A : C) (f : X ⟶ X) :
    rightPartialTrace X Y (A ◁ f) = (ρ_ A).inv ≫
      A ◁ rightPartialTrace X Y ((λ_ X).hom ≫ f ≫ (λ_ X).inv) ≫ (ρ_ A).hom := by
  simp only [rightPartialTrace]
  monoidal

omit [BraidedCategory C] in
theorem IsSurgeryStrand.trace_twist (hX : IsSurgeryStrand θ X Y) (A : C) :
    rightPartialTrace X Y (A ◁ (twist θ X).hom) = 𝟙 A := by
  have h : (λ_ X).hom ≫ (twist θ X).hom ≫ (λ_ X).inv = (twist θ (𝟙_ C ⊗ X)).hom := by
    rw [twist_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [rightPartialTrace_whiskerLeft_coupon, h, hX.pos]
  simp

omit [BraidedCategory C] in
theorem IsSurgeryStrand.trace_twist_inv (hX : IsSurgeryStrand θ X Y) :
    rightPartialTrace X Y ((λ_ X).hom ≫ (twist θ X).inv ≫ (λ_ X).inv) = 𝟙 (𝟙_ C) := by
  have h : (λ_ X).hom ≫ (twist θ X).inv ≫ (λ_ X).inv = (twist θ (𝟙_ C ⊗ X)).inv := by
    rw [twist_inv_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, hX.neg]

/-- A strand with a circle round it absorbs its twist. -/
theorem IsSurgeryStrand.ring_comp_twist [LeftRigidCategory C] (hX : IsSurgeryStrand θ X Y)
    (hθ : TensorCat.IsTwist θ) (A : C) : ring X Y A ≫ (twist θ A).hom = ring X Y A := by
  have h : ring X Y A ▷ X ≫ (twist θ (A ⊗ X)).hom =
      ring X Y A ▷ X ≫ A ◁ (twist θ X).hom ≫ (twist θ A).hom ▷ X := by
    rw [twist_tensor hθ, ← Category.assoc, clasp_naturality_left, hX.clasp_ring hθ, tensorHom_def']
  have e := congrArg (rightPartialTrace X Y) h
  rw [rightPartialTrace_comp_left, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
    hX.pos, hX.trace_twist, Category.id_comp, Category.comp_id] at e
  exact e.symm

/-- Two loops, one in the other. -/
theorem rightPartialTrace_rightPartialTrace {X' Y' : C} [ExactPairing X' Y'] [ExactPairing Y' X']
    (G : X ⊗ X' ⟶ X ⊗ X') :
    rightPartialTrace X Y ((λ_ X).hom ≫ rightPartialTrace X' Y' G ≫ (λ_ X).inv) =
      rightPartialTrace X' Y' ((λ_ X').hom ≫
        rightPartialTrace X Y ((β_ X X').inv ≫ G ≫ (β_ X X').hom) ≫ (λ_ X').inv) := by
  have h₁ : η_ X' Y' ▷ Y = (β_ Y (𝟙_ C)).inv ≫ Y ◁ η_ X' Y' ≫ (β_ Y (X' ⊗ Y')).hom := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  have h₂ : ε_ Y' X' ▷ Y = (β_ Y (X' ⊗ Y')).inv ≫ Y ◁ ε_ Y' X' ≫ (β_ Y (𝟙_ C)).hom := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  calc _ = η_ X Y ⊗≫ X ◁ η_ X' Y' ▷ Y ⊗≫ G ▷ (Y' ⊗ Y) ⊗≫ X ◁ ε_ Y' X' ▷ Y ⊗≫ ε_ Y X := by
        simp only [rightPartialTrace]
        monoidal
    _ = η_ X Y ⊗≫ (X ⊗ Y) ◁ η_ X' Y' ⊗≫ X ◁ (β_ Y X').hom ▷ Y' ⊗≫
        ((X ⊗ X') ◁ (β_ Y Y').hom ≫ G ▷ (Y' ⊗ Y)) ⊗≫
        (X ⊗ X') ◁ (β_ Y Y').inv ⊗≫ X ◁ (β_ Y X').inv ▷ Y' ⊗≫ (X ⊗ Y) ◁ ε_ Y' X' ⊗≫ ε_ Y X := by
        rw [h₁, h₂, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right,
          braiding_tensorUnit_right]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ η_ X' Y') ⊗≫ X ◁ (β_ Y X').hom ▷ Y' ⊗≫
        G ▷ (Y ⊗ Y') ⊗≫ (X ⊗ X') ◁ ((β_ Y Y').hom ≫ (β_ Y Y').inv) ⊗≫
        X ◁ (β_ Y X').inv ▷ Y' ⊗≫ ((X ⊗ Y) ◁ ε_ Y' X' ≫ ε_ Y X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange G]
        monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X' Y' ≫ η_ X Y ▷ (X' ⊗ Y')) ⊗≫ X ◁ (β_ Y X').hom ▷ Y' ⊗≫
        G ▷ (Y ⊗ Y') ⊗≫ X ◁ (β_ Y X').inv ▷ Y' ⊗≫
        (ε_ Y X ▷ (X' ⊗ Y') ≫ 𝟙_ C ◁ ε_ Y' X') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, ← whisker_exchange (η_ X Y), whisker_exchange (ε_ Y X)]
        monoidal
    _ = _ := by
        rw [rightPartialTrace_eq ((β_ X X').inv ≫ G ≫ (β_ X X').hom)]
        simp only [rightPartialTrace, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
          Category.comp_id]
        monoidal

section Cancel

variable {X' Y' : C} [ExactPairing X' Y'] [ExactPairing Y' X'] [LeftRigidCategory C]

/-- A loop with a circle round it is erased. -/
theorem IsSurgeryStrand.trace_ring (hX : IsSurgeryStrand θ X Y) (hX' : IsSurgeryStrand θ X' Y')
    (hθ : TensorCat.IsTwist θ) :
    rightPartialTrace X Y ((λ_ X).hom ≫ ring X' Y' X ≫ (λ_ X).inv) = 𝟙 (𝟙_ C) := by
  rw [← hX'.ring_comp_twist hθ, ring, ← rightPartialTrace_comp_right,
    rightPartialTrace_rightPartialTrace]
  have h : (β_ X X').inv ≫ (clasp X X' ≫ (twist θ X).hom ▷ X') ≫ (β_ X X').hom =
      clasp X' X ≫ X' ◁ (twist θ X).hom := by
    simp [clasp]
  rw [h, hX.trace_clasp hθ, hX'.trace_twist_inv]

/-- **Cancelling pair.** The closure of a linked family with a circle round the closed strand is
erased. -/
theorem IsSurgeryStrand.cancel (hX : IsSurgeryStrand θ X Y) (hX' : IsSurgeryStrand θ X' Y')
    (hθ : TensorCat.IsTwist θ) {L M : C} {Φ : ∀ B : C, L ⊗ B ⟶ M ⊗ B} (hΦ : IsLinked Φ) :
    rightPartialTrace X Y (Φ X ≫ M ◁ ring X' Y' X) = (ρ_ L).inv ≫ Φ (𝟙_ C) ≫ (ρ_ M).hom := by
  obtain ⟨N, A, u, v, h⟩ := hΦ
  have hc : clasp A X ≫ A ◁ ring X' Y' X = A ◁ ring X' Y' X := by
    have e := hX'.clasp_ring hθ X A
    rw [← cancel_mono (β_ A X).hom, Category.assoc, BraidedCategory.braiding_naturality_right,
      clasp, Category.assoc, ← Category.assoc (β_ X A).hom, ← clasp, e]
  have e : Φ X ≫ M ◁ ring X' Y' X = u ▷ X ≫ ((α_ N A X).hom ≫ N ◁ (clasp A X ≫
      A ◁ ring X' Y' X) ≫ (α_ N A X).inv) ≫ v ▷ X := by
    rw [h]
    calc _ = u ▷ X ⊗≫ N ◁ clasp A X ⊗≫ (v ▷ X ≫ M ◁ ring X' Y' X) := by monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  rw [e, hc, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
    rightPartialTrace_whiskerLeft, rightPartialTrace_whiskerLeft_coupon, hX.trace_ring hX' hθ, h]
  have hu : clasp A (𝟙_ C) = 𝟙 _ := by
    rw [clasp, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
  rw [hu]
  monoidal

end Cancel

end Strand

end Twist

end CategoryTheory.LinkedFamily
