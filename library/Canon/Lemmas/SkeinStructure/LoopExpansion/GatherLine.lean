/-
Morphisms along which a distinguished strand only moves sideways.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Gather

/-!
# A strand that only moves sideways

Let the object `o` stand among the words `A` and `B`.  It is brought to the left behind `A`; a
morphism that keeps `o` as one strand then becomes an endomorphism of words behind `o`, and it is
gathered as soon as `o` takes part in crossings alone.  Crossings with `o` behind disappear, the
others become windings.

## Main definitions

* `SkeinStructure.LoopExpansion.lineFront o A B`: `o` brought to the left behind `A`.
* `SkeinStructure.LoopExpansion.IsGatheredLine o M`: `M` is gathered after this move.

## Main results

* `SkeinStructure.LoopExpansion.IsGatheredLine.comp`
* `SkeinStructure.LoopExpansion.isGatheredLine_left`,
  `SkeinStructure.LoopExpansion.isGatheredLine_right`: morphisms on either side of `o`.
* `SkeinStructure.LoopExpansion.isGatheredLine_crossRight`,
  `SkeinStructure.LoopExpansion.isGatheredLine_crossLeft`: the crossings with `o`.
-/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace SkeinStructure.LoopExpansion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (o : C)

/-- The object `o` brought to the left of `A`, behind it. -/
def lineFront (A B : C) : o ⊗ (A ⊗ B) ≅ A ⊗ (o ⊗ B) :=
  (α_ o A B).symm ≪≫ whiskerRightIso (β_ A o).symm B ≪≫ α_ A o B

/-- A morphism that keeps `o` is gathered after `o` is brought to the left on both cuts. -/
def IsGatheredLine {A B A' B' : C} (M : A ⊗ (o ⊗ B) ⟶ A' ⊗ (o ⊗ B')) : Prop :=
  IsGathered o ((lineFront o A B).hom ≫ M ≫ (lineFront o A' B').inv)

variable {o}

/-- A word on the left of `o`, with `o` brought to the left, becomes a passive word on the right, up
to a braiding. -/
theorem addStrandsRight_comp_braiding {X Y W : C} (N : o ⊗ X ⟶ o ⊗ Y) :
    (lineFront o W X).hom ≫ W ◁ N ≫ (lineFront o W Y).inv =
      o ◁ (β_ W X).hom ≫ addStrandsRight o N W ≫ o ◁ (β_ W Y).inv := by
  have hn : W ◁ N = (β_ W (o ⊗ X)).hom ≫ N ▷ W ≫ (β_ W (o ⊗ Y)).inv := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hn, BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
  simp [lineFront, addStrandsRight]

/-- A gathered morphism behind further strands is gathered. -/
theorem IsGathered.addStrandsLeft {X Y : C} {N : o ⊗ X ⟶ o ⊗ Y} (hN : IsGathered o N) (W : C) :
    IsGatheredLine o (W ◁ N) := by
  rw [IsGatheredLine, addStrandsRight_comp_braiding]
  exact ((hN.addStrandsRight W).comp_whiskerLeft _).whiskerLeft_comp _

/-- A morphism to the left of `o`. -/
theorem isGatheredLine_left {A A' : C} (f : A ⟶ A') (B : C) :
    IsGatheredLine o (f ▷ (o ⊗ B)) := by
  have h : f ▷ (o ⊗ B) ≫ (lineFront o A' B).inv = (lineFront o A B).inv ≫ o ◁ (f ▷ B) := by
    simp only [lineFront, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left, ← associator_naturality_middle]
  rw [IsGatheredLine, h, Iso.hom_inv_id_assoc]
  exact isGathered_whiskerLeft _

/-- A morphism to the right of `o`. -/
theorem isGatheredLine_right {B B' : C} (A : C) (g : B ⟶ B') :
    IsGatheredLine o (A ◁ (o ◁ g)) :=
  (isGathered_whiskerLeft g).addStrandsLeft A

/-- The identity. -/
theorem isGatheredLine_id (A B : C) : IsGatheredLine o (𝟙 (A ⊗ (o ⊗ B))) := by
  simpa using isGatheredLine_right A (o := o) (𝟙 B)

variable [RightRigidCategory C]

/-- Composites. -/
theorem IsGatheredLine.comp {A B A' B' A'' B'' : C} {M : A ⊗ (o ⊗ B) ⟶ A' ⊗ (o ⊗ B')}
    {N : A' ⊗ (o ⊗ B') ⟶ A'' ⊗ (o ⊗ B'')} (hM : IsGatheredLine o M) (hN : IsGatheredLine o N) :
    IsGatheredLine o (M ≫ N) := by
  simpa [IsGatheredLine] using IsGathered.comp hM hN

omit [RightRigidCategory C] in
/-- The crossing at which `o` moves to the right behind `s`, after some winding. -/
theorem isGatheredLine_moveRight {s : C} (A B : C) {X : o ⊗ s ⟶ s ⊗ o}
    (hX : IsGathered o (X ≫ (β_ s o).hom)) :
    IsGatheredLine o
      (A ◁ ((α_ o s B).inv ≫ X ▷ B ≫ (α_ s o B).hom) ≫ (α_ A s (o ⊗ B)).inv) := by
  have hfr : (α_ A s (o ⊗ B)).inv ≫ (lineFront o (A ⊗ s) B).inv =
      A ◁ ((α_ s o B).inv ≫ (β_ s o).hom ▷ B ≫ (α_ o s B).hom) ≫ (lineFront o A (s ⊗ B)).inv ≫
        o ◁ (α_ A s B).inv := by
    simp only [lineFront, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
      BraidedCategory.braiding_tensor_left_hom]
    monoidal
  have hN : IsGatheredLine o (A ◁ ((α_ o s B).inv ≫ (X ≫ (β_ s o).hom) ▷ B ≫ (α_ o s B).hom)) :=
    (hX.addStrandsRight B).addStrandsLeft A
  have h := IsGathered.comp_whiskerLeft hN (α_ A s B).inv
  rw [IsGatheredLine, Category.assoc, hfr]
  simpa using h

omit [RightRigidCategory C] in
/-- A crossing at which `o` moves to the right past `s`, of either kind. -/
theorem isGatheredLine_crossRight {s : C} (A B : C) {X : o ⊗ s ⟶ s ⊗ o}
    (hX : X = (β_ s o).inv ∨ X = (β_ o s).hom) :
    IsGatheredLine o
      (A ◁ ((α_ o s B).inv ≫ X ▷ B ≫ (α_ s o B).hom) ≫ (α_ A s (o ⊗ B)).inv) := by
  refine isGatheredLine_moveRight A B ?_
  rcases hX with rfl | rfl
  · simpa using isGathered_whiskerLeft (o := o) (𝟙 s)
  · exact isGathered_monodromy s

/-- A crossing at which `o` moves to the left past `s`, of either kind. -/
theorem isGatheredLine_crossLeft {s : C} (A B : C) {X : s ⊗ o ⟶ o ⊗ s}
    (hX : X = (β_ s o).hom ∨ X = (β_ o s).inv) :
    IsGatheredLine o
      ((α_ A s (o ⊗ B)).hom ≫ A ◁ ((α_ s o B).inv ≫ X ▷ B ≫ (α_ o s B).hom)) := by
  have hG : IsGathered o ((β_ s o).inv ≫ X) := by
    rcases hX with rfl | rfl
    · simpa using isGathered_whiskerLeft (o := o) (𝟙 s)
    · exact isGathered_braidingInv s
  have hfr : (lineFront o (A ⊗ s) B).hom ≫ (α_ A s (o ⊗ B)).hom =
      o ◁ (α_ A s B).hom ≫ (lineFront o A (s ⊗ B)).hom ≫
        A ◁ ((α_ o s B).inv ≫ (β_ s o).inv ▷ B ≫ (α_ s o B).hom) := by
    simp only [lineFront, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      BraidedCategory.braiding_tensor_left_inv]
    monoidal
  have hN : IsGatheredLine o (A ◁ ((α_ o s B).inv ≫ ((β_ s o).inv ≫ X) ▷ B ≫ (α_ o s B).hom)) :=
    (hG.addStrandsRight B).addStrandsLeft A
  have h := IsGathered.whiskerLeft_comp (α_ A s B).hom hN
  rw [IsGatheredLine, Category.assoc, ← Category.assoc (lineFront o (A ⊗ s) B).hom, hfr]
  simpa using h

end SkeinStructure.LoopExpansion
