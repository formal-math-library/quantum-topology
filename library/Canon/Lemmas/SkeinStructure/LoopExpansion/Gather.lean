/-
Windings about one object in a braided category gathered into one double braiding.
-/
import Canon.Lemmas.Pivotal.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Gathering the windings about a strand

In a braided category with duals fix an object `o`.  A morphism `o ⊗ A ⟶ o ⊗ B` is gathered if it
is one double braiding of `o` with a word `P`, beside a passive word `R`, between morphisms that
leave `o` alone.  In diagrams the winding is a ring round a bundle of strands.  Gathered morphisms
contain those that leave `o` alone, the double braiding and its inverse, and are closed under
composition: a second winding is dragged to the height of the first one by a zig-zag.

## Main definitions

* `SkeinStructure.LoopExpansion.addStrandsRight o M R`: `M` beside the passive word `R`.
* `SkeinStructure.LoopExpansion.IsGathered o M`: `M` is gathered.

## Main results

* `SkeinStructure.LoopExpansion.IsGathered.comp`: composites of gathered morphisms are gathered.
* `SkeinStructure.LoopExpansion.isGathered_braidingInv`: the inverse double braiding is gathered.
-/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace SkeinStructure.LoopExpansion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (o : C)

/-- A morphism between words behind the object `o` beside a passive word on the right. -/
def addStrandsRight {A B : C} (M : o ⊗ A ⟶ o ⊗ B) (R : C) : o ⊗ (A ⊗ R) ⟶ o ⊗ (B ⊗ R) :=
  (α_ o A R).inv ≫ M ▷ R ≫ (α_ o B R).hom

/-- A morphism `o ⊗ A ⟶ o ⊗ B` is gathered when it is one double braiding of `o` with a word,
beside a passive word, between morphisms that leave `o` alone. -/
def IsGathered {A B : C} (M : o ⊗ A ⟶ o ⊗ B) : Prop :=
  ∃ (P R : C) (h : A ⟶ P ⊗ R) (g : P ⊗ R ⟶ B),
    M = o ◁ h ≫ addStrandsRight o (monodromy o P) R ≫ o ◁ g

variable {o}

omit [BraidedCategory C] in
/-- Adding a passive word respects composition. -/
theorem addStrandsRight_comp {A B D : C} (M : o ⊗ A ⟶ o ⊗ B) (N : o ⊗ B ⟶ o ⊗ D) (R : C) :
    addStrandsRight o (M ≫ N) R = addStrandsRight o M R ≫ addStrandsRight o N R := by
  simp [addStrandsRight]

omit [BraidedCategory C] in
/-- A morphism that leaves `o` alone still does so beside a passive word. -/
theorem addStrandsRight_whiskerLeft {A B : C} (f : A ⟶ B) (R : C) :
    addStrandsRight o (o ◁ f) R = o ◁ (f ▷ R) := by
  simp [addStrandsRight]

omit [BraidedCategory C] in
/-- Adding a passive word respects identities. -/
theorem addStrandsRight_id (A R : C) : addStrandsRight o (𝟙 (o ⊗ A)) R = 𝟙 (o ⊗ (A ⊗ R)) := by
  simp [addStrandsRight]

omit [BraidedCategory C] in
/-- A morphism of the passive word passes. -/
theorem addStrandsRight_exchange {A B R S : C} (M : o ⊗ A ⟶ o ⊗ B) (f : R ⟶ S) :
    addStrandsRight o M R ≫ o ◁ (B ◁ f) = o ◁ (A ◁ f) ≫ addStrandsRight o M S := by
  simp only [addStrandsRight, associator_inv_naturality_right_assoc, Category.assoc,
    ← associator_naturality_right]
  rw [← whisker_exchange_assoc]

omit [BraidedCategory C] in
/-- Adding two passive words is adding their product. -/
theorem addStrandsRight_addStrandsRight {A B : C} (M : o ⊗ A ⟶ o ⊗ B) (R S : C) :
    addStrandsRight o (addStrandsRight o M R) S =
      o ◁ (α_ A R S).hom ≫ addStrandsRight o M (R ⊗ S) ≫ o ◁ (α_ B R S).inv := by
  simp only [addStrandsRight]
  monoidal

omit [BraidedCategory C] in
/-- Adding the unit changes only the unitors. -/
theorem addStrandsRight_unit {A B : C} (M : o ⊗ A ⟶ o ⊗ B) :
    addStrandsRight o M (𝟙_ C) = o ◁ (ρ_ A).hom ≫ M ≫ o ◁ (ρ_ B).inv := by
  simp only [addStrandsRight]
  monoidal

/-- A closed passive part passes to the other side: `o ◁ (u ▷ A)` moves `M` outwards. -/
theorem whiskerLeft_whiskerRight_comp {A B X : C} (M : o ⊗ A ⟶ o ⊗ B) (u : X ⟶ 𝟙_ C) :
    o ◁ (u ▷ A ≫ (λ_ A).hom) ≫ M =
      o ◁ (β_ X A).hom ≫ addStrandsRight o M X ≫ o ◁ (B ◁ u ≫ (ρ_ B).hom) := by
  have h : u ▷ A ≫ (λ_ A).hom = (β_ X A).hom ≫ A ◁ u ≫ (ρ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp
  rw [h, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, MonoidalCategory.whiskerLeft_comp, reassoc_of% addStrandsRight_exchange M u,
    addStrandsRight_unit]
  simp

/-- The double braiding with a tensor product is the one with the first factor followed by the one
with the second factor, brought behind the first. -/
theorem monodromy_tensor_eq (P Q : C) :
    monodromy o (P ⊗ Q) = addStrandsRight o (monodromy o P) Q ≫ o ◁ (β_ P Q).hom ≫
      addStrandsRight o (monodromy o Q) P ≫ o ◁ (β_ P Q).inv := by
  have h : o ◁ (β_ P Q).hom ≫ addStrandsRight o (monodromy o Q) P ≫ o ◁ (β_ P Q).inv =
      (α_ o P Q).inv ≫ (β_ P o).inv ▷ Q ≫ (α_ P o Q).hom ≫ P ◁ monodromy o Q ≫
        (α_ P o Q).inv ≫ (β_ P o).hom ▷ Q ≫ (α_ o P Q).hom := by
    have hn : P ◁ monodromy o Q ≫ (β_ P (o ⊗ Q)).hom =
        (β_ P (o ⊗ Q)).hom ≫ monodromy o Q ▷ P :=
      BraidedCategory.braiding_naturality_right P _
    have hn' : P ◁ monodromy o Q =
        (β_ P (o ⊗ Q)).hom ≫ monodromy o Q ▷ P ≫ (β_ P (o ⊗ Q)).inv := by
      rw [← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
    rw [hn', BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
    simp [addStrandsRight]
  rw [h, ← cancel_epi (α_ o P Q).hom, ← cancel_mono (α_ o P Q).inv]
  simp only [Category.assoc]
  rw [monodromy_tensor]
  simp [addStrandsRight, monodromy]

/-- A morphism that leaves `o` alone is gathered. -/
theorem isGathered_whiskerLeft {A B : C} (f : A ⟶ B) : IsGathered o (o ◁ f) :=
  ⟨𝟙_ C, A, (λ_ A).inv, (λ_ A).hom ≫ f, by
    simp [monodromy, addStrandsRight_id, ← MonoidalCategory.whiskerLeft_comp]⟩

/-- The double braiding is gathered. -/
theorem isGathered_monodromy (P : C) : IsGathered o (monodromy o P) :=
  ⟨P, 𝟙_ C, (ρ_ P).inv, (ρ_ P).hom, by simp [addStrandsRight_unit]⟩

/-- A winding round a word that comes from nothing is trivial. -/
theorem whiskerLeft_unit_comp_winding {A : C} (h : 𝟙_ C ⟶ A ⊗ 𝟙_ C) :
    o ◁ h ≫ addStrandsRight o (monodromy o A) (𝟙_ C) = o ◁ h := by
  have hn := monodromy_naturality_right o (h ≫ (ρ_ A).hom)
  rw [show monodromy o (𝟙_ C) = 𝟙 _ by simp [monodromy], Category.id_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] at hn
  rw [addStrandsRight_unit, reassoc_of% hn]
  simp

/-- A morphism that leaves `o` alone may precede a gathered one. -/
theorem IsGathered.whiskerLeft_comp {A B D : C} (f : D ⟶ A) {M : o ⊗ A ⟶ o ⊗ B}
    (hM : IsGathered o M) : IsGathered o (o ◁ f ≫ M) := by
  obtain ⟨P, R, h, g, rfl⟩ := hM
  exact ⟨P, R, f ≫ h, g, by simp⟩

/-- A morphism that leaves `o` alone may follow a gathered one. -/
theorem IsGathered.comp_whiskerLeft {A B D : C} {M : o ⊗ A ⟶ o ⊗ B} (hM : IsGathered o M)
    (f : B ⟶ D) : IsGathered o (M ≫ o ◁ f) := by
  obtain ⟨P, R, h, g, rfl⟩ := hM
  exact ⟨P, R, h, g ≫ f, by simp⟩

/-- A gathered morphism beside passive strands is gathered. -/
theorem IsGathered.addStrandsRight {A B : C} {M : o ⊗ A ⟶ o ⊗ B} (hM : IsGathered o M) (S : C) :
    IsGathered o (LoopExpansion.addStrandsRight o M S) := by
  obtain ⟨P, R, h, g, rfl⟩ := hM
  refine ⟨P, R ⊗ S, h ▷ S ≫ (α_ P R S).hom, (α_ P R S).inv ≫ g ▷ S, ?_⟩
  rw [addStrandsRight_comp, addStrandsRight_comp, addStrandsRight_whiskerLeft,
    addStrandsRight_whiskerLeft, addStrandsRight_addStrandsRight]
  simp

/-- Two windings with a morphism between them are one winding: the strands of the first are
dragged to the height of the second by a zig-zag. -/
theorem isGathered_monodromy_comp_monodromy {P R Q S : C} (D : C) [ExactPairing D P]
    (f : P ⊗ R ⟶ Q ⊗ S) :
    IsGathered o (LoopExpansion.addStrandsRight o (monodromy o P) R ≫ o ◁ f ≫
      LoopExpansion.addStrandsRight o (monodromy o Q) S) := by
  let bent : R ⟶ D ⊗ (Q ⊗ S) := (λ_ R).inv ≫ η_ D P ▷ R ≫ (α_ D P R).hom ≫ D ◁ f
  have hf : f = P ◁ bent ≫ (α_ P D (Q ⊗ S)).inv ≫ ε_ D P ▷ (Q ⊗ S) ≫ (λ_ (Q ⊗ S)).hom := by
    symm
    calc P ◁ bent ≫ (α_ P D (Q ⊗ S)).inv ≫ ε_ D P ▷ (Q ⊗ S) ≫ (λ_ (Q ⊗ S)).hom
        = 𝟙 _ ⊗≫ (P ◁ η_ D P) ▷ R ⊗≫ ((P ⊗ D) ◁ f ≫ ε_ D P ▷ (Q ⊗ S)) ⊗≫ 𝟙 _ := by
          dsimp only [bent]; monoidal
      _ = 𝟙 _ ⊗≫ (P ◁ η_ D P ⊗≫ ε_ D P ▷ P) ▷ R ⊗≫ f ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = f := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  -- the permutation of the words between the two windings
  let u : D ⊗ (Q ⊗ S) ⟶ Q ⊗ (D ⊗ S) :=
    (α_ D Q S).inv ≫ (β_ D Q).hom ▷ S ≫ (α_ Q D S).hom
  let u' : P ⊗ (D ⊗ S) ⟶ S ⊗ (P ⊗ D) := (α_ P D S).inv ≫ (β_ (P ⊗ D) S).hom
  have hperm : (α_ P D (Q ⊗ S)).inv ≫ (β_ (P ⊗ D) (Q ⊗ S)).hom ≫ (α_ Q S (P ⊗ D)).hom =
      P ◁ u ≫ (α_ P Q (D ⊗ S)).inv ≫ (β_ P Q).hom ▷ (D ⊗ S) ≫ (α_ Q P (D ⊗ S)).hom ≫
        Q ◁ u' := by
    rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom P D Q]
    dsimp only [u, u']
    monoidal
  have hkey : LoopExpansion.addStrandsRight o (monodromy o P) (Q ⊗ (D ⊗ S)) ≫
      o ◁ ((α_ P Q (D ⊗ S)).inv ≫ (β_ P Q).hom ▷ (D ⊗ S) ≫ (α_ Q P (D ⊗ S)).hom) ≫
        LoopExpansion.addStrandsRight o (monodromy o Q) (P ⊗ (D ⊗ S)) =
      o ◁ (α_ P Q (D ⊗ S)).inv ≫
        LoopExpansion.addStrandsRight o (monodromy o (P ⊗ Q)) (D ⊗ S) ≫
        o ◁ ((β_ P Q).hom ▷ (D ⊗ S) ≫ (α_ Q P (D ⊗ S)).hom) := by
    rw [monodromy_tensor_eq]
    simp [addStrandsRight_comp, addStrandsRight_whiskerLeft, addStrandsRight_addStrandsRight]
  rw [hf]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hcap := whiskerLeft_whiskerRight_comp (X := P ⊗ D)
    (LoopExpansion.addStrandsRight o (monodromy o Q) S) (ε_ D P)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hcap
  rw [hcap, reassoc_of% addStrandsRight_exchange (monodromy o P) bent,
    addStrandsRight_addStrandsRight]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← Category.assoc (α_ P D (Q ⊗ S)).inv, Category.assoc, hperm]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% addStrandsRight_exchange (monodromy o P) u,
    ← reassoc_of% addStrandsRight_exchange (monodromy o Q) u']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hkey
  rw [reassoc_of% hkey]
  refine ⟨P ⊗ Q, D ⊗ S, P ◁ bent ≫ P ◁ u ≫ (α_ P Q (D ⊗ S)).inv,
    (β_ P Q).hom ▷ (D ⊗ S) ≫ (α_ Q P (D ⊗ S)).hom ≫ Q ◁ u' ≫ (α_ Q S (P ⊗ D)).inv ≫
      (Q ⊗ S) ◁ ε_ D P ≫ (ρ_ (Q ⊗ S)).hom, ?_⟩
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable [RightRigidCategory C]

/-- Composites of gathered morphisms are gathered. -/
theorem IsGathered.comp {A B D : C} {M : o ⊗ A ⟶ o ⊗ B} {N : o ⊗ B ⟶ o ⊗ D}
    (hM : IsGathered o M) (hN : IsGathered o N) : IsGathered o (M ≫ N) := by
  obtain ⟨P, R, h, g, rfl⟩ := hM
  obtain ⟨Q, S, h', g', rfl⟩ := hN
  let : ExactPairing Pᘁ P := BraidedCategory.exactPairing_swap P Pᘁ
  have key := (isGathered_monodromy_comp_monodromy (o := o) Pᘁ (g ≫ h') : _)
  simpa using (key.whiskerLeft_comp h).comp_whiskerLeft g'

/-- The inverse double braiding is gathered. -/
theorem isGathered_braidingInv (P : C) :
    IsGathered o ((β_ P o).inv ≫ (β_ o P).inv) := by
  let D := Pᘁ
  let : ExactPairing D P := BraidedCategory.exactPairing_swap P D
  let τ : o ⊗ P ⟶ o ⊗ P := (β_ P o).inv ≫ (β_ o P).inv
  have hτ : monodromy o P ≫ τ = 𝟙 _ := by simp [monodromy, τ]
  let d : 𝟙_ C ⟶ P ⊗ D := η_ D P ≫ (β_ D P).hom
  have hd : o ◁ d ≫ LoopExpansion.addStrandsRight o τ D =
      o ◁ η_ D P ≫ LoopExpansion.addStrandsRight o (monodromy o D) P ≫ o ◁ (β_ D P).hom := by
    have h := monodromy_naturality_right o (η_ D P)
    rw [show monodromy o (𝟙_ C) = 𝟙 _ by simp [monodromy], Category.id_comp,
      monodromy_tensor_eq] at h
    calc o ◁ d ≫ LoopExpansion.addStrandsRight o τ D
        = (o ◁ η_ D P ≫ LoopExpansion.addStrandsRight o (monodromy o D) P ≫ o ◁ (β_ D P).hom ≫
            LoopExpansion.addStrandsRight o (monodromy o P) D ≫ o ◁ (β_ D P).inv) ≫
            o ◁ (β_ D P).hom ≫ LoopExpansion.addStrandsRight o τ D := by
          rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by simp [← addStrandsRight_comp, hτ, addStrandsRight_id]
  let e : D ⊗ P ⟶ 𝟙_ C := (β_ P D).inv ≫ ε_ D P
  have hzig : (λ_ P).inv ≫ d ▷ P ≫ (α_ P D P).hom ≫ P ◁ e ≫ (ρ_ P).hom = 𝟙 P := by
    let R : ExactPairing P D :=
      @BraidedCategory.exactPairing_swap C _ _ (reverseBraiding C) D P _
    have hz : d ▷ P ≫ (α_ P D P).hom ≫ P ◁ e = (λ_ P).hom ≫ (ρ_ P).inv :=
      R.evaluation_coevaluation'
    rw [reassoc_of% hz]
    simp
  have hG : IsGathered o (o ◁ d ≫ LoopExpansion.addStrandsRight o τ D) :=
    hd ▸ (((isGathered_monodromy D).addStrandsRight P).comp_whiskerLeft _).whiskerLeft_comp _
  have hG' := ((hG.addStrandsRight P).whiskerLeft_comp (λ_ P).inv).comp_whiskerLeft
    ((α_ P D P).hom ≫ P ◁ e ≫ (ρ_ P).hom)
  convert hG' using 1
  symm
  rw [addStrandsRight_comp, addStrandsRight_whiskerLeft, addStrandsRight_addStrandsRight]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% addStrandsRight_exchange τ e, addStrandsRight_unit]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [hzig]
  simp [τ]

end SkeinStructure.LoopExpansion
