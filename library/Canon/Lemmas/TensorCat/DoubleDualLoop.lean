import Canon.TensorCat.DoubleDualIso
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.ReverseRibbon

/-!
# Loops through a crossing of an object with a dual

General properties of the loops `TensorCat.leftDualLoop X t : X ⟶ ᘁ(ᘁX)` and
`TensorCat.rightDualLoop X t : X ⟶ (Xᘁ)ᘁ` through a crossing `t` of an object with its left,
respectively right, dual.

* The loop is the only morphism to the double dual through which the crossing followed by the
  evaluation of `X` factors (`whiskerLeft_leftDualLoop_comp_evaluation`,
  `rightDualLoop_whiskerRight_comp_evaluation`, with the uniqueness statements
  `eq_of_whiskerLeft_comp_evaluation_eq` and
  `PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq`).
* An endomorphism of `X` slides into the loop (`comp_leftDualLoop`, `comp_rightDualLoop`).
* The loops through the braiding and through the inverse braiding are natural
  (`leftDualLoop_braiding_hom_naturality` and the three others).
* For a ribbon structure `θ`, the loop through the braiding preceded by `θ_X` is the loop
  through the inverse braiding preceded by `θ_X⁻¹`, on both sides
  (`IsRibbon.app_comp_leftDualLoop`, `IsRibbon.app_comp_rightDualLoop`).
* For a ribbon structure `θ`, the two duals of an object are identified by one isomorphism
  `Xᘁ ≅ ᘁX`, which the loop to `(Xᘁ)ᘁ` determines and whose inverse the loop to `ᘁ(ᘁX)`
  determines (`IsRibbon.exists_dualIso`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Pairing

/-- A morphism into a left dual `B'` of `B` is determined by its composite with the
evaluation `B ⊗ B' ⟶ 𝟙`. -/
theorem eq_of_whiskerLeft_comp_evaluation_eq {A B B' : C} [ExactPairing B' B] {g g' : A ⟶ B'}
    (h : B ◁ g ≫ ε_ B' B = B ◁ g' ≫ ε_ B' B) : g = g' := by
  have key : ∀ t : A ⟶ B', t = 𝟙 _ ⊗≫ η_ B' B ▷ A ⊗≫ B' ◁ (B ◁ t ≫ ε_ B' B) ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc
      _ = 𝟙 _ ⊗≫ (η_ B' B ▷ A ≫ (B' ⊗ B) ◁ t) ⊗≫ B' ◁ ε_ B' B ⊗≫ 𝟙 _ := by monoidal
      _ = t ⊗≫ (η_ B' B ▷ B' ⊗≫ B' ◁ ε_ B' B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = t := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key g, key g', h]

end Pairing

section Left

variable [LeftRigidCategory C]

/-- The loop through a crossing `t`, followed by the evaluation of `ᘁX`, is `t` followed by
the evaluation of `X`. -/
theorem whiskerLeft_leftDualLoop_comp_evaluation (X : C) (t : (ᘁX : C) ⊗ X ⟶ X ⊗ (ᘁX : C)) :
    (ᘁX : C) ◁ leftDualLoop X t ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) = t ≫ ε_ (ᘁX : C) X := by
  calc
    _ = 𝟙 _ ⊗≫ ((ᘁX : C) ◁ η_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) ▷ X ⊗≫
          (((ᘁX : C) ⊗ (ᘁ(ᘁX : C) : C)) ◁ (t ≫ ε_ (ᘁX : C) X) ≫
            ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      dsimp only [leftDualLoop]
      monoidal
    _ = 𝟙 _ ⊗≫ ((ᘁX : C) ◁ η_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) ▷ X ⊗≫
          (ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ ((ᘁX : C) ⊗ X) ≫
            𝟙_ C ◁ (t ≫ ε_ (ᘁX : C) X)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((ᘁX : C) ◁ η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ⊗≫
          ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ (ᘁX : C)) ▷ X ⊗≫ t ≫ ε_ (ᘁX : C) X := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- An endomorphism of `X` slides into the loop. -/
theorem comp_leftDualLoop {X : C} (g : X ⟶ X) (t : (ᘁX : C) ⊗ X ⟶ X ⊗ (ᘁX : C)) :
    g ≫ leftDualLoop X t = leftDualLoop X ((ᘁX : C) ◁ g ≫ t) := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B := (ᘁX : C)) (B' := (ᘁ(ᘁX : C) : C))
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_leftDualLoop_comp_evaluation, whiskerLeft_leftDualLoop_comp_evaluation,
    Category.assoc]

/-- Two crossings with the same composite with the evaluation of `X` have the same loop. -/
theorem leftDualLoop_eq_of_comp_evaluation_eq {X : C} {t t' : (ᘁX : C) ⊗ X ⟶ X ⊗ (ᘁX : C)}
    (h : t ≫ ε_ (ᘁX : C) X = t' ≫ ε_ (ᘁX : C) X) : leftDualLoop X t = leftDualLoop X t' := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B := (ᘁX : C)) (B' := (ᘁ(ᘁX : C) : C))
  rw [whiskerLeft_leftDualLoop_comp_evaluation, whiskerLeft_leftDualLoop_comp_evaluation, h]

end Left

section Right

variable [RightRigidCategory C]

/-- The loop through a crossing `t`, followed by the evaluation of `Xᘁ`, is `t` followed by
the evaluation of `X`. -/
theorem rightDualLoop_whiskerRight_comp_evaluation (X : C)
    (t : X ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ X) :
    rightDualLoop X t ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = t ≫ ε_ X (Xᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ⊗≫
          ((t ≫ ε_ X (Xᘁ : C)) ▷ (((Xᘁ : C)ᘁ : C) ⊗ (Xᘁ : C)) ≫
            𝟙_ C ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [rightDualLoop]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ⊗≫
          ((X ⊗ (Xᘁ : C)) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
            (t ≫ ε_ X (Xᘁ : C)) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ⊗≫ t ≫ ε_ X (Xᘁ : C) := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- An endomorphism of `X` slides into the loop. -/
theorem comp_rightDualLoop {X : C} (g : X ⟶ X) (t : X ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ X) :
    g ≫ rightDualLoop X t = rightDualLoop X (g ▷ (Xᘁ : C) ≫ t) := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C))
  rw [comp_whiskerRight, Category.assoc, rightDualLoop_whiskerRight_comp_evaluation,
    rightDualLoop_whiskerRight_comp_evaluation, Category.assoc]

/-- Two crossings with the same composite with the evaluation of `X` have the same loop. -/
theorem rightDualLoop_eq_of_comp_evaluation_eq {X : C} {t t' : X ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ X}
    (h : t ≫ ε_ X (Xᘁ : C) = t' ≫ ε_ X (Xᘁ : C)) : rightDualLoop X t = rightDualLoop X t' := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C))
    (B' := ((Xᘁ : C)ᘁ : C))
  rw [rightDualLoop_whiskerRight_comp_evaluation, rightDualLoop_whiskerRight_comp_evaluation, h]

end Right

section Naturality

variable [BraidedCategory C]

/-- The loops through the braiding of the left dual with the object are natural:
`u_Y ∘ f = (ᘁ(ᘁf)) ∘ u_X` for every morphism `f : X ⟶ Y`. -/
theorem leftDualLoop_braiding_hom_naturality [LeftRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ leftDualLoop Y (β_ (ᘁY : C) Y).hom =
      leftDualLoop X (β_ (ᘁX : C) X).hom ≫ leftAdjointMate (leftAdjointMate f) := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B := (ᘁY : C)) (B' := (ᘁ(ᘁY : C) : C))
  calc
    _ = (ᘁY : C) ◁ f ≫ (β_ (ᘁY : C) Y).hom ≫ ε_ (ᘁY : C) Y := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_leftDualLoop_comp_evaluation]
    _ = (β_ (ᘁY : C) X).hom ≫ X ◁ (ᘁf) ≫ ε_ (ᘁX : C) X := by
      rw [braiding_naturality_right_assoc, leftAdjointMate_comp_evaluation]
    _ = (ᘁf) ▷ X ≫ (ᘁX : C) ◁ leftDualLoop X (β_ (ᘁX : C) X).hom ≫
          ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) := by
      rw [whiskerLeft_leftDualLoop_comp_evaluation, braiding_naturality_left_assoc]
    _ = (ᘁY : C) ◁ leftDualLoop X (β_ (ᘁX : C) X).hom ≫ (ᘁf) ▷ (ᘁ(ᘁX : C) : C) ≫
          ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) := by
      rw [← Category.assoc, ← whisker_exchange, Category.assoc]
    _ = _ := by
      rw [← leftAdjointMate_comp_evaluation, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The loops through the inverse braiding of the object with its left dual are natural. -/
theorem leftDualLoop_braiding_inv_naturality [LeftRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ leftDualLoop Y (β_ Y (ᘁY : C)).inv =
      leftDualLoop X (β_ X (ᘁX : C)).inv ≫ leftAdjointMate (leftAdjointMate f) :=
  @leftDualLoop_braiding_hom_naturality C _ _ (reverseBraiding C) _ X Y f

/-- The loops through the braiding of the object with its right dual are natural:
`u_Y ∘ f = (fᘁ)ᘁ ∘ u_X` for every morphism `f : X ⟶ Y`. -/
theorem rightDualLoop_braiding_hom_naturality [RightRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ rightDualLoop Y (β_ Y (Yᘁ : C)).hom =
      rightDualLoop X (β_ X (Xᘁ : C)).hom ≫ rightAdjointMate (rightAdjointMate f) :=
  drinfeldMorphism_naturality f

/-- The loops through the inverse braiding of the right dual with the object are natural. -/
theorem rightDualLoop_braiding_inv_naturality [RightRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ rightDualLoop Y (β_ (Yᘁ : C) Y).inv =
      rightDualLoop X (β_ (Xᘁ : C) X).inv ≫ rightAdjointMate (rightAdjointMate f) :=
  @drinfeldMorphism_naturality C _ _ (reverseBraiding C) _ X Y f

end Naturality

section Ribbon

variable [BraidedCategory C]

/-- If an automorphism `s` of a dual `X'` of `X` and an automorphism `t` of `X` satisfy, under
the evaluation, `s` after the double braiding `= t⁻¹` and `s = t` (as the components of a
ribbon structure at `X'` and `X` do), then the evaluation preceded by the braiding and `s` is
the evaluation preceded by the inverse braiding and the inverse of `s`. -/
theorem whiskerLeft_comp_braiding_comp_evaluation_of_twist (X X' : C) [ExactPairing X X']
    (t : X ≅ X) (s : X' ≅ X')
    (h1 : s.hom ▷ X ≫ Pivotal.monodromy X' X ≫ ε_ X X' = X' ◁ t.inv ≫ ε_ X X')
    (h2 : s.hom ▷ X ≫ ε_ X X' = X' ◁ t.hom ≫ ε_ X X') :
    X ◁ s.hom ≫ (β_ X X').hom ≫ ε_ X X' = X ◁ s.inv ≫ (β_ X' X).inv ≫ ε_ X X' := by
  have hb := Pivotal.braiding_inv_comp_evaluation_of_twist X X' t s.hom h1 h2
  have hs : t.hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' = X ◁ s.hom ≫ (β_ X X').hom ≫ ε_ X X' := by
    rw [braiding_naturality_left_assoc, ← h2, braiding_naturality_right_assoc]
  rw [hb, hs, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, hs]

/-- If an automorphism `s` of a dual `X'` of `X` and an automorphism `t` of `X` satisfy, under
the evaluation, `s` after the double braiding `= t⁻¹` and `s = t`, then the evaluation absorbs
the double braiding preceded by `t` twice. -/
theorem whiskerLeft_sq_comp_monodromy_comp_evaluation_of_twist (X X' : C) [ExactPairing X X']
    (t : X ≅ X) (s : X' ≅ X')
    (h1 : s.hom ▷ X ≫ Pivotal.monodromy X' X ≫ ε_ X X' = X' ◁ t.inv ≫ ε_ X X')
    (h2 : s.hom ▷ X ≫ ε_ X X' = X' ◁ t.hom ≫ ε_ X X') :
    X' ◁ t.hom ≫ X' ◁ t.hom ≫ Pivotal.monodromy X' X ≫ ε_ X X' = ε_ X X' := by
  have hl : X' ◁ t.hom ≫ Pivotal.monodromy X' X = Pivotal.monodromy X' X ≫ X' ◁ t.hom := by
    dsimp only [Pivotal.monodromy]
    rw [braiding_naturality_right_assoc, braiding_naturality_left, Category.assoc]
  have hr : Pivotal.monodromy X' X ≫ s.hom ▷ X = s.hom ▷ X ≫ Pivotal.monodromy X' X := by
    dsimp only [Pivotal.monodromy]
    rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
  rw [reassoc_of% hl, ← h2, reassoc_of% hr, h1, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure `θ`, the loop of the right dual through the braiding, preceded by
`θ_X`, is the loop through the inverse braiding, preceded by the inverse of `θ_X`. -/
theorem IsRibbon.app_comp_rightDualLoop [RightRigidCategory C] (h : IsRibbon θ) (X : C) :
    θ.hom.app X ≫ rightDualLoop X (β_ X (Xᘁ : C)).hom =
      θ.inv.app X ≫ rightDualLoop X (β_ (Xᘁ : C) X).inv :=
  (comp_rightDualLoop (X := X) (θ.hom.app X) _).trans
    ((rightDualLoop_eq_of_comp_evaluation_eq
      (by simpa only [Category.assoc, Iso.app_hom, Iso.app_inv] using
        h.twistedPairing_evaluation_eq X)).trans
      (comp_rightDualLoop (X := X) (θ.inv.app X) _).symm)

/-- For a ribbon structure `θ`, the loop of the left dual through the braiding, preceded by
`θ_X`, is the loop through the inverse braiding, preceded by the inverse of `θ_X`. -/
theorem IsRibbon.app_comp_leftDualLoop [RigidCategory C] (h : IsRibbon θ) (X : C) :
    θ.hom.app X ≫ leftDualLoop X (β_ (ᘁX : C) X).hom =
      θ.inv.app X ≫ leftDualLoop X (β_ X (ᘁX : C)).inv := by
  have key := whiskerLeft_comp_braiding_comp_evaluation_of_twist (ᘁX : C) X (θ.app (ᘁX : C))
    (θ.app X) (h.1.whiskerRight_app_comp_monodromy_comp_evaluation (ᘁX : C) X)
    (h.whiskerRight_app_comp_evaluation (ᘁX : C) X)
  simp only [Iso.app_hom, Iso.app_inv] at key
  exact (comp_leftDualLoop (X := X) (θ.hom.app X) _).trans
    ((leftDualLoop_eq_of_comp_evaluation_eq (by simpa only [Category.assoc] using key)).trans
      (comp_leftDualLoop (X := X) (θ.inv.app X) _).symm)

/-- The identification of the two duals of an object `X` for a ribbon structure `θ`: there is
an isomorphism `d : Xᘁ ≅ ᘁX` that carries the evaluation `X ⊗ ᘁX ⟶ 𝟙` to the evaluation of
`(Xᘁ)ᘁ` with `Xᘁ` preceded by `θ_X` and the loop `X ⟶ (Xᘁ)ᘁ` through the braiding, and whose
inverse carries the evaluation `Xᘁ ⊗ X ⟶ 𝟙` to the evaluation of `ᘁ(ᘁX)` with `ᘁX` preceded by
`θ_X` and the loop `X ⟶ ᘁ(ᘁX)` through the braiding. -/
theorem IsRibbon.exists_dualIso [RigidCategory C] (h : IsRibbon θ) (X : C) :
    ∃ d : (Xᘁ : C) ≅ (ᘁX : C),
      X ◁ d.hom ≫ ε_ (ᘁX : C) X =
          (θ.hom.app X ≫ rightDualLoop X (β_ X (Xᘁ : C)).hom) ▷ (Xᘁ : C) ≫
            ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ∧
        d.inv ▷ X ≫ ε_ X (Xᘁ : C) =
          (ᘁX : C) ◁ (θ.hom.app X ≫ leftDualLoop X (β_ (ᘁX : C) X).hom) ≫
            ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) := by
  obtain ⟨t, ht⟩ : ∃ t : X ≅ X, t = θ.app X := ⟨_, rfl⟩
  have e1 : (θ.hom.app X ≫ rightDualLoop X (β_ X (Xᘁ : C)).hom) ▷ (Xᘁ : C) ≫
      ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
    have e : (θ.hom.app X ≫ rightDualLoop X (β_ X (Xᘁ : C)).hom) ▷ (Xᘁ : C) ≫
        ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
        (t.hom ≫ rightDualLoop X (β_ X (Xᘁ : C)).hom) ▷ (Xᘁ : C) ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by rw [ht]; rfl
    rw [e, comp_whiskerRight, Category.assoc, rightDualLoop_whiskerRight_comp_evaluation]
  have e2 : (ᘁX : C) ◁ (θ.hom.app X ≫ leftDualLoop X (β_ (ᘁX : C) X).hom) ≫
      ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
      (ᘁX : C) ◁ t.hom ≫ (β_ (ᘁX : C) X).hom ≫ ε_ (ᘁX : C) X := by
    have e : (ᘁX : C) ◁ (θ.hom.app X ≫ leftDualLoop X (β_ (ᘁX : C) X).hom) ≫
        ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) =
        (ᘁX : C) ◁ (t.hom ≫ leftDualLoop X (β_ (ᘁX : C) X).hom) ≫
          ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) := by rw [ht]; rfl
    rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_leftDualLoop_comp_evaluation]
  have key1 : (Xᘁ : C) ◁ t.hom ≫ (Xᘁ : C) ◁ t.hom ≫ Pivotal.monodromy (Xᘁ : C) X ≫
      ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    rw [ht]
    exact whiskerLeft_sq_comp_monodromy_comp_evaluation_of_twist X (Xᘁ : C) (θ.app X)
      (θ.app (Xᘁ : C)) (h.1.whiskerRight_app_comp_monodromy_comp_evaluation X (Xᘁ : C))
      (h.whiskerRight_app_comp_evaluation X (Xᘁ : C))
  dsimp only [Pivotal.monodromy] at key1
  simp only [Category.assoc] at key1
  let d : (Xᘁ : C) ≅ (ᘁX : C) :=
    leftDualIso (twistedPairing θ X) (inferInstance : ExactPairing (ᘁX : C) X)
  have hd : X ◁ d.hom ≫ ε_ (ᘁX : C) X =
      t.hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
    have hm := @leftAdjointMate_comp_evaluation C _ _ X X
      ⟨(ᘁX : C)⟩ (@HasLeftDual.mk C _ _ X (Xᘁ : C) (twistedPairing θ X)) (𝟙 X)
    rw [id_whiskerRight, Category.id_comp] at hm
    rw [ht]
    exact hm
  refine ⟨d, hd.trans e1.symm, ?_⟩
  rw [e2, ← cancel_epi (d.hom ▷ X), ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, ← whisker_exchange_assoc, braiding_naturality_left_assoc, hd,
    ← braiding_naturality_right_assoc, key1]

end Ribbon

end TensorCat
