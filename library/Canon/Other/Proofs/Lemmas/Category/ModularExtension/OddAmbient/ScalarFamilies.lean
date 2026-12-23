import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Parts

/-!
# Equivariant families on triple products

A family of endomorphisms of the triple products of an odd ambient is equivariant if it is natural,
linear over the even objects in the first and in the last factor and balanced between the first
two. The three projections to the even part of two of the three factors are equivariant, and so
are their composites.

## Main definitions

* `Canon.OddAmbient.IsEquivariant`
* `Canon.OddAmbient.rightProj`, `Canon.OddAmbient.leftProj`, `Canon.OddAmbient.crossProj`: the
  projections to the even part of the last two, of the first two and of the outer two factors.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

/-- A family of endomorphisms of triple products which is natural, linear over the even objects in
the first and last factors, and balanced between the first two factors. -/
structure IsEquivariant (F : ∀ X Y Z : A.carrier, X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z)) : Prop where
  natural : ∀ {X X' Y Y' Z Z' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    F X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) = (f ⊗ₘ (g ⊗ₘ h)) ≫ F X' Y' Z'
  linear_left : ∀ {b : A.carrier} (X Y Z : A.carrier), A.even.prop b →
    F (b ⊗ X) Y Z ≫ (α_ b X (Y ⊗ Z)).hom = (α_ b X (Y ⊗ Z)).hom ≫ b ◁ F X Y Z
  balanced : ∀ {b : A.carrier} (X Y Z : A.carrier), A.even.prop b →
    F (X ⊗ b) Y Z ≫ ((α_ X b (Y ⊗ Z)).hom ≫ X ◁ (α_ b Y Z).inv) =
      ((α_ X b (Y ⊗ Z)).hom ≫ X ◁ (α_ b Y Z).inv) ≫ F X (b ⊗ Y) Z
  linear_right : ∀ {b : A.carrier} (X Y Z : A.carrier), A.even.prop b →
    F X Y (Z ⊗ b) ≫ (X ◁ (α_ Y Z b).inv ≫ (α_ X (Y ⊗ Z) b).inv) =
      (X ◁ (α_ Y Z b).inv ≫ (α_ X (Y ⊗ Z) b).inv) ≫ F X Y Z ▷ b

variable {A}

/-- The composite of two equivariant families is equivariant. -/
theorem IsEquivariant.comp {F G : ∀ X Y Z : A.carrier, X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z)}
    (hF : A.IsEquivariant F) (hG : A.IsEquivariant G) :
    A.IsEquivariant fun X Y Z => F X Y Z ≫ G X Y Z where
  natural f g h := by rw [Category.assoc, hG.natural, ← Category.assoc, hF.natural, Category.assoc]
  linear_left X Y Z hb := by
    rw [Category.assoc, hG.linear_left X Y Z hb, ← Category.assoc, hF.linear_left X Y Z hb,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  balanced X Y Z hb := by
    rw [Category.assoc, hG.balanced X Y Z hb, ← Category.assoc, hF.balanced X Y Z hb,
      Category.assoc]
  linear_right X Y Z hb := by
    rw [Category.assoc, hG.linear_right X Y Z hb, ← Category.assoc, hF.linear_right X Y Z hb,
      comp_whiskerRight, Category.assoc]

omit [RigidCategory B] in
/-- Conjugates of intertwined endomorphisms are intertwined. -/
private theorem conj_intertwine {M N M' N' : A.carrier} (e : M ≅ N) (e' : M' ≅ N')
    {G : N ⟶ N} {G' : N' ⟶ N'} {j : M ⟶ M'} (j' : N ⟶ N') (he : j ≫ e'.hom = e.hom ≫ j')
    (hG : G ≫ j' = j' ≫ G') :
    (e.hom ≫ G ≫ e.inv) ≫ j = j ≫ e'.hom ≫ G' ≫ e'.inv := by
  have h : e.inv ≫ j = j' ≫ e'.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, he, Iso.inv_hom_id_assoc]
  rw [Category.assoc, Category.assoc, h, reassoc_of% hG, reassoc_of% he]

/-- The projection commutes with moving an even factor out on the left. -/
theorem evenProj_associator_left {b : A.carrier} (hb : A.even.prop b) (X Y : A.carrier) :
    A.evenProj ((b ⊗ X) ⊗ Y) ≫ (α_ b X Y).hom = (α_ b X Y).hom ≫ b ◁ A.evenProj (X ⊗ Y) := by
  rw [A.whiskerLeft_evenProj hb, A.evenProj_naturality]

/-- The projection commutes with moving an even factor out on the right. -/
theorem evenProj_associator_right {b : A.carrier} (hb : A.even.prop b) (X Y : A.carrier) :
    A.evenProj (X ⊗ (Y ⊗ b)) ≫ (α_ X Y b).inv = (α_ X Y b).inv ≫ A.evenProj (X ⊗ Y) ▷ b := by
  rw [A.whiskerRight_evenProj hb, A.evenProj_naturality]

variable (A)

/-- The projection to the even part of the last two factors. -/
def rightProj (X Y Z : A.carrier) : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  X ◁ A.evenProj (Y ⊗ Z)

/-- The projection to the even part of the first two factors. -/
def leftProj (X Y Z : A.carrier) : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  (α_ X Y Z).inv ≫ A.evenProj (X ⊗ Y) ▷ Z ≫ (α_ X Y Z).hom

/-- The braiding of the first two of three factors. -/
def crossing (X Y Z : A.carrier) : X ⊗ (Y ⊗ Z) ≅ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z

/-- The projection to the even part of the outer two factors, the first passing over the second. -/
def crossProj (X Y Z : A.carrier) : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  (A.crossing X Y Z).hom ≫ A.rightProj Y X Z ≫ (A.crossing X Y Z).inv

omit [RigidCategory B] in
theorem crossing_naturality {X X' Y Y' Z Z' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ (A.crossing X' Y' Z').hom =
      (A.crossing X Y Z).hom ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  simp only [crossing, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_assoc, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality, Category.comp_id, ← associator_naturality,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem rightProj_natural {X X' Y Y' Z Z' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    A.rightProj X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) = (f ⊗ₘ (g ⊗ₘ h)) ≫ A.rightProj X' Y' Z' := by
  rw [rightProj, rightProj, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, A.evenProj_naturality, Category.id_comp, Category.comp_id]

theorem isEquivariant_rightProj : A.IsEquivariant A.rightProj where
  natural := A.rightProj_natural
  linear_left X Y Z _ := by simp [rightProj]
  balanced {b} X Y Z hb := by
    rw [rightProj, rightProj, associator_naturality_right_assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      A.whiskerLeft_evenProj hb, A.evenProj_naturality]
  linear_right {b} X Y Z hb := by
    rw [rightProj, rightProj, ← MonoidalCategory.whiskerLeft_comp_assoc,
      evenProj_associator_right hb, MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      associator_inv_naturality_middle]

theorem isEquivariant_leftProj : A.IsEquivariant A.leftProj where
  natural {X X' Y Y' Z Z'} f g h := by
    refine conj_intertwine (α_ X Y Z).symm (α_ X' Y' Z').symm ((f ⊗ₘ g) ⊗ₘ h)
      (associator_inv_naturality f g h) ?_
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      A.evenProj_naturality, Category.id_comp, Category.comp_id]
  linear_left {b} X Y Z hb := by
    have h := conj_intertwine (α_ (b ⊗ X) Y Z).symm (whiskerLeftIso b (α_ X Y Z).symm)
      (G := A.evenProj ((b ⊗ X) ⊗ Y) ▷ Z) (G' := b ◁ A.evenProj (X ⊗ Y) ▷ Z)
      (j := (α_ b X (Y ⊗ Z)).hom) ((α_ b X Y).hom ▷ Z ≫ (α_ b (X ⊗ Y) Z).hom) (by simp)
      (by rw [← comp_whiskerRight_assoc, evenProj_associator_left hb, comp_whiskerRight_assoc,
        Category.assoc, associator_naturality_middle])
    simpa [leftProj] using h
  balanced {b} X Y Z _ := by
    refine conj_intertwine (α_ (X ⊗ b) Y Z).symm (α_ X (b ⊗ Y) Z).symm ((α_ X b Y).hom ▷ Z)
      (by simp) ?_
    rw [← comp_whiskerRight, ← comp_whiskerRight, A.evenProj_naturality]
  linear_right X Y Z _ := by simp [leftProj]

theorem isEquivariant_crossProj : A.IsEquivariant A.crossProj where
  natural {X X' Y Y' Z Z'} f g h :=
    conj_intertwine (A.crossing X Y Z) (A.crossing X' Y' Z') (g ⊗ₘ (f ⊗ₘ h))
      (A.crossing_naturality f g h) (A.rightProj_natural g f h)
  linear_left {b} X Y Z hb := by
    have h := conj_intertwine (A.crossing (b ⊗ X) Y Z) (whiskerLeftIso b (A.crossing X Y Z))
      (G := A.rightProj Y (b ⊗ X) Z) (G' := b ◁ A.rightProj Y X Z)
      (j := (α_ b X (Y ⊗ Z)).hom)
      (Y ◁ (α_ b X Z).hom ≫ (α_ Y b (X ⊗ Z)).inv ≫ (β_ b Y).inv ▷ (X ⊗ Z) ≫
        (α_ b Y (X ⊗ Z)).hom)
      (by simp [crossing, BraidedCategory.braiding_tensor_left_hom])
      (by
        rw [rightProj, rightProj, ← MonoidalCategory.whiskerLeft_comp_assoc,
          evenProj_associator_left hb, MonoidalCategory.whiskerLeft_comp_assoc]
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right])
    simpa [crossProj] using h
  balanced {b} X Y Z hb := by
    refine conj_intertwine (A.crossing (X ⊗ b) Y Z) (A.crossing X (b ⊗ Y) Z)
      (Y ◁ ((β_ X b).hom ▷ Z ≫ (α_ b X Z).hom) ≫ (α_ Y b (X ⊗ Z)).inv ≫
        (β_ b Y).inv ▷ (X ⊗ Z)) ?_ ?_
    · have h : (β_ (X ⊗ b) Y).hom ≫ Y ◁ (β_ X b).hom =
          (β_ X b).hom ▷ Y ≫ (β_ (b ⊗ X) Y).hom :=
        (BraidedCategory.braiding_naturality_left (β_ X b).hom Y).symm
      have h' : (β_ (X ⊗ b) Y).hom ≫ Y ◁ (β_ X b).hom ≫ (α_ Y b X).inv ≫ (β_ b Y).inv ▷ X =
          (α_ X b Y).hom ≫ (β_ X (b ⊗ Y)).hom := by
        rw [← Category.assoc, h]
        simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
      calc _ = (α_ (X ⊗ b) Y Z).inv ≫ ((α_ X b Y).hom ≫ (β_ X (b ⊗ Y)).hom) ▷ Z ≫
              (α_ (b ⊗ Y) X Z).hom := by simp [crossing]
        _ = _ := by rw [← h']; simp [crossing]
    · rw [rightProj, rightProj, ← MonoidalCategory.whiskerLeft_comp_assoc,
        A.evenProj_naturality_assoc, evenProj_associator_left hb]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
  linear_right {b} X Y Z hb := by
    have h := conj_intertwine (A.crossing X Y (Z ⊗ b)) (whiskerRightIso (A.crossing X Y Z) b)
      (G := A.rightProj Y X (Z ⊗ b)) (G' := A.rightProj Y X Z ▷ b)
      (j := X ◁ (α_ Y Z b).inv ≫ (α_ X (Y ⊗ Z) b).inv)
      (Y ◁ (α_ X Z b).inv ≫ (α_ Y (X ⊗ Z) b).inv)
      (by simp [crossing]) (A.isEquivariant_rightProj.linear_right Y X Z hb)
    simpa [crossProj] using h

end OddAmbient

end Canon

end
