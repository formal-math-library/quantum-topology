import Canon.Other.Proofs.Lemmas.Category.Center.Averaging
import Canon.Other.Proofs.Lemmas.Category.Center.Projector

/-!
# Strands of the induced half-braiding

The induced object of `X` has the summands `(A ⊗ X) ⊗ Aᘁ`; a crossing with `U` moves through a
morphism out of `A` on the left and a mate on the right. This file collects the identities of
such strands and of mates that the half-braiding needs.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace DrinfeldCenter

variable (X : C) {A A' A'' B B' B'' U V : C}

/-- The crossing of `(A ⊗ X) ⊗ B` given by `g` on the left and `m` on the right. -/
def strand (g : A ⟶ V ⊗ A') (m : B ⊗ U ⟶ B') : ((A ⊗ X) ⊗ B) ⊗ U ⟶ V ⊗ ((A' ⊗ X) ⊗ B') :=
  (α_ _ _ _).hom ≫ (g ▷ X ⊗ₘ m) ≫ (whiskerRightIso (α_ V A' X) B' ≪≫ α_ V (A' ⊗ X) B').hom

/-- The crossing of `(A' ⊗ X) ⊗ B'` with `U` in the other direction, leaving as `V`. -/
def coStrand (p : U ⊗ A' ⟶ A) (m : B' ⟶ B ⊗ V) :
    U ⊗ ((A' ⊗ X) ⊗ B') ⟶ ((A ⊗ X) ⊗ B) ⊗ V :=
  (whiskerRightIso (α_ U A' X) B' ≪≫ α_ U (A' ⊗ X) B').inv ≫ (p ▷ X ⊗ₘ m) ≫ (α_ _ _ _).inv

/-- A strand followed by a crossing back composes on the left and on the right. -/
theorem strand_comp_coStrand (g : A ⟶ U ⊗ A') (m : B ⊗ U ⟶ B') (p : U ⊗ A' ⟶ A'')
    (m' : B' ⟶ B'' ⊗ U) :
    strand X g m ≫ coStrand X p m' =
      (α_ _ _ _).hom ≫ ((g ≫ p) ▷ X ⊗ₘ (m ≫ m')) ≫ (α_ _ _ _).inv := by
  simp only [strand, coStrand, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
    tensorHom_comp_tensorHom_assoc]

/-- A crossing back followed by a strand composes on the left and on the right. -/
theorem coStrand_comp_strand (p : U ⊗ A' ⟶ A) (m : B' ⟶ B ⊗ U) (g : A ⟶ U ⊗ A'')
    (m' : B ⊗ U ⟶ B'') :
    coStrand X p m ≫ strand X g m' =
      (whiskerRightIso (α_ U A' X) B' ≪≫ α_ U (A' ⊗ X) B').inv ≫ ((p ≫ g) ▷ X ⊗ₘ (m ≫ m')) ≫
        (whiskerRightIso (α_ U A'' X) B'' ≪≫ α_ U (A'' ⊗ X) B'').hom := by
  simp only [strand, coStrand, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
    tensorHom_comp_tensorHom_assoc]

/-- A morphism on the crossed object before a strand goes into its right part. -/
theorem strand_naturality_left {W : C} (f : W ⟶ U) (g : A ⟶ V ⊗ A') (m : B ⊗ U ⟶ B') :
    ((A ⊗ X) ⊗ B) ◁ f ≫ strand X g m = strand X g (B ◁ f ≫ m) := by
  rw [strand, strand, associator_naturality_right_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A morphism on the crossed object after a strand goes into its left part. -/
theorem strand_naturality_right {W : C} (f : V ⟶ W) (g : A ⟶ V ⊗ A') (m : B ⊗ U ⟶ B') :
    strand X g m ≫ f ▷ ((A' ⊗ X) ⊗ B') = strand X (g ≫ f ▷ A') m := by
  simp [strand, tensorHom_def']

/-- Two strands in a row form the strand at the tensor product. -/
theorem strand_comp_strand (g : A ⟶ U ⊗ A') (m : B ⊗ U ⟶ B') (g' : A' ⟶ V ⊗ A'')
    (m' : B' ⊗ V ⟶ B'') :
    strand X (g ≫ U ◁ g' ≫ (α_ U V A'').inv) ((α_ B U V).inv ≫ m ▷ V ≫ m') =
      (α_ _ U V).inv ≫ strand X g m ▷ V ≫ (α_ U _ V).hom ≫ U ◁ strand X g' m' ≫
        (α_ U V _).inv := by
  simp only [strand, tensorHom_def, Iso.trans_hom, whiskerRightIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ g ▷ X ▷ (B ⊗ U ⊗ V) ⊗≫
        U ◁ ((A' ⊗ X) ◁ (m ▷ V) ≫ g' ▷ X ▷ (B' ⊗ V)) ⊗≫
        ((U ⊗ V) ⊗ A'' ⊗ X) ◁ m' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end DrinfeldCenter

section Mate

variable [RightRigidCategory C] {U V J K L : C}

/-- A mate followed by evaluation. -/
theorem mateProj_whiskerRight_ev (p : V ⊗ U ⟶ J) :
    mateProj p ▷ U ≫ ε_ U (Uᘁ : C) = (α_ _ _ _).hom ≫ (Jᘁ : C) ◁ p ≫ ε_ J (Jᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ (V ◁ η_ U (Uᘁ : C) ▷ U ⊗≫ p ▷ ((Uᘁ : C) ⊗ U)) ⊗≫
        (ε_ J (Jᘁ : C) ▷ ((Uᘁ : C) ⊗ U) ≫ (𝟙_ C) ◁ ε_ U (Uᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [mateProj]; monoidal
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ V ◁ η_ U (Uᘁ : C) ▷ U ⊗≫
        (Jᘁ : C) ◁ (p ▷ ((Uᘁ : C) ⊗ U) ≫ J ◁ ε_ U (Uᘁ : C)) ⊗≫
        ε_ J (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := ε_ J (Jᘁ : C))]; monoidal
    _ = 𝟙 _ ⊗≫ (Jᘁ : C) ◁ V ◁ (η_ U (Uᘁ : C) ▷ U ⊗≫ U ◁ ε_ U (Uᘁ : C)) ⊗≫
        (Jᘁ : C) ◁ p ⊗≫ ε_ J (Jᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The mate of a composite of two crossings. -/
theorem mateProj_comp (p : U ⊗ L ⟶ J) (p' : V ⊗ K ⟶ L) :
    mateProj ((α_ U V K).hom ≫ U ◁ p' ≫ p) =
      (α_ _ _ _).inv ≫ mateProj p ▷ V ≫ mateProj p' := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (mateProj p ▷ (V ⊗ 𝟙_ C) ≫ (Lᘁ : C) ◁ V ◁ η_ K (Kᘁ : C)) ⊗≫
        (Lᘁ : C) ◁ p' ▷ (Kᘁ : C) ⊗≫ ε_ L (Lᘁ : C) ▷ (Kᘁ : C) ⊗≫ 𝟙 _ := by
      conv_lhs => arg 2; arg 2; rw [mateProj]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Jᘁ : C) ⊗ U) ◁ V ◁ η_ K (Kᘁ : C) ⊗≫
        (mateProj p ▷ (V ⊗ K) ≫ (Lᘁ : C) ◁ p') ▷ (Kᘁ : C) ⊗≫
        ε_ L (Lᘁ : C) ▷ (Kᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := mateProj p)]; monoidal
    _ = 𝟙 _ ⊗≫ ((Jᘁ : C) ⊗ U) ◁ V ◁ η_ K (Kᘁ : C) ⊗≫
        ((Jᘁ : C) ⊗ U) ◁ p' ▷ (Kᘁ : C) ⊗≫
        (mateProj p ▷ L ≫ ε_ L (Lᘁ : C)) ▷ (Kᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (f := mateProj p)]; monoidal
    _ = _ := by
      rw [mateProj_whiskerRight_ev]; dsimp only [mateProj]; monoidal

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- Taking mates is additive. -/
theorem mateProj_add (p p' : V ⊗ U ⟶ J) : mateProj (p + p') = mateProj p + mateProj p' := by
  simp [mateProj, monoidalComp]

variable (V U J) in
/-- Taking mates as a linear map. -/
def mateProjHom : (V ⊗ U ⟶ J) →ₗ[k] ((Jᘁ : C) ⊗ V ⟶ (Uᘁ : C)) where
  toFun := mateProj
  map_add' := mateProj_add
  map_smul' := mateProj_smul

end Mate

namespace DrinfeldCenter

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]

variable (X : C) (U V A A' B B' : C)

/-- Strands as a bilinear map. -/
def strandHom :
    (A ⟶ V ⊗ A') →ₗ[k] (B ⊗ U ⟶ B') →ₗ[k] (((A ⊗ X) ⊗ B) ⊗ U ⟶ V ⊗ ((A' ⊗ X) ⊗ B')) :=
  LinearMap.mk₂ k (fun g m => strand X g m)
    (fun g g' m => by simp [strand, tensorHom_def])
    (fun c g m => by simp [strand, tensorHom_def])
    (fun g m m' => by simp [strand, tensorHom_def])
    (fun c g m => by simp [strand, tensorHom_def])

/-- Crossings in the other direction as a bilinear map. -/
def coStrandHom :
    (U ⊗ A' ⟶ A) →ₗ[k] (B' ⟶ B ⊗ V) →ₗ[k] (U ⊗ ((A' ⊗ X) ⊗ B') ⟶ ((A ⊗ X) ⊗ B) ⊗ V) :=
  LinearMap.mk₂ k (fun p m => coStrand X p m)
    (fun p p' m => by simp [coStrand, tensorHom_def])
    (fun c p m => by simp [coStrand, tensorHom_def])
    (fun p m m' => by simp [coStrand, tensorHom_def])
    (fun c p m => by simp [coStrand, tensorHom_def])

end DrinfeldCenter

end Canon
