/-
Two vertices merged along a subdivided loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeScalar
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PendantAlgebra
import Canon.Lemmas.StringNet.TurnDress

/-!
# Two vertices merged along a subdivided loop

Two vertices meet along a loop cut into two sides.  Turning the second vertex so that the first
side is in front, contracting along it and pairing the two ends left by the second side is the
contraction of the two vertices along both sides.

## Main results

* `contract_turn_pair`: the identity, on words of legs.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} (A : L → C)

/-- The word `K` followed by the one side `b`, as a product. -/
def endIso (K : List L) (b : L) : listObj A (K ++ [b]) ≅ listObj A K ⊗ A b :=
  appIso A K [b] ≪≫ whiskerLeftIso (listObj A K) (ρ_ (A b))

/-- Turning the last side to the front and pairing it with the first. -/
theorem turnList_pair (a b : L) (W : List L) (e : A b ⊗ A a ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (a :: W ++ [b])) :
    turnList A (a :: W) [b] rfl rfl ψ ≫ (α_ (A b) (A a) (listObj A W)).inv ≫
        e ▷ listObj A W ≫ (λ_ _).hom =
      turnEquiv (A a ⊗ listObj A W) (A b) (ψ ≫ (endIso A (a :: W) b).hom) ≫
        (α_ (A b) (A a) (listObj A W)).inv ≫ e ▷ listObj A W ≫ (λ_ _).hom := by
  have h : ψ ≫ (endIso A (a :: W) b).hom =
      (ψ ≫ (appIso A (a :: W) [b]).hom) ≫ (𝟙 (A a ⊗ listObj A W) ⊗ₘ (ρ_ (A b)).hom) := by
    rw [id_tensorHom, Category.assoc]
    rfl
  rw [h, turnEquiv_comp_tensorHom, turnList_apply, castIso_refl, castIso_refl]
  simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, tensorHom_id,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simp only [appIso_cons_inv, appIso_nil_inv]
  dsimp only [List.nil_append, List.cons_append, listObj]
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The words of two factors followed by a side. -/
theorem appIso_inv_endIso (K₁ K₂ : List L) (b : L)
    (h : K₁ ++ (K₂ ++ [b]) = K₁ ++ K₂ ++ [b]) :
    (appIso A K₁ (K₂ ++ [b])).inv ≫ (castIso A h).hom ≫ (endIso A (K₁ ++ K₂) b).hom =
      listObj A K₁ ◁ (endIso A K₂ b).hom ≫ (α_ _ _ _).inv ≫
        (appIso A K₁ K₂).inv ▷ A b := by
  have ha := appIso_assoc A K₁ K₂ [b]
  have hcast : (castIso A h).hom ≫ (castIso A (List.append_assoc K₁ K₂ [b])).hom = 𝟙 _ := by
    rw [castIso_hom_trans, castIso_refl]
    rfl
  rw [Iso.inv_comp_eq, endIso, Iso.trans_hom, whiskerLeftIso_hom]
  have key : (appIso A (K₁ ++ K₂) [b]).hom = (castIso A (List.append_assoc K₁ K₂ [b])).hom ≫
      (appIso A K₁ (K₂ ++ [b])).hom ≫ listObj A K₁ ◁ (appIso A K₂ [b]).hom ≫ (α_ _ _ _).inv ≫
        (appIso A K₁ K₂).inv ▷ listObj A [b] := by
    rw [← reassoc_of% ha]
    simp
  rw [key]
  simp only [Category.assoc, reassoc_of% hcast]
  refine congrArg (_ ≫ ·) ?_
  simp only [endIso, Iso.trans_hom, whiskerLeftIso_hom, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange]
  dsimp only [listObj]
  monoidal

/-- **Contracting along the first half of a subdivided loop and pairing the ends of the second
half is contracting along both halves.** -/
theorem contract_turn_pair {a b a' b' : L} {K₁ K₂ : List L} (eA : A a' ⊗ A a ⟶ 𝟙_ C)
    (eB : A b' ⊗ A b ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ listObj A (a :: b :: K₁))
    (φ₂ : 𝟙_ C ⟶ listObj A (b' :: a' :: K₂))
    (h : (b :: K₁) ++ (K₂ ++ [b']) = b :: (K₁ ++ K₂) ++ [b']) :
    turnList A (b :: (K₁ ++ K₂)) [b'] rfl rfl
          (turnList A [b'] (a' :: K₂) (K' := a' :: (K₂ ++ [b'])) rfl rfl φ₂ ≫
            contractLeg eA φ₁ ▷ listObj A (K₂ ++ [b']) ≫
              (appIso A (b :: K₁) (K₂ ++ [b'])).inv ≫ (castIso A h).hom) ≫
        (α_ (A b') (A b) (listObj A (K₁ ++ K₂))).inv ≫ eB ▷ listObj A (K₁ ++ K₂) ≫ (λ_ _).hom =
      nestContract eB eA φ₁ φ₂ ≫ (appIso A K₁ K₂).inv := by
  -- the second vertex, turned and split at its last side
  have hφ : (turnList A [b'] (a' :: K₂) (K' := a' :: (K₂ ++ [b'])) rfl rfl φ₂ ≫
        A a' ◁ (endIso A K₂ b').hom) ≫ (α_ (A a') (listObj A K₂) (A b')).inv =
      turnEquiv (A b') (A a' ⊗ listObj A K₂) φ₂ := by
    have h₂ : φ₂ ≫ (appIso A [b'] (a' :: K₂)).hom =
        (φ₂ : 𝟙_ C ⟶ A b' ⊗ (A a' ⊗ listObj A K₂)) ≫ ((ρ_ (A b')).inv ⊗ₘ 𝟙 _) := by
      simp only [appIso_cons_hom, appIso_nil_hom, tensorHom_id]
      dsimp only [List.nil_append, List.cons_append, listObj]
      refine congrArg (φ₂ ≫ ·) ?_
      monoidal
    rw [turnList_apply, castIso_refl, castIso_refl]
    simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.assoc]
    rw [h₂, turnEquiv_comp_tensorHom, Category.assoc, id_tensorHom, appIso_cons_inv]
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    dsimp only [endIso, Iso.trans_hom, whiskerLeftIso_hom, List.cons_append, listObj]
    rw [show (whiskerLeftIso (listObj A K₂) (ρ_ (A b'))).hom =
      listObj A K₂ ◁ (ρ_ (A b')).hom from rfl]
    calc
      _ = 𝟙 _ ⊗≫ A a' ◁ ((appIso A K₂ [b']).inv ≫ (appIso A K₂ [b']).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [Iso.inv_hom_id]
        monoidal
  -- the merged vertex, split at its last side
  have hmerge : (turnList A [b'] (a' :: K₂) (K' := a' :: (K₂ ++ [b'])) rfl rfl φ₂ ≫
        contractLeg eA φ₁ ▷ listObj A (K₂ ++ [b']) ≫
          (appIso A (b :: K₁) (K₂ ++ [b'])).inv ≫ (castIso A h).hom) ≫
        (endIso A (b :: (K₁ ++ K₂)) b').hom =
      ((turnList A [b'] (a' :: K₂) (K' := a' :: (K₂ ++ [b'])) rfl rfl φ₂ ≫
          A a' ◁ (endIso A K₂ b').hom) ≫
        contractLeg eA φ₁ ▷ (listObj A K₂ ⊗ A b') ≫ (α_ _ _ _).inv) ≫
        (((α_ _ _ _).hom ≫ A b ◁ (appIso A K₁ K₂).inv) ⊗ₘ 𝟙 (A b')) := by
    have hs : (appIso A (b :: K₁) (K₂ ++ [b'])).inv ≫ (castIso A h).hom ≫
        (endIso A (b :: (K₁ ++ K₂)) b').hom =
      listObj A (b :: K₁) ◁ (endIso A K₂ b').hom ≫ (α_ _ _ _).inv ≫
        (appIso A (b :: K₁) K₂).inv ▷ A b' :=
      appIso_inv_endIso A (b :: K₁) K₂ b' h
    simp only [Category.assoc, hs]
    refine congrArg (_ ≫ ·) ?_
    rw [← whisker_exchange_assoc, tensorHom_id, appIso_cons_inv]
  rw [turnList_pair, hmerge, turnEquiv_comp_tensorHom]
  have key := turnEquiv_contractLeg_close eA eB φ₁
    (turnList A [b'] (a' :: K₂) (K' := a' :: (K₂ ++ [b'])) rfl rfl φ₂ ≫
      A a' ◁ (endIso A K₂ b').hom)
  have hclose : (𝟙 (A b') ⊗ₘ ((α_ (A b) (listObj A K₁) (listObj A K₂)).hom ≫
        A b ◁ (appIso A K₁ K₂).inv)) ≫
        (α_ (A b') (A b) (listObj A (K₁ ++ K₂))).inv ≫ eB ▷ listObj A (K₁ ++ K₂) ≫ (λ_ _).hom =
      ((α_ (A b') (A b ⊗ listObj A K₁) (listObj A K₂)).inv ≫
        ((α_ (A b') (A b) (listObj A K₁)).inv ≫ eB ▷ listObj A K₁ ≫
          (λ_ (listObj A K₁)).hom) ▷ listObj A K₂) ≫ (appIso A K₁ K₂).inv := by
    calc
      _ = 𝟙 _ ⊗≫ ((A b' ⊗ A b) ◁ (appIso A K₁ K₂).inv ≫ eB ▷ listObj A (K₁ ++ K₂)) ⊗≫ 𝟙 _ := by
        rw [id_tensorHom]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  rw [Category.assoc, hclose, ← Category.assoc]
  refine congrArg (· ≫ (appIso A K₁ K₂).inv) ?_
  refine key.trans ?_
  rw [hφ, turnEquiv_turnEquiv]
  dsimp only [nestContract, listObj]
  rw [Category.assoc]

end ShortProofs.TuraevViroExtended
