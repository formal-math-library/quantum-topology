/-
The word of a 2-cell with an edge with a free end, cut by a chord and glued again.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeScalar
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PendantAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistWords
import Canon.Lemmas.StringNet.EdgeMoveChoices

/-!
# The word of a pendant edge

Two vertices contracted along a chord have at either end of their word a side of a pendant edge.
Pairing these two ends contracts the vertices along the chord and the edge bundled.

## Main results

* `turnList_contractLeg_close`: the identity for lists of legs.
* `turnList_contractLeg_close_map`: the same, the word read in a second family of legs.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {ι : Type t} (A : ι → C)

/-- **Contracting along a chord and pairing the ends of the pendant edge**, for lists of
legs, is contracting along the two bundled. -/
theorem turnList_contractLeg_close {a a' b b' : ι} (l₁ l₂ : List ι)
    (eA : A a' ⊗ A a ⟶ 𝟙_ C) (eB : A b' ⊗ A b ⟶ 𝟙_ C) (φ₁ : 𝟙_ C ⟶ listObj A (a :: b :: l₁))
    (φ₂ : 𝟙_ C ⟶ listObj A (a' :: (l₂ ++ [b'])))
    (e₁ : (b :: l₁) ++ (l₂ ++ [b']) = (b :: (l₁ ++ l₂)) ++ [b']) :
    turnList A (K' := b' :: b :: (l₁ ++ l₂)) (b :: (l₁ ++ l₂)) [b'] e₁ rfl
          (φ₂ ≫ contractLeg eA φ₁ ▷ listObj A (l₂ ++ [b']) ≫
            (appIso A (b :: l₁) (l₂ ++ [b'])).inv) ≫
        (α_ (A b') (A b) (listObj A (l₁ ++ l₂))).inv ≫
          eB ▷ listObj A (l₁ ++ l₂) ≫ (λ_ _).hom =
      nestContract eB eA φ₁
          (turnList A (K' := b' :: a' :: l₂) (a' :: l₂) [b'] rfl rfl φ₂) ≫
        (appIso A l₁ l₂).inv := by
  have split : (appIso A (b :: l₁) (l₂ ++ [b'])).inv ≫ (castIso A e₁).hom ≫
      (appIso A (b :: (l₁ ++ l₂)) [b']).hom ≫
        ((appIso A (b :: l₁) l₂).hom ⊗ₘ (ρ_ (A b')).hom) =
      listObj A (b :: l₁) ◁ ((appIso A l₂ [b']).hom ≫ listObj A l₂ ◁ (ρ_ (A b')).hom) ≫
        (α_ _ _ _).inv := by
    have h := appIso_assoc (o := A) (b :: l₁) l₂ [b']
    have hg : ((appIso A (b :: l₁) l₂).hom ⊗ₘ (ρ_ (A b')).hom) =
        (appIso A (b :: l₁) l₂).hom ▷ listObj A [b'] ≫ (α_ _ _ _).hom ≫
          listObj A (b :: l₁) ◁ listObj A l₂ ◁ (ρ_ (A b')).hom ≫ (α_ _ _ _).inv := by
      simp only [tensorHom_def]
      monoidal
    refine (congrArg (fun g => _ ≫ _ ≫ _ ≫ g) hg).trans ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Iso.inv_comp_eq]
    erw [reassoc_of% h]
    simp [castIso]
  have hX : turnList A (K' := b' :: b :: (l₁ ++ l₂)) (b :: (l₁ ++ l₂)) [b'] e₁ rfl
        (φ₂ ≫ contractLeg eA φ₁ ▷ listObj A (l₂ ++ [b']) ≫
          (appIso A (b :: l₁) (l₂ ++ [b'])).inv) ≫ A b' ◁ (appIso A (b :: l₁) l₂).hom =
      turnEquiv (listObj A (b :: l₁) ⊗ listObj A l₂) (A b')
        ((φ₂ ≫ A a' ◁ ((appIso A l₂ [b']).hom ≫ listObj A l₂ ◁ (ρ_ (A b')).hom)) ≫
          contractLeg eA φ₁ ▷ (listObj A l₂ ⊗ A b') ≫ (α_ _ _ _).inv) := by
    rw [turnList_last_comp A b' e₁ (appIso A (b :: l₁) l₂).hom]
    simp only [Category.assoc]
    rw [split, whisker_exchange_assoc]
  have hY : turnList A (K' := b' :: a' :: l₂) (a' :: l₂) [b'] rfl rfl φ₂ =
      turnEquiv (A a' ⊗ listObj A l₂) (A b')
        ((φ₂ ≫ A a' ◁ ((appIso A l₂ [b']).hom ≫ listObj A l₂ ◁ (ρ_ (A b')).hom)) ≫
          (α_ _ _ _).inv) := by
    refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      (MonoidalCategory.whiskerLeft_id _ _).symm)).trans
        ((turnList_last_comp A b' rfl (𝟙 (listObj A (a' :: l₂))) φ₂).trans ?_)
    refine congrArg _ ?_
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, appIso_cons_hom, id_tensorHom,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  rw [nestContract, hY, Category.assoc (turnEquiv _ _ _)]
  refine Eq.trans ?_ (congrArg (· ≫ (appIso A l₁ l₂).inv)
    (turnEquiv_contractLeg_close eA eB φ₁ _))
  rw [← hX]
  simp only [Category.assoc, appIso_cons_hom, MonoidalCategory.whiskerLeft_comp]
  refine congrArg (_ ≫ ·) ?_
  have h : (α_ (A b') (A b) _).inv ≫ eB ▷ _ ≫ (λ_ _).hom =
      (α_ (A b') (A b) _).inv ≫ ((eB ▷ (listObj A (l₁ ++ l₂)) ≫ (λ_ _).hom) ≫
        ((appIso A l₁ l₂).hom ≫ (appIso A l₁ l₂).inv)) := by simp
  rw [h]
  simp only [Category.assoc]
  rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

/-- The identity, when the word of the pendant edge is read through corresponding legs. -/
theorem turnList_contractLeg_close_map {L : Type t} {B : L → C} {f : ι → L}
    (hA : ∀ y, A y = B (f y)) {u u' x : ι} {W₁ W₂ : List ι} {a a' : L}
    (eA : B a' ⊗ B a ⟶ 𝟙_ C) (eB : B (f u') ⊗ B (f u) ⟶ 𝟙_ C) (eB' : A u' ⊗ A u ⟶ 𝟙_ C)
    (hev : eB' = eqToHom (by rw [hA, hA]) ≫ eB)
    (φ₁ : 𝟙_ C ⟶ listObj B (a :: f u :: W₁.map f))
    (φ₂ : 𝟙_ C ⟶ listObj B (a' :: ((x :: W₂).map f ++ [f u'])))
    (φ : 𝟙_ C ⟶ listObj A (u :: (W₁ ++ x :: W₂) ++ [u']))
    (w : listObj A (u :: (W₁ ++ x :: W₂) ++ [u']) =
      listObj B ((f u :: W₁.map f) ++ ((x :: W₂).map f ++ [f u'])))
    (hφ : φ ≫ eqToHom w = φ₂ ≫ contractLeg eA φ₁ ▷ listObj B ((x :: W₂).map f ++ [f u']) ≫
      (appIso B (f u :: W₁.map f) ((x :: W₂).map f ++ [f u'])).inv)
    (e : listObj A (W₁ ++ x :: W₂) = listObj B (W₁.map f ++ (x :: W₂).map f)) :
    (turnList A (K' := u' :: u :: (W₁ ++ x :: W₂)) (u :: (W₁ ++ x :: W₂)) [u'] rfl rfl φ ≫
        (α_ (A u') (A u) (listObj A (W₁ ++ x :: W₂))).inv ≫
          eB' ▷ listObj A (W₁ ++ x :: W₂) ≫ (λ_ _).hom) ≫ eqToHom e =
      nestContract eB eA φ₁
          (turnList B (K' := f u' :: a' :: (x :: W₂).map f) (a' :: (x :: W₂).map f) [f u']
            rfl rfl φ₂) ≫
        (appIso B (W₁.map f) ((x :: W₂).map f)).inv := by
  have e₁ : (f u :: W₁.map f) ++ ((x :: W₂).map f ++ [f u']) =
      (f u :: (W₁.map f ++ (x :: W₂).map f)) ++ [f u'] := by simp
  rw [← turnList_contractLeg_close B (W₁.map f) ((x :: W₂).map f) eA eB φ₁ φ₂ e₁, ← hφ]
  have hP : (u :: (W₁ ++ x :: W₂)).map f = f u :: (W₁.map f ++ (x :: W₂).map f) := by simp
  have hK : (u :: (W₁ ++ x :: W₂) ++ [u']).map f =
      (f u :: W₁.map f) ++ ((x :: W₂).map f ++ [f u']) := by simp
  have hK' : (u' :: u :: (W₁ ++ x :: W₂)).map f =
      f u' :: f u :: (W₁.map f ++ (x :: W₂).map f) := by simp
  have ht := turnList_map hA (u :: (W₁ ++ x :: W₂)) [u'] hK hK' (e₁.trans (by rw [hP]; rfl))
    (by rw [hP]; rfl) rfl rfl φ
  rw [turnList_congr B hP (rfl : List.map f [u'] = [f u']) _ _ e₁ rfl] at ht
  refine Eq.trans ?_ (congrArg (· ≫ _) ht.symm)
  rw [hev]
  have hu := hA u
  have hu' := hA u'
  have key : ∀ {P P' Q Q' R R' : C} (hp : P = P') (hq : Q = Q') (hr : R = R')
      (g : P' ⊗ Q' ⟶ 𝟙_ C) (h₁ : P ⊗ Q = P' ⊗ Q') (h₂ : P ⊗ (Q ⊗ R) = P' ⊗ (Q' ⊗ R')),
      ((α_ P Q R).inv ≫ (eqToHom h₁ ≫ g) ▷ R ≫ (λ_ R).hom) ≫ eqToHom hr =
        eqToHom h₂ ≫ (α_ P' Q' R').inv ≫ g ▷ R' ≫ (λ_ R').hom := by
    intro P P' Q Q' R R' hp hq hr g h₁ h₂
    subst hp hq hr
    simp
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simpa only [Category.assoc] using key hu' hu e eB _ _

end ShortProofs.TuraevViroExtended
