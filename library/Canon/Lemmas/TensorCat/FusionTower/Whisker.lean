import Canon.Lemmas.TensorCat.FusionTower.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The right action of a monoidal category on the limit category of a tower

For an object `A` of a `ℂ`-linear monoidal category `C`, a morphism of level `n` from `p` to `q`,
that is a morphism `W_n ⊗ p ⟶ W_n ⊗ q`, is tensored on the right with an object `z` of `C`: this
gives a morphism of level `n` from `p ⊗ z` to `q ⊗ z`, and the operation passes to the limit
category `TowerLimit A`.

## Main definitions

* `TensorCat.towerWhisker A n p q z`: the operation at level `n`, a linear map.
* `TensorCat.TowerLimit.whiskerRight f z`: the operation in the limit category.
* `TensorCat.TowerLimit.monoidalRightAction`: the right action of `C` on the limit category.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Tensoring a morphism of level `n` with an object `z` on the right: the morphism `f ▷ z`,
conjugated by the associator. -/
def towerWhisker (A : C) (n : ℕ) (p q z : C) :
    TowerHom A n p q →ₗ[ℂ] TowerHom A n (p ⊗ z) (q ⊗ z) where
  toFun f := (α_ (towerObj A n) p z).inv ≫ f ▷ z ≫ (α_ (towerObj A n) q z).hom
  map_add' f g := by
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply]

/-- Tensoring `f` with `z` on the right gives `f ▷ z` conjugated by the associators. -/
theorem towerWhisker_apply (A : C) (n : ℕ) (p q z : C) (f : TowerHom A n p q) :
    towerWhisker A n p q z f =
      (α_ (towerObj A n) p z).inv ≫ f ▷ z ≫ (α_ (towerObj A n) q z).hom :=
  rfl

/-- Tensoring on the right commutes with amplification. -/
theorem towerAmp_towerWhisker (A : C) (n : ℕ) (p q z : C) (f : TowerHom A n p q) :
    towerAmp A n (p ⊗ z) (q ⊗ z) (towerWhisker A n p q z f) =
      towerWhisker A (n + 1) p q z (towerAmp A n p q f) := by
  rw [towerAmp_apply, towerWhisker_apply, towerWhisker_apply, towerAmp_apply]
  show (α_ A (towerObj A n) (p ⊗ z)).hom ≫
      A ◁ ((α_ (towerObj A n) p z).inv ≫ f ▷ z ≫ (α_ (towerObj A n) q z).hom) ≫
        (α_ A (towerObj A n) (q ⊗ z)).inv =
    (α_ (A ⊗ towerObj A n) p z).inv ≫
      ((α_ A (towerObj A n) p).hom ≫ A ◁ f ≫ (α_ A (towerObj A n) q).inv) ▷ z ≫
        (α_ (A ⊗ towerObj A n) q z).hom
  monoidal

/-- Tensoring on the right commutes with iterated amplification. -/
theorem towerAmpLE_towerWhisker (A : C) {m n : ℕ} (h : m ≤ n) (p q z : C)
    (f : TowerHom A m p q) :
    towerAmpLE A (p ⊗ z) (q ⊗ z) h (towerWhisker A m p q z f) =
      towerWhisker A n p q z (towerAmpLE A p q h f) := by
  induction h with
  | refl => simp
  | step h ih =>
    rw [towerAmpLE_succ A _ _ h, ih, towerAmp_towerWhisker, ← towerAmpLE_succ A _ _ h]

namespace TowerLimit

variable {A : C}

/-- `f ⊗ 𝟙_z`: at level `n` the morphism `f ▷ z` conjugated by the associator. -/
noncomputable def whiskerRight {p q : TowerLimit A} (f : p ⟶ q) (z : C) :
    (⟨p.obj ⊗ z⟩ : TowerLimit A) ⟶ ⟨q.obj ⊗ z⟩ :=
  DirectLimit.map (F₁ := fun n => TowerHom A n p.obj q.obj)
    (F₂ := fun n => TowerHom A n (p.obj ⊗ z) (q.obj ⊗ z))
    (fun _ _ h => towerAmpLE A p.obj q.obj h)
    (fun _ _ h => towerAmpLE A (p.obj ⊗ z) (q.obj ⊗ z) h)
    (fun n => towerWhisker A n p.obj q.obj z)
    (fun _ _ h x => towerAmpLE_towerWhisker A h p.obj q.obj z x) f

/-- `whiskerRight` of the class of a morphism `f` of level `n` is the class of `f ▷ z` conjugated by
the associators. -/
theorem whiskerRight_homMk {p q : TowerLimit A} (n : ℕ) (f : TowerHom A n p.obj q.obj) (z : C) :
    whiskerRight (homMk n f) z =
      homMk (c := ⟨p.obj ⊗ z⟩) (d := ⟨q.obj ⊗ z⟩) n
        ((α_ (towerObj A n) p.obj z).inv ≫ f ▷ z ≫ (α_ (towerObj A n) q.obj z).hom) :=
  rfl

/-- `whiskerRight` preserves identities. -/
@[simp] theorem whiskerRight_id (p : TowerLimit A) (z : C) : whiskerRight (𝟙 p) z = 𝟙 _ := by
  rw [id_eq_homMk p 0, whiskerRight_homMk, id_eq_homMk _ 0]
  congr 1
  rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- `whiskerRight` preserves composition. -/
@[simp] theorem whiskerRight_comp {p q r : TowerLimit A} (f : p ⟶ q) (g : q ⟶ r) (z : C) :
    whiskerRight (f ≫ g) z = whiskerRight f z ≫ whiskerRight g z := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
  rw [homMk_comp_homMk, whiskerRight_homMk, whiskerRight_homMk, whiskerRight_homMk,
    homMk_comp_homMk]
  congr 1
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- `whiskerRight` is additive in the morphism. -/
theorem whiskerRight_add {p q : TowerLimit A} (f g : p ⟶ q) (z : C) :
    whiskerRight (f + g) z = whiskerRight f z + whiskerRight g z := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
  rw [← homMk_add, whiskerRight_homMk, whiskerRight_homMk, whiskerRight_homMk, ← homMk_add]
  congr 1
  exact (towerWhisker A n p.obj q.obj z).map_add x y

/-- `whiskerRight` commutes with scalar multiplication. -/
theorem whiskerRight_smul {p q : TowerLimit A} (r : ℂ) (f : p ⟶ q) (z : C) :
    whiskerRight (r • f) z = r • whiskerRight f z := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [← homMk_smul, whiskerRight_homMk, whiskerRight_homMk, ← homMk_smul]
  congr 1
  exact (towerWhisker A n p.obj q.obj z).map_smul r x

/-- `whiskerRight` of a zero morphism is zero. -/
@[simp] theorem whiskerRight_zero {p q : TowerLimit A} (z : C) :
    whiskerRight (0 : p ⟶ q) z = 0 := by
  have h := whiskerRight_smul (0 : ℂ) (0 : p ⟶ q) z
  rwa [zero_smul, zero_smul] at h

/-- `whiskerRight` commutes with finite sums. -/
theorem whiskerRight_sum {p q : TowerLimit A} {ι : Type*} (s : Finset ι) (f : ι → (p ⟶ q))
    (z : C) : whiskerRight (∑ i ∈ s, f i) z = ∑ i ∈ s, whiskerRight (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, whiskerRight_add, ih]

/-- `whiskerRight` of the image of a morphism `g` of `C` is the image of `g ▷ z`. -/
theorem whiskerRight_ofHom {c d : C} (g : c ⟶ d) (z : C) :
    whiskerRight (ofHom A g) z = ofHom A (g ▷ z) := by
  rw [ofHom, whiskerRight_homMk, ofHom]
  congr 1
  monoidal

/-- Interchange of the action on the left factor with a morphism of `C` on the right factor. -/
@[reassoc]
theorem whiskerRight_comp_ofHom_whiskerLeft {p q : TowerLimit A} (f : p ⟶ q) {z z' : C}
    (g : z ⟶ z') :
    whiskerRight f z ≫ ofHom A (q.obj ◁ g) = ofHom A (p.obj ◁ g) ≫ whiskerRight f z' := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [whiskerRight_homMk, whiskerRight_homMk, ofHom_eq_homMk _ n, ofHom_eq_homMk _ n,
    homMk_comp_homMk, homMk_comp_homMk]
  congr 1
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]

/-- Tensoring with `z ⊗ z'` on the right is tensoring with `z` and then with `z'`, up to the
associators. -/
theorem whiskerRight_tensor {p q : TowerLimit A} (f : p ⟶ q) (z z' : C) :
    whiskerRight f (z ⊗ z') =
      ofHom A (α_ p.obj z z').inv ≫ whiskerRight (whiskerRight f z) z' ≫
        ofHom A (α_ q.obj z z').hom := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [whiskerRight_homMk, whiskerRight_homMk, whiskerRight_homMk, ofHom_eq_homMk _ n,
    ofHom_eq_homMk _ n, homMk_comp_homMk, homMk_comp_homMk]
  congr 1
  monoidal

/-- Tensoring with the unit object on the right is conjugation by the right unitors. -/
theorem whiskerRight_unit {p q : TowerLimit A} (f : p ⟶ q) :
    whiskerRight f (𝟙_ C) = ofHom A (ρ_ p.obj).hom ≫ f ≫ ofHom A (ρ_ q.obj).inv := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [whiskerRight_homMk, ofHom_eq_homMk _ n, ofHom_eq_homMk _ n, homMk_comp_homMk,
    homMk_comp_homMk]
  congr 1
  monoidal

/-- The right action of `C` on the limit category of the tower of `A`: an object `z` of `C` acts
on objects by `p ↦ p ⊗ z`, on morphisms of the limit category by `TowerLimit.whiskerRight`, and a
morphism `g` of `C` acts by the image of `p ◁ g`; the associator and the unit isomorphism are the
images of those of `C`. -/
noncomputable instance monoidalRightAction : MonoidalRightAction C (TowerLimit A) where
  actionObj p z := ⟨p.obj ⊗ z⟩
  actionHomRight p _ _ g := ofHom A (p.obj ◁ g)
  actionHomLeft f z := whiskerRight f z
  actionAssocIso p z z' := ofIso A (α_ p.obj z z').symm
  actionUnitIso p := ofIso A (ρ_ p.obj)
  actionHom_def _ _ := rfl
  actionHomRight_id z p := by
    show ofHom A (p.obj ◁ 𝟙 z) = 𝟙 _
    rw [whiskerLeft_id, ofHom_id]
  id_actionHomLeft z p := whiskerRight_id p z
  actionHom_comp {z z' z'' p p' p''} f₁ f₂ g₁ g₂ := by
    show whiskerRight (f₁ ≫ f₂) z ≫ ofHom A (p''.obj ◁ (g₁ ≫ g₂)) =
      (whiskerRight f₁ z ≫ ofHom A (p'.obj ◁ g₁)) ≫ whiskerRight f₂ z' ≫ ofHom A (p''.obj ◁ g₂)
    rw [whiskerRight_comp, whiskerLeft_comp, ofHom_comp, Category.assoc, Category.assoc,
      ← whiskerRight_comp_ofHom_whiskerLeft_assoc]
  actionAssocIso_hom_naturality {p₁ p₂ z₁ z₂ z₃ z₄} f g h := by
    show (whiskerRight f (z₁ ⊗ z₃) ≫ ofHom A (p₂.obj ◁ (g ⊗ₘ h))) ≫
        ofHom A (α_ p₂.obj z₂ z₄).inv =
      ofHom A (α_ p₁.obj z₁ z₃).inv ≫
        whiskerRight (whiskerRight f z₁ ≫ ofHom A (p₂.obj ◁ g)) z₃ ≫
          ofHom A ((p₂.obj ⊗ z₂) ◁ h)
    rw [whiskerRight_tensor, whiskerRight_comp, whiskerRight_ofHom]
    simp only [Category.assoc, ← ofHom_comp]
    congr 3
    rw [tensorHom_def]
    monoidal
  actionUnitIso_hom_naturality {p p'} f := by
    show ofHom A (ρ_ p.obj).hom ≫ f = whiskerRight f (𝟙_ C) ≫ ofHom A (ρ_ p'.obj).hom
    rw [whiskerRight_unit]
    simp only [Category.assoc, ← ofHom_comp, Iso.inv_hom_id, ofHom_id, Category.comp_id]
  actionHomRight_whiskerRight {z' z''} f z p := by
    show ofHom A (p.obj ◁ f ▷ z) =
      ofHom A (α_ p.obj z' z).inv ≫ whiskerRight (ofHom A (p.obj ◁ f)) z ≫
        ofHom A (α_ p.obj z'' z).hom
    rw [whiskerRight_ofHom, ← ofHom_comp, ← ofHom_comp]
    congr 1
    monoidal
  whiskerRight_actionHomLeft z {z' z''} f p := by
    show ofHom A (p.obj ◁ z ◁ f) =
      ofHom A (α_ p.obj z z').inv ≫ ofHom A ((p.obj ⊗ z) ◁ f) ≫ ofHom A (α_ p.obj z z'').hom
    rw [← ofHom_comp, ← ofHom_comp]
    congr 1
    monoidal
  actionHom_associator z₁ z₂ z₃ p := by
    show ofHom A (p.obj ◁ (α_ z₁ z₂ z₃).hom) ≫ ofHom A (α_ p.obj z₁ (z₂ ⊗ z₃)).inv ≫
        ofHom A (α_ (p.obj ⊗ z₁) z₂ z₃).inv =
      ofHom A (α_ p.obj (z₁ ⊗ z₂) z₃).inv ≫ whiskerRight (ofHom A (α_ p.obj z₁ z₂).inv) z₃
    rw [whiskerRight_ofHom, ← ofHom_comp, ← ofHom_comp, ← ofHom_comp]
    congr 1
    monoidal
  actionHom_leftUnitor z p := by
    show ofHom A (p.obj ◁ (λ_ z).hom) =
      ofHom A (α_ p.obj (𝟙_ C) z).inv ≫ whiskerRight (ofHom A (ρ_ p.obj).hom) z
    rw [whiskerRight_ofHom, ← ofHom_comp]
    congr 1
    monoidal
  actionHom_rightUnitor z p := by
    show ofHom A (p.obj ◁ (ρ_ z).hom) =
      ofHom A (α_ p.obj z (𝟙_ C)).inv ≫ ofHom A (ρ_ (p.obj ⊗ z)).hom
    rw [← ofHom_comp]
    congr 1
    monoidal

end TowerLimit

end TensorCat
