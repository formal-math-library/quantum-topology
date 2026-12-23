import Canon.Lemmas.TensorCat.FusionTower.Level
import Canon.Lemmas.TensorCat.Unitary

/-!
# Iterated amplification is amplification by an object of the tower

The amplification of a morphism `x` of level `n` by `m` levels is the morphism `𝟙_{W_m} ⊗ x`,
carried along the isomorphism `W_m ⊗ W_n ≅ W_{n+m}` of the objects of the tower. In a unitary
fusion category this isomorphism is unitary.

## Main results

* `TensorCat.towerAmpLE_eq_towerObjTensorIso`: the formula for the iterated amplification.
* `TensorCat.dagger_towerObjTensorIso_hom`: the isomorphism `W_m ⊗ W_n ≅ W_{n+m}` is unitary.
* `TensorCat.exists_unitary_towerAmpLE_eq`: the two together, for some unitary isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The amplification by `m` levels of a morphism `x` of level `n` is `𝟙_{W_m} ⊗ x`, carried
along the isomorphism `W_m ⊗ W_n ≅ W_{n+m}`. -/
theorem towerAmpLE_eq_towerObjTensorIso (A : C) (n m : ℕ) (c d : C) (x : TowerHom A n c d) :
    towerAmpLE A c d (Nat.le_add_right n m) x =
      (towerObjTensorIso A m n).inv ▷ c ≫ (α_ (towerObj A m) (towerObj A n) c).hom ≫
        towerObj A m ◁ x ≫ (α_ (towerObj A m) (towerObj A n) d).inv ≫
          (towerObjTensorIso A m n).hom ▷ d := by
  induction m with
  | zero =>
    rw [towerAmpLE_refl A c d n x]
    show x = (λ_ (towerObj A n)).inv ▷ c ≫ (α_ (𝟙_ C) (towerObj A n) c).hom ≫ 𝟙_ C ◁ x ≫
      (α_ (𝟙_ C) (towerObj A n) d).inv ≫ (λ_ (towerObj A n)).hom ▷ d
    simp
  | succ m ih =>
    rw [towerAmpLE_succ A c d (Nat.le_add_right n m) x, ih, towerAmp_apply]
    show (α_ A (towerObj A (n + m)) c).hom ≫
        A ◁ ((towerObjTensorIso A m n).inv ▷ c ≫ (α_ (towerObj A m) (towerObj A n) c).hom ≫
          towerObj A m ◁ x ≫ (α_ (towerObj A m) (towerObj A n) d).inv ≫
            (towerObjTensorIso A m n).hom ▷ d) ≫ (α_ A (towerObj A (n + m)) d).inv =
      (A ◁ (towerObjTensorIso A m n).inv ≫ (α_ A (towerObj A m) (towerObj A n)).inv) ▷ c ≫
        (α_ (A ⊗ towerObj A m) (towerObj A n) c).hom ≫ (A ⊗ towerObj A m) ◁ x ≫
          (α_ (A ⊗ towerObj A m) (towerObj A n) d).inv ≫
            ((α_ A (towerObj A m) (towerObj A n)).hom ≫ A ◁ (towerObjTensorIso A m n).hom) ▷ d
    monoidal

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The isomorphism `W_m ⊗ W_n ≅ W_{n+m}` of the objects of the tower is unitary. -/
theorem dagger_towerObjTensorIso_hom (A : C) (m n : ℕ) :
    dagger (towerObjTensorIso A m n).hom = (towerObjTensorIso A m n).inv := by
  induction m with
  | zero => exact IsUnitaryFusion.dagger_leftUnitor (towerObj A n)
  | succ m ih =>
    show dagger ((α_ A (towerObj A m) (towerObj A n)).hom ≫ A ◁ (towerObjTensorIso A m n).hom) =
      A ◁ (towerObjTensorIso A m n).inv ≫ (α_ A (towerObj A m) (towerObj A n)).inv
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, ih, IsUnitaryFusion.dagger_associator]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The inverse of the isomorphism `W_m ⊗ W_n ≅ W_{n+m}` is the dagger of its inverse. -/
theorem dagger_towerObjTensorIso_inv (A : C) (m n : ℕ) :
    dagger (towerObjTensorIso A m n).inv = (towerObjTensorIso A m n).hom :=
  dagger_inv_of_dagger_hom _ (dagger_towerObjTensorIso_hom A m n)

/-- The amplification by `m` levels is the amplification by the object `W_m`, up to a unitary
isomorphism `W_{n+m} ≅ W_m ⊗ W_n`. -/
theorem exists_unitary_towerAmpLE_eq (A : C) (n m : ℕ) :
    ∃ θ : towerObj A (n + m) ≅ towerObj A m ⊗ towerObj A n, dagger θ.hom = θ.inv ∧
      ∀ (c d : C) (x : TowerHom A n c d),
        towerAmpLE A c d (Nat.le_add_right n m) x =
          θ.hom ▷ c ≫ (α_ (towerObj A m) (towerObj A n) c).hom ≫ towerObj A m ◁ x ≫
            (α_ (towerObj A m) (towerObj A n) d).inv ≫ θ.inv ▷ d :=
  ⟨(towerObjTensorIso A m n).symm, dagger_towerObjTensorIso_inv A m n,
    towerAmpLE_eq_towerObjTensorIso A n m⟩

end TensorCat
