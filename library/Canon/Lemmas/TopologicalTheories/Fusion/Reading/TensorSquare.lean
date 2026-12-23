/-
Squares tensored with identity squares, read at an object.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange

/-!
# Squares tensored with identity squares

In the opposite tensor product a square tensored with the identity square of a 1-morphism reads
at an object as the square stacked with a naturality square.

* `FarTopology.Fusion.OppEnd.reads_tensorNat_idRight`,
  `FarTopology.Fusion.OppEnd.reads_tensorNat_idLeft`: the readings.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a₀ a₁ b₁ b₂ e₀ e₁ : Q}

/-- A square with an identity square on the right, over plain cells. -/
theorem core_readSquareRight {p : a₀ ⟶ a₁} {u : a₁ ⟶ b₁} {x' : b₁ ⟶ b₂} {x : a₀ ⟶ e₀}
    {x₁ : a₁ ⟶ e₁} {q : e₀ ⟶ e₁} {u' : e₁ ⟶ b₂} {z₁ z₂ : a₀ ⟶ a₁} {o₁ : a₁ ⟶ a₁}
    {o' : b₁ ⟶ b₁} {o : a₀ ⟶ a₀} (c₁ : z₁ ≅ p ≫ o₁) (c₂ : z₂ ≅ o ≫ p) (P : z₁ ⟶ z₂)
    (j : o₁ ≅ 𝟙 a₁) (i' : o' ≅ 𝟙 b₁) (i : o ≅ 𝟙 a₀) (n : o₁ ≫ u ⟶ u ≫ o')
    (hn : n ≫ u ◁ i'.hom = j.hom ▷ u ≫ (λ_ u).hom ≫ (ρ_ u).inv)
    (hP : P ≫ c₂.hom ≫ i.hom ▷ p ≫ (λ_ p).hom = c₁.hom ≫ p ◁ j.hom ≫ (ρ_ p).hom)
    (σ : u ≫ x' ≅ x₁ ≫ u') (N : p ≫ x₁ ≅ x ≫ q) :
    ((P ▷ (u ≫ x') ≫ z₂ ◁ σ.hom) ≫ c₂.hom ▷ (x₁ ≫ u') ≫ (α_ _ _ _).hom ≫
        o ◁ ((α_ _ _ _).inv ≫ N.hom ▷ u' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (readComp (whiskerRightIso i x ≪≫ λ_ x) (Iso.refl (q ≫ u'))).hom =
      (c₁.hom ▷ (u ≫ x') ≫ (α_ _ _ _).hom ≫
        p ◁ ((α_ _ _ _).inv ≫ n ▷ x' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (readComp (Iso.refl (p ≫ u)) (whiskerRightIso i' x' ≪≫ λ_ x')).hom ≫
          (Bicategory.sqVPaste N σ).hom := by
  simp only [readComp, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ P ▷ (u ≫ x') ⊗≫ (z₂ ◁ σ.hom ≫ c₂.hom ▷ (x₁ ≫ u')) ⊗≫
          (o ◁ (N.hom ▷ u') ≫ i.hom ▷ ((x ≫ q) ≫ u')) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ▷ (u ≫ x') ⊗≫ c₂.hom ▷ (u ≫ x') ⊗≫
          ((o ≫ p) ◁ σ.hom ≫ i.hom ▷ p ▷ (x₁ ≫ u')) ⊗≫ N.hom ▷ u' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ c₂.hom ≫ i.hom ▷ p ≫ (λ_ p).hom) ▷ (u ≫ x') ⊗≫ p ◁ σ.hom ⊗≫
          N.hom ▷ u' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ c₁.hom ▷ (u ≫ x') ⊗≫ p ◁ (n ≫ u ◁ i'.hom) ▷ x' ⊗≫ p ◁ σ.hom ⊗≫
          N.hom ▷ u' ⊗≫ 𝟙 _ := by rw [hP, hn]; bicategory
    _ = _ := by bicategory

/-- A square with an identity square on the left, over plain cells. -/
theorem core_readSquareLeft {p : a₀ ⟶ a₁} {y₁ : a₁ ⟶ e₁} {y : a₀ ⟶ e₀} {q : e₀ ⟶ e₁}
    {u : a₁ ⟶ b₁} {u' : e₁ ⟶ b₂} {y' : b₁ ⟶ b₂} {z₁ z₂ : a₀ ⟶ e₁} (c₁ : z₁ ≅ p ≫ y₁)
    (c₂ : z₂ ≅ y ≫ q) (P : z₁ ≅ z₂) (N : y₁ ≫ u' ≅ u ≫ y') :
    ((P.hom ▷ (u' ≫ 𝟙 b₂) ≫ z₂ ◁ ((ρ_ u').hom ≫ (λ_ u').inv)) ≫
        c₂.hom ▷ (𝟙 e₁ ≫ u') ≫ (α_ _ _ _).hom ≫
        y ◁ ((α_ _ _ _).inv ≫ ((ρ_ q).hom ≫ (λ_ q).inv) ▷ u' ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
        (readComp (ρ_ y) (Iso.refl (q ≫ u'))).hom =
      (c₁.hom ▷ (u' ≫ 𝟙 b₂) ≫ (α_ _ _ _).hom ≫
        p ◁ ((α_ _ _ _).inv ≫ N.hom ▷ 𝟙 b₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (readComp (Iso.refl (p ≫ u)) (ρ_ y')).hom ≫
          (Bicategory.sqVPaste (c₁.symm ≪≫ P ≪≫ c₂) N.symm).hom := by
  simp only [readComp, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ (P.hom ≫ c₂.hom) ▷ u' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (c₁.hom ≫ c₁.inv) ▷ u' ⊗≫ (P.hom ≫ c₂.hom) ▷ u' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ c₁.hom ▷ u' ⊗≫ p ◁ (N.hom ≫ N.inv) ⊗≫ (c₁.inv ≫ P.hom ≫ c₂.hom) ▷ u' ⊗≫
          𝟙 _ := by
      rw [Iso.hom_inv_id N]; bicategory
    _ = _ := by bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b a' b' c d c' d' : LinearModuleEnd k A}

/-- **A square tensored with the identity square of `v` reads as the square under a naturality
square.** -/
theorem reads_tensorNat_idRight {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (σ : u ≫ x' ≅ x ≫ u') (v : c ⟶ c') (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).tensorNat σ (idNat v)).hom m)
      (readComp (Iso.refl (((tensorAssociator k A).tensorHom u v).hom.trans.app m))
        (readRight k A x' c' m))
      (readComp (readRight k A x c m)
        (Iso.refl (((tensorAssociator k A).tensorHom u' v).hom.trans.app m)))
      (Bicategory.sqVPaste (x.hom.trans.naturality (v.hom.trans.app m))
        (cellIso k A σ (c'.1.obj m))).hom := by
  let t := v.hom.trans.app m
  let P := a.1.map₂ ((ρ_ t).hom ≫ (λ_ t).inv)
  have hP : P ≫ (a.1.mapComp (𝟙 _) t).hom ≫ (a.1.mapId _).hom ▷ a.1.map t ≫
      (λ_ (a.1.map t)).hom =
      (a.1.mapComp t (𝟙 _)).hom ≫ a.1.map t ◁ (a.1.mapId _).hom ≫ (ρ_ (a.1.map t)).hom := by
    simp only [P]
    rw [← Pseudofunctor.map₂_left_unitor, ← Pseudofunctor.map₂_right_unitor,
      ← PrelaxFunctor.map₂_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hn : (u.hom.trans.naturality (𝟙 (c'.1.obj m))).hom ≫
      u.hom.trans.app (c'.1.obj m) ◁ (a'.1.mapId _).hom =
      (a.1.mapId _).hom ▷ u.hom.trans.app (c'.1.obj m) ≫ (λ_ _).hom ≫ (ρ_ _).inv :=
    u.hom.trans.naturality_id (c'.1.obj m)
  have h := core_readSquareRight (a.1.mapComp t (𝟙 _)) (a.1.mapComp (𝟙 _) t) P
    (a.1.mapId (c'.1.obj m)) (a'.1.mapId (c'.1.obj m)) (a.1.mapId (c.1.obj m))
    (u.hom.trans.naturality (𝟙 (c'.1.obj m))).hom hn hP (cellIso k A σ (c'.1.obj m))
    (x.hom.trans.naturality t)
  have e₁ := cellApp_mapComp k A u x' v (𝟙 c') m
  have e₂ := cellApp_mapComp k A x u' (𝟙 c) v m
  let n₁ := cellIso k A ((tensorAssociator k A).tensor.mapComp (u ×ₘ v) (x' ×ₘ 𝟙 c')) m
  let n₂ := cellIso k A ((tensorAssociator k A).tensor.mapComp (x ×ₘ 𝟙 c) (u' ×ₘ v)) m
  let T := P ▷ (u.hom.trans.app (c'.1.obj m) ≫ x'.hom.trans.app (c'.1.obj m)) ≫
    a.1.map (𝟙 _ ≫ t) ◁ (cellIso k A σ (c'.1.obj m)).hom
  refine core_inv_comp n₁ (a := T ≫ n₂.hom) ?_
  refine (congrArg (· ≫ _) ?_).trans (h.trans ?_)
  · exact congrArg (T ≫ ·) e₂
  · exact congrArg (· ≫ _) e₁.symm

/-- **The identity square of `u` tensored with a square reads as the image of the square above an
inverse naturality square.** -/
theorem reads_tensorNat_idLeft (u : a ⟶ a') {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} (τ : v ≫ y' ≅ y ≫ v') (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).tensorNat (idNat u) τ).hom m)
      (readComp (Iso.refl (((tensorAssociator k A).tensorHom u v).hom.trans.app m))
        (readLeft k A a' y' m))
      (readComp (readLeft k A a y m)
        (Iso.refl (((tensorAssociator k A).tensorHom u v').hom.trans.app m)))
      (Bicategory.sqVPaste (a.1.toPseudofunctor.mapSquare (cellIso k A τ m))
        (u.hom.trans.naturality (y'.hom.trans.app m)).symm).hom := by
  let P := a.1.toPseudofunctor.map₂Iso (cellIso k A τ m)
  have h := core_readSquareLeft (u := u.hom.trans.app (c'.1.obj m))
    (u' := u.hom.trans.app (d'.1.obj m)) (a.1.mapComp (v.hom.trans.app m) (y'.hom.trans.app m))
    (a.1.mapComp (y.hom.trans.app m) (v'.hom.trans.app m)) P
    (u.hom.trans.naturality (y'.hom.trans.app m))
  have e₁ := cellApp_mapComp k A u (𝟙 a') v y' m
  have e₂ := cellApp_mapComp k A (𝟙 a) u y v' m
  let n₁ := cellIso k A ((tensorAssociator k A).tensor.mapComp (u ×ₘ v) (𝟙 a' ×ₘ y')) m
  let n₂ := cellIso k A ((tensorAssociator k A).tensor.mapComp (𝟙 a ×ₘ y) (u ×ₘ v')) m
  let T := P.hom ▷ (u.hom.trans.app (d'.1.obj m) ≫ 𝟙 _) ≫
    a.1.map (y.hom.trans.app m ≫ v'.hom.trans.app m) ◁
      ((ρ_ (u.hom.trans.app (d'.1.obj m))).hom ≫ (λ_ _).inv)
  refine core_inv_comp n₁ (a := T ≫ n₂.hom) ?_
  refine (congrArg (· ≫ _) ?_).trans (h.trans ?_)
  · exact congrArg (T ≫ ·) e₂
  · exact congrArg (· ≫ _) e₁.symm

end FarTopology.Fusion.OppEnd

end
