/-
The interchange of the opposite tensor product, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# The interchange read at an object

* `FarTopology.Fusion.OppEnd.reads_tensorInterchange`: the interchange of `f` and `g` reads as the
  inverse naturality square of `f` at `g`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- The interchange between comparisons of composites, over identities. -/
theorem core_readInterchange {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p o' p' : Q} {f : o ⟶ p}
    {f' : o' ⟶ p'} {x₁ : o ⟶ o} {x₂ : o' ⟶ o'} {u : o ⟶ o'} {v : p ⟶ p'}
    {u₁ u₂ : o ⟶ o'} (i₁ : x₁ ≅ 𝟙 o) (i₂ : x₂ ≅ 𝟙 o') (c₁ : u₁ ≅ x₁ ≫ u) (c₂ : u₂ ≅ u ≫ x₂)
    (P : u₁ ⟶ u₂) (hP : P ≫ c₂.hom ≫ u ◁ i₂.hom ≫ (ρ_ u).hom =
      c₁.hom ≫ i₁.hom ▷ u ≫ (λ_ u).hom)
    (N : u ≫ f' ≅ f ≫ v) :
    ((P ▷ (f' ≫ 𝟙 p') ≫ u₂ ◁ ((ρ_ f').hom ≫ (λ_ f').inv)) ≫
      c₂.hom ▷ (𝟙 o' ≫ f') ≫ (α_ _ _ _).hom ≫
        u ◁ ((α_ _ _ _).inv ≫ ((ρ_ x₂).hom ≫ (λ_ x₂).inv) ▷ f' ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
        (readComp (ρ_ u) (whiskerRightIso i₂ f' ≪≫ λ_ f')).hom =
      (c₁.hom ▷ (f' ≫ 𝟙 p') ≫ (α_ _ _ _).hom ≫
        x₁ ◁ ((α_ _ _ _).inv ≫ N.hom ▷ 𝟙 p' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (readComp (whiskerRightIso i₁ f ≪≫ λ_ f) (ρ_ v)).hom ≫ N.inv := by
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (P ▷ (f' ≫ 𝟙 p') ≫ u₂ ◁ ((ρ_ f').hom ≫ (λ_ f').inv)) ⊗≫
          (c₂.hom ≫ u ◁ i₂.hom ≫ (ρ_ u).hom) ▷ f' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ c₂.hom ≫ u ◁ i₂.hom ≫ (ρ_ u).hom) ▷ f' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ c₁.hom ▷ f' ⊗≫ i₁.hom ▷ u ▷ f' ⊗≫ (N.hom ≫ N.inv) ⊗≫ 𝟙 _ := by
      rw [hP, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ c₁.hom ▷ f' ⊗≫ (i₁.hom ▷ (u ≫ f') ≫ 𝟙 o ◁ N.hom) ⊗≫ N.inv := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An inverse moved to the other side. -/
theorem core_inv_comp {Q : Type u₂} [Category.{v₂} Q] {x y z w : Q} (n : x ≅ y) {a : x ⟶ z}
    {e : z ⟶ w} {r : y ⟶ w} (h : a ≫ e = n.hom ≫ r) : (n.inv ≫ a) ≫ e = r := by
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' Y Y' : LinearModuleEnd k A}

/-- **The interchange of `f` and `g` reads as the inverse naturality square of `f` at `g`.** -/
theorem reads_tensorInterchange (f : X ⟶ X') (g : Y ⟶ Y') (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).tensorInterchange f g).hom m)
      (readComp (readRight k A f Y m) (readLeft k A X' g m))
      (readComp (readLeft k A X g m) (readRight k A f Y' m))
      (f.hom.trans.naturality (g.hom.trans.app m)).inv := by
  let t := g.hom.trans.app m
  have hP : X.1.map₂ ((λ_ t).hom ≫ (ρ_ t).inv) ≫ (X.1.mapComp t (𝟙 _)).hom ≫
      X.1.map t ◁ (X.1.mapId _).hom ≫ (ρ_ (X.1.map t)).hom =
      (X.1.mapComp (𝟙 _) t).hom ≫ (X.1.mapId _).hom ▷ X.1.map t ≫ (λ_ (X.1.map t)).hom := by
    rw [← Pseudofunctor.map₂_right_unitor, ← Pseudofunctor.map₂_left_unitor,
      ← PrelaxFunctor.map₂_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := core_readInterchange (X.1.mapId (Y.1.obj m)) (X.1.mapId (Y'.1.obj m))
    (X.1.mapComp (𝟙 _) t) (X.1.mapComp t (𝟙 _))
    (X.1.map₂ ((λ_ t).hom ≫ (ρ_ t).inv)) hP (f.hom.trans.naturality t)
  have e₁ := cellApp_mapComp k A f (𝟙 X') (𝟙 Y) g m
  have e₂ := cellApp_mapComp k A (𝟙 X) f g (𝟙 Y') m
  let n₁ := cellIso k A ((tensorAssociator k A).tensor.mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)) m
  let n₂ := cellIso k A ((tensorAssociator k A).tensor.mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')) m
  let T := X.1.map₂ ((λ_ t).hom ≫ (ρ_ t).inv) ▷ (f.hom.trans.app (Y'.1.obj m) ≫ 𝟙 _) ≫
    X.1.map (t ≫ 𝟙 _) ◁ ((ρ_ (f.hom.trans.app (Y'.1.obj m))).hom ≫ (λ_ _).inv)
  refine core_inv_comp n₁ (a := T ≫ n₂.hom) ?_
  refine (congrArg (· ≫ _) ?_).trans (h.trans ?_)
  · exact congrArg (T ≫ ·) e₂
  · exact congrArg (· ≫ _) e₁.symm

end FarTopology.Fusion.OppEnd

end
