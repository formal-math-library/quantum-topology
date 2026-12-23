/-
The cross square of the opposite tensor product, read at an object.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange

/-!
# The cross square read at an object

In the opposite tensor product the square of a family at two 1-morphisms `f`, `g`, pasted from a
cell over `f` and the naturality of the family at `g`, reads at an object as the two readings one
after the other, followed by the inverse naturality square of `g` at `f`.

* `FarTopology.Fusion.OppEnd.reads_tensorHom_split`: a tensor of `f` and `g` is one after the other.
* `FarTopology.Fusion.OppEnd.reads_crossSquare`: the reading.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- A tensor split into its factors, over identities. -/
theorem core_readTensorSplit {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p q : Q} {P : o ⟶ p}
    {F : p ⟶ q} {O : p ⟶ p} {z : o ⟶ p} (i : O ≅ 𝟙 p) (R : P ⟶ z) (mc : z ≅ P ≫ O)
    (hR : R ≫ mc.hom ≫ P ◁ i.hom ≫ (ρ_ P).hom = 𝟙 P) :
    ((R ▷ F ≫ z ◁ (λ_ F).inv) ≫ mc.hom ▷ (𝟙 p ≫ F) ≫ (α_ _ _ _).hom ≫
        P ◁ ((α_ _ _ _).inv ≫ ((ρ_ O).hom ≫ (λ_ O).inv) ▷ F ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
        (readComp (ρ_ P) (whiskerRightIso i F ≪≫ λ_ F)).hom = 𝟙 (P ≫ F) := by
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = (R ≫ mc.hom ≫ P ◁ i.hom ≫ (ρ_ P).hom) ▷ F := by bicategory
    _ = _ := by rw [hR, id_whiskerRight]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a a' c c' : LinearModuleEnd k A}

/-- A tensor as one factor after the other. -/
abbrev tensorSplit (u : a ⟶ a') (v : c ⟶ c') :
    (tensorAssociator k A).tensorHom u v ≅
      (tensorAssociator k A).tensorHom (𝟙 a) v ≫ (tensorAssociator k A).tensorHom u (𝟙 c') :=
  (tensorAssociator k A).tensorHomIso (λ_ u).symm (ρ_ v).symm ≪≫
    (tensorator (tensorAssociator k A).tensor (𝟙 a) u v (𝟙 c')).symm

/-- **A tensor is one factor after the other.** -/
theorem reads_tensorHom_split (u : a ⟶ a') (v : c ⟶ c') (m : M) :
    Reads (cellApp k A (tensorSplit k A u v).hom m)
      (Iso.refl (((tensorAssociator k A).tensorHom u v).hom.trans.app m))
      (readComp (readLeft k A a v m) (readRight k A u c' m)) (𝟙 _) := by
  let t := v.hom.trans.app m
  have hR : a.1.map₂ (ρ_ t).inv ≫ (a.1.mapComp t (𝟙 _)).hom ≫
      a.1.map t ◁ (a.1.mapId _).hom ≫ (ρ_ (a.1.map t)).hom = 𝟙 (a.1.map t) := by
    rw [← Pseudofunctor.map₂_right_unitor, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id]
  have h := core_readTensorSplit (F := u.hom.trans.app (c'.1.obj m)) (a.1.mapId (c'.1.obj m))
    (a.1.map₂ (ρ_ t).inv) (a.1.mapComp t (𝟙 _)) hR
  let T := a.1.map₂ (ρ_ t).inv ▷ u.hom.trans.app (c'.1.obj m) ≫
    a.1.map (t ≫ 𝟙 _) ◁ (λ_ (u.hom.trans.app (c'.1.obj m))).inv
  refine (congrArg (· ≫ _) ?_).trans (h.trans (Category.comp_id _).symm)
  exact congrArg (T ≫ ·) (cellApp_mapComp k A (𝟙 a) u v (𝟙 c') m)

/-- The other composite is the interchange followed by merging. -/
theorem tensorMerge_eq (v : c ⟶ c') (u : a ⟶ a') :
    tensorator (tensorAssociator k A).tensor v (𝟙 c') (𝟙 a) u ≪≫
        (tensorAssociator k A).tensorHomIso (ρ_ v) (λ_ u) =
      (tensorAssociator k A).tensorInterchange v u ≪≫ (tensorSplit k A v u).symm := by
  ext
  simp only [TensorAssociator.tensorInterchange, tensorSplit, TensorAssociator.tensorHomIso,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Category.assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- **Merging the other composite reads as an inverse naturality square.** -/
theorem reads_tensorHom_merge (v : c ⟶ c') (u : a ⟶ a') (m : M) :
    Reads (cellApp k A (tensorator (tensorAssociator k A).tensor v (𝟙 c') (𝟙 a) u ≪≫
        (tensorAssociator k A).tensorHomIso (ρ_ v) (λ_ u)).hom m)
      (readComp (readRight k A v a m) (readLeft k A c' u m))
      (Iso.refl (((tensorAssociator k A).tensorHom v u).hom.trans.app m))
      (v.hom.trans.naturality (u.hom.trans.app m)).inv := by
  rw [tensorMerge_eq]
  exact ((reads_tensorInterchange k A v u m).comp
    (Reads.inv (η := cellIso k A (tensorSplit k A v u) m) (η' := Iso.refl _)
      (reads_tensorHom_split k A v u m))).of_eq rfl (Category.comp_id _)

variable {x x' : LinearModuleEnd k A} {h : BraidFamily (tensorAssociator k A) a}
  {h' : BraidFamily (tensorAssociator k A) a'}

/-- **The cross square reads as the readings of its two squares one after the other, followed by
the inverse naturality square of `g` at `f`.** -/
theorem reads_crossSquare (n : FamilySquares (tensorAssociator k A) h) {f : a ⟶ a'}
    (γ : CellOver (tensorAssociator k A) h h' f) (g : x ⟶ x') (m : M)
    {H₀ : a.1.obj (x.1.obj m) ⟶ x.1.obj (a.1.obj m)}
    {H₁ : a.1.obj (x'.1.obj m) ⟶ x'.1.obj (a.1.obj m)}
    {H' : a'.1.obj (x'.1.obj m) ⟶ x'.1.obj (a'.1.obj m)}
    (e₀ : (h x).hom.trans.app m ≅ H₀) (e₁ : (h x').hom.trans.app m ≅ H₁)
    (e' : (h' x').hom.trans.app m ≅ H')
    {Γ : f.hom.trans.app (x'.1.obj m) ≫ H' ⟶ H₁ ≫ x'.1.map (f.hom.trans.app m)}
    {N : a.1.map (g.hom.trans.app m) ≫ H₁ ⟶ H₀ ≫ g.hom.trans.app (a.1.obj m)}
    (hγ : Reads (cellApp k A (γ x').hom m) (readComp (readRight k A f x' m) e')
      (readComp e₁ (readLeft k A x' f m)) Γ)
    (hn : Reads (cellApp k A (n g).hom m) (readComp (readLeft k A a g m) e₁)
      (readComp e₀ (readRight k A g a m)) N) :
    Reads (cellApp k A (crossSquare n γ g).hom m)
      (readComp (Iso.refl (((tensorAssociator k A).tensorHom f g).hom.trans.app m)) e')
      (readComp e₀ (Iso.refl (((tensorAssociator k A).tensorHom g f).hom.trans.app m)))
      ((α_ _ _ _).hom ≫ a.1.map (g.hom.trans.app m) ◁ Γ ≫ (α_ _ _ _).inv ≫
        N ▷ x'.1.map (f.hom.trans.app m) ≫ (α_ _ _ _).hom ≫
        H₀ ◁ (g.hom.trans.naturality (f.hom.trans.app m)).inv) := by
  refine ((reads_tensorHom_split k A f g m).whiskerRight.comp (Reads.associator.comp
    (hγ.whiskerLeft.comp (Reads.associator_inv.comp (hn.whiskerRight.comp (Reads.associator.comp
      (reads_tensorHom_merge k A g f m).whiskerLeft)))))).of_eq rfl ?_
  exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)

end FarTopology.Fusion.OppEnd

end
