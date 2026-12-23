/-
Passing an object through a composite of module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassComposite
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Composites

/-!
# Passing through a composite

The square of passing `x` through a composite is that of the second 2-functor pasted with the
image of that of the first.

* `FarTopology.Fusion.compOver_comp`: composites of cells over a composite of pseudofunctors.
* `FarTopology.Fusion.passSquare_comp`: the law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.ModuleTwoFunctor

section Plain

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] (F : M ⥤ᵖ N) (G : N ⥤ᵖ P)

/-- Equal squares commute along identities. -/
theorem squareComm_refl_of_hom_eq {D : Type u₄} [Bicategory.{w₄, v₄} D] {a a' b b' : D}
    {u : a ⟶ a'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : b ⟶ b'} {n m : u ≫ x' ≅ x ≫ v}
    (h : m.hom = n.hom) : SquareComm n m (Iso.refl x).hom (Iso.refl x').hom := by
  simp [SquareComm, h]

/-- The composition constraint of a composite of pseudofunctors. -/
theorem compComposite_mapComp {X Y Z : M} (r : X ⟶ Y) (s : Y ⟶ Z) :
    ((F.comp G).mapComp r s).inv =
      (G.mapComp (F.map r) (F.map s)).inv ≫ G.map₂ (F.mapComp r s).inv := by
  rfl

/-- Composites of cells over a composite of pseudofunctors are pasted from those over its
factors. -/
theorem compOver_comp {X Y Z : M} {A₀ A₁ A₂ : N} {z w t : P} {u : z ⟶ w} {v : w ⟶ t}
    {e : z ⟶ G.obj A₀} {e₁ : w ⟶ G.obj A₁} {e₂ : t ⟶ G.obj A₂} {f : A₀ ⟶ F.obj X}
    {f₁ : A₁ ⟶ F.obj Y} {f₂ : A₂ ⟶ F.obj Z} {g : z ⟶ (F.comp G).obj X}
    {g₁ : w ⟶ (F.comp G).obj Y} {g₂ : t ⟶ (F.comp G).obj Z} {p : A₀ ⟶ A₁} {q : A₁ ⟶ A₂}
    {r : X ⟶ Y} {s : Y ⟶ Z} {n : u ≫ e₁ ≅ e ≫ G.map p} {m : v ≫ e₂ ≅ e₁ ≫ G.map q}
    {n' : p ≫ f₁ ≅ f ≫ F.map r} {m' : q ≫ f₂ ≅ f₁ ≫ F.map s}
    {n'' : u ≫ g₁ ≅ g ≫ (F.comp G).map r} {m'' : v ≫ g₂ ≅ g₁ ≫ (F.comp G).map s}
    {i : e ≫ G.map f ⟶ g} {i₁ : e₁ ≫ G.map f₁ ⟶ g₁} {i₂ : e₂ ≫ G.map f₂ ⟶ g₂}
    (hn : SquareComm (pasteNat n (G.mapSquare n')) n'' i i₁)
    (hm : SquareComm (pasteNat m (G.mapSquare m')) m'' i₁ i₂) :
    SquareComm (pasteNat (G.compOver n m) (G.mapSquare (F.compOver n' m')))
      ((F.comp G).compOver n'' m'') i i₂ := by
  have h := hn.sqVPaste hm
  rw [← pasteNat_sqVPaste] at h
  have h₁ : LegsComm (Bicategory.sqVPaste (G.mapSquare n') (G.mapSquare m'))
      (G.mapSquare (F.compOver n' m')) (G.mapComp p q).inv ((F.comp G).mapComp r s).inv := by
    have e := (G.mapSquare_sqVPaste n' m').comp
      (G.mapSquare_legsComm (Pseudofunctor.OverCell.compOver_legsComm (F := F) n' m'))
    rw [PrelaxFunctor.map₂_id, Category.comp_id, ← compComposite_mapComp] at e
    exact e
  exact h.of_legsComm_iso (Iso.refl (u ≫ v)) ((F.comp G).mapComp r s).symm
    (LegsComm.pasteNat (Pseudofunctor.OverCell.compOver_legsComm (F := G) n m) h₁)
    (Pseudofunctor.OverCell.compOver_legsComm (F := F.comp G) n'' m'')

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {A : ModuleTwoCategory MC M}
  {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- **Passing through a composite.** -/
theorem passSquare_comp (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)
    (β : Braiding MC.toTensorAssociator) (x c : C) (m : M) :
    SquareComm
      (pasteNat (passSquare G β x c (F.obj m))
        (G.toPseudofunctor.mapSquare (passSquare F β x c m)))
      (passSquare (F.comp G) β x c m) (compMerge F G c x m).hom (compMerge F G x c m).hom := by
  have hP : SquareComm
      (pasteNat (passNat G (β.bApp c x) (F.obj m))
        (G.toPseudofunctor.mapSquare (passNat F (β.bApp c x) m)))
      (passNat (F.comp G) (β.bApp c x) m) (Iso.refl _).hom (Iso.refl _).hom :=
    squareComm_refl_of_hom_eq (passNat_compFunctor F G (β.bApp c x) m)
  exact compOver_comp F.toPseudofunctor G.toPseudofunctor (liftCell_comp F G c x m)
    (compOver_comp F.toPseudofunctor G.toPseudofunctor hP (squareComm_compω F G x c m))

end FarTopology.Fusion

end
