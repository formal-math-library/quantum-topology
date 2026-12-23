import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Tensor
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Cell
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.CellTrivialised

/-!
# Components of the cells of the opposite tensor product

* `FarTopology.Fusion.OppEnd.cellApp_tensorNat`: the component of a tensor of squares.
* `FarTopology.Fusion.OppEnd.cellApp_assocNat`: the naturality of associativity is a unit square.
* `FarTopology.Fusion.OppEnd.isTriv_oppSquare`: it respects trivialisations.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- The opposite of a square made of unitors and two comparisons. -/
theorem oppSquare_unitors {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {x y : Q} {P S R : x ⟶ y}
    (e : P ≅ S) (e' : S ≅ R) :
    (oppSquare (ρ_ P ≪≫ e ≪≫ e' ≪≫ (λ_ R).symm)).hom =
      (ρ_ R).hom ≫ (e'.inv ≫ e.inv) ≫ (λ_ P).inv := by
  simp [oppSquare]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X Y Z X' Y' Z' X'' Y'' : LinearModuleEnd k A}

/-- The component of a tensor of two 2-morphisms. -/
theorem cellApp_tensorHomIso {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f ≅ f') (e' : g ≅ g') (m : M) :
    cellApp k A ((tensorAssociator k A).tensorHomIso e e').hom m =
      X.1.map₂ (cellApp k A e'.hom m) ▷ f.hom.trans.app (Y'.1.obj m) ≫
        X.1.map (g'.hom.trans.app m) ◁ cellApp k A e.hom (Y'.1.obj m) := rfl

/-- The component of a tensor of two inverse 2-morphisms. -/
theorem cellApp_tensorHomIso_inv {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e : f ≅ f') (e' : g ≅ g')
    (m : M) :
    cellApp k A ((tensorAssociator k A).tensorHomIso e e').inv m =
      X.1.map₂ (cellApp k A e'.inv m) ▷ f'.hom.trans.app (Y'.1.obj m) ≫
        X.1.map (g.hom.trans.app m) ◁ cellApp k A e.inv (Y'.1.obj m) := rfl

/-- The component of a comparison of tensors of composites. -/
theorem cellApp_tensorator_inv (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    cellApp k A (tensorator (tensorAssociator k A).tensor f f' g g').inv m =
      (hcompComp g.hom.trans g'.hom.trans f.hom.trans f'.hom.trans).hom.as.app m := rfl

/-- The component of a comparison of composites of tensors. -/
theorem cellApp_tensorator_hom (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    cellApp k A (tensorator (tensorAssociator k A).tensor f f' g g').hom m =
      (cellIso k A ((tensorAssociator k A).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')) m).inv := rfl

/-- The component of a comparison of tensors of identities. -/
theorem cellApp_tensorIdIso (X Y : LinearModuleEnd k A) (m : M) :
    cellApp k A ((tensorAssociator k A).tensorIdIso X Y).hom m =
      (ρ_ (X.1.map (𝟙 (Y.1.obj m)))).hom ≫ (X.1.mapId (Y.1.obj m)).hom :=
  hcompId_hom_app Y.1.toPseudofunctor X.1.toPseudofunctor m

/-- The component of the composition constraint. -/
theorem cellApp_mapComp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    cellApp k A ((tensorAssociator k A).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom m =
      (X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m)).hom ▷
          (f.hom.trans.app (Y''.1.obj m) ≫ f'.hom.trans.app (Y''.1.obj m)) ≫ (α_ _ _ _).hom ≫
        X.1.map (g.hom.trans.app m) ◁ ((α_ _ _ _).inv ≫
          (f.hom.trans.naturality (g'.hom.trans.app m)).hom ▷ f'.hom.trans.app (Y''.1.obj m) ≫
            (α_ _ _ _).hom) ≫ (α_ _ _ _).inv :=
  hcompComp_hom_app g.hom.trans g'.hom.trans f.hom.trans f'.hom.trans m

/-- The component of the tensor of two squares. -/
theorem cellApp_tensorNat {a b a' b' c d c' d' : LinearModuleEnd k A} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') (m : M) :
    (hcompComp v.hom.trans y'.hom.trans u.hom.trans x'.hom.trans).hom.as.app m ≫
        cellApp k A ((tensorAssociator k A).tensorNat σ τ).hom m =
      (hcompHom₂ τ.hom.hom.1 σ.hom.hom.1).as.app m ≫
        (hcompComp y.hom.trans v'.hom.trans x.hom.trans u'.hom.trans).hom.as.app m :=
  congrArg (fun θ => cellApp k A θ m)
    (Iso.hom_inv_id_assoc ((tensor k A).mapComp (u ×ₘ v) (x' ×ₘ y'))
      (((tensorAssociator k A).tensorHomIso σ τ).hom ≫
        ((tensor k A).mapComp (x ×ₘ y) (u' ×ₘ v')).hom))

/-- The component of the naturality of associativity is the opposite square. -/
theorem cellApp_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (m : M) :
    cellApp k A ((tensorAssociator k A).assocNat f g h).hom m =
      (oppSquare (assocTransNatApp h.hom.trans g.hom.trans f.hom.trans m)).hom :=
  assocInvNatComposite_app h.hom g.hom f.hom m

/-- The opposite of the naturality of associativity is a unit square along the inverse
rebracketing. -/
theorem cellApp_assocNat (u : X ⟶ X') (v : Y ⟶ Y') (x : Z ⟶ Z') (m : M) :
    IsUnitSquare (cellApp k A ((tensorAssociator k A).assocNat u v x).hom m)
      ((α_ _ _ _).inv ≫ (X.1.mapComp (Y.1.map (x.hom.trans.app m))
          (v.hom.trans.app (Z'.1.obj m))).inv ▷ u.hom.trans.app (Y'.1.obj (Z'.1.obj m)))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) := by
  exact (IsUnitSquare.mk _).of_eq
    ((cellApp_assocNat_hom k A u v x m).trans (oppSquare_unitors (Q := M) _ _)) rfl

/-- The opposite square of a trivialised square is trivialised. -/
theorem isTriv_oppSquare {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o : Q} {P R : o ⟶ o}
    (n : P ≫ 𝟙 o ≅ 𝟙 o ≫ R) {eP : P ≅ 𝟙 o} {eR : R ≅ 𝟙 o}
    (h : IsTriv n.hom (trivComp eP (Iso.refl _)) (trivComp (Iso.refl _) eR)) :
    IsTriv (oppSquare n).hom (trivComp eR (Iso.refl _)) (trivComp (Iso.refl _) eP) :=
  IsTriv.rightUnitor_hom.comp (IsTriv.leftUnitor_inv.comp
    (h.inv.comp (IsTriv.rightUnitor_hom.comp IsTriv.leftUnitor_inv)))

end FarTopology.Fusion.OppEnd

end
