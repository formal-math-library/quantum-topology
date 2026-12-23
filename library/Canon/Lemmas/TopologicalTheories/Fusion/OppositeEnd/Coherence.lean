import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.TwoUnitors

/-!
# Coherence of the opposite tensor product

Every 2-morphism in the associahedron and in the two axioms on units respects the isomorphisms of
components with identities.

* `FarTopology.Fusion.OppEnd.pentagonator_associahedron`,
  `FarTopology.Fusion.OppEnd.unitPrism₂`, `FarTopology.Fusion.OppEnd.unitPrism₃`.
* `FarTopology.Fusion.OppEnd.monoidal`: the monoidal bicategory.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso cellApp_comp cellApp_id cellApp_whiskerLeft
  cellApp_whiskerRight cellApp_associator_hom cellApp_associator_inv cellApp_leftUnitor_hom
  cellApp_leftUnitor_inv cellApp_inv cellIso_hom)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The component of the pentagonator compares the trivialisations of its two sides. -/
theorem pentagonator_cellApp (E F G H : LinearModuleEnd k A) (m : M) :
    cellApp k A ((pentagonator k A).app E F G H).hom m =
      (trivComp
          (trivComp (trivMap ((tensorAssociator k A).tensorObj
              ((tensorAssociator k A).tensorObj E F) G).1.toPseudofunctor
            (Iso.refl (𝟙 (H.1.obj m))))
            (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))))
          (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))))
            (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m))))))
              (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))))) ≪≫
        (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))))
          (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))))).symm).hom :=
  pentagonIso_cellApp k A E F G H m

/-- The component of `λ` compares the trivialisations of its two sides. -/
theorem twoUnitors_lambda_cellApp (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((twoUnitors k A).lambda E F).hom m =
      (trivComp (trivMap (E.1.comp (ModuleTwoFunctor.id A)).toPseudofunctor
            (Iso.refl (𝟙 (F.1.obj m)))) (Iso.refl (𝟙 (E.1.obj (F.1.obj m)))) ≪≫
        (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj m))))
          (Iso.refl (𝟙 (E.1.obj (F.1.obj m))))).symm).hom :=
  lambdaIso_cellApp k A E F m

/-- The component of `μ` compares the trivialisations of its two sides. -/
theorem twoUnitors_mu_cellApp (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((twoUnitors k A).mu E F).hom m =
      (trivComp (trivMap ((ModuleTwoFunctor.id A).comp E.1).toPseudofunctor
            (Iso.refl (𝟙 (F.1.obj m)))) (Iso.refl (𝟙 (E.1.obj (F.1.obj m)))) ≪≫
        (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj m))))
          (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj m))))
            (Iso.refl (𝟙 (E.1.obj (F.1.obj m)))))).symm).hom :=
  muIso_cellApp k A E F m

/-- The component of `ρ` compares the trivialisations of its two sides. -/
theorem twoUnitors_rho_cellApp (E F : LinearModuleEnd k A) (m : M) :
    cellApp k A ((twoUnitors k A).rho E F).hom m =
      (Iso.refl (𝟙 (E.1.obj (F.1.obj m))) ≪≫
        (trivComp (Iso.refl (𝟙 (E.1.obj (F.1.obj m))))
          (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj m))))
            (Iso.refl (𝟙 (E.1.obj (F.1.obj m)))))).symm).hom :=
  rhoIso_cellApp k A E F m

set_option backward.isDefEq.respectTransparency false in
-- The components have large types, which unification unfolds at each of some two hundred steps.
set_option maxHeartbeats 1000000 in
/-- The associahedron axiom. -/
theorem pentagonator_associahedron : (pentagonator k A).Associahedron := by
  intro E F G H K
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, TensorAssociator.tensorIso3,
    cellApp_comp, cellApp_id, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom,
    cellApp_associator_inv, cellApp_leftUnitor_hom,
    cellApp_tensorHomIso,
    cellApp_tensorIdIso, cellApp_tensorator_inv, Category.assoc, Category.id_comp, Category.comp_id]
  simp only [cellApp_tensorator_hom]
  simp only [cellApp_inv]
  let d₀ := K.1.obj m
  let c₀ := H.1.obj d₀
  let b₀ := G.1.obj c₀
  let a₀ := F.1.obj b₀
  let o := E.1.obj a₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := tensorAssociator k A
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp
      (trivComp (trivMap (S.tensorObj (S.tensorObj (S.tensorObj E F) G) H).1.toPseudofunctor (r d₀))
        (trivComp (trivMap (S.tensorObj (S.tensorObj E F) G).1.toPseudofunctor (r c₀)) (r o)))
      (trivComp
        (trivComp (trivMap (S.tensorObj (S.tensorObj E (S.tensorObj F G)) H).1.toPseudofunctor
          (r d₀)) (r o))
        (trivComp (trivMap (S.tensorObj E (S.tensorObj (S.tensorObj F G) H)).1.toPseudofunctor
          (r d₀)) (trivComp (trivMap E.1.toPseudofunctor (r a₀)) (r o)))))
    (trivComp (r o) (trivComp
      (trivComp (trivMap E.1.toPseudofunctor (r a₀)) (r o))
      (trivComp (trivMap E.1.toPseudofunctor
        (trivComp (trivMap F.1.toPseudofunctor (r b₀)) (r a₀))) (r o)))))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellIso_hom]
      | (with_reducible rw [cellApp_assocNat_hom])
        exact isTriv_oppSquare (Q := M) _ (isTriv_assocTransNatApp (Q := M) (P := M) (R := M) _ _)
      | (with_reducible rw [cellApp_mapComp])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [hcompComp_hom_app])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | with_reducible simp only [pentagonator_cellApp]
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.leftUnitor_inv (Q := M)
      | exact IsTriv.mapComp_hom (Q := M) (P := M) _
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | exact IsTriv.square (Q := M) (naturality_trivMap (Q := M) (P := M) _ _)
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := a₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := a₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := d₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := d₀) (eg := ?_) ?_

set_option backward.isDefEq.respectTransparency false in
/-- The axiom (SM2.i). -/
theorem unitPrism₂ : (twoUnitors k A).UnitPrism₂ (pentagonator k A) := by
  intro E F G
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.symm_inv, TwoUnitors.middleApp, TwoUnitors.leftApp,
    cellApp_comp, cellApp_id, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom,
    cellApp_associator_inv, cellApp_leftUnitor_hom, cellApp_leftUnitor_inv,
    cellApp_tensorHomIso,
    cellApp_tensorIdIso, cellApp_tensorHomIso_inv, cellApp_tensorator_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  simp only [cellApp_tensorator_hom]
  simp only [cellApp_inv]
  let g₀ := G.1.obj m
  let f₀ := F.1.obj g₀
  let o := E.1.obj f₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := tensorAssociator k A
  let I := (tensorUnit k A).unit
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap (S.tensorObj (S.tensorObj E I) F).1.toPseudofunctor
      (r g₀)) (r o)) (r o))
    (trivComp (trivMap E.1.toPseudofunctor
      (trivComp (trivMap (S.tensorObj I F).1.toPseudofunctor (r g₀)) (r f₀))) (r o)))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellIso_hom]
      | (with_reducible rw [cellApp_assocNat_hom])
        exact isTriv_oppSquare (Q := M) _ (isTriv_assocTransNatApp (Q := M) (P := M) (R := M) _ _)
      | (with_reducible rw [cellApp_mapComp])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [hcompComp_hom_app])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | with_reducible simp only [pentagonator_cellApp,
          twoUnitors_mu_cellApp, twoUnitors_lambda_cellApp]
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.leftUnitor_inv (Q := M)
      | exact IsTriv.mapComp_hom (Q := M) (P := M) _
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | exact IsTriv.square (Q := M) (naturality_trivMap (Q := M) (P := M) _ _)
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := g₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := g₀) (eg := ?_) ?_

set_option backward.isDefEq.respectTransparency false in
/-- The axiom (SM2.ii). -/
theorem unitPrism₃ : (twoUnitors k A).UnitPrism₃ (pentagonator k A) := by
  intro E F G
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.symm_inv, TwoUnitors.middleApp, TwoUnitors.rightApp,
    cellApp_comp, cellApp_id, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom,
    cellApp_associator_inv, cellApp_leftUnitor_hom, cellApp_leftUnitor_inv,
    cellApp_tensorHomIso,
    cellApp_tensorHomIso_inv, cellApp_tensorator_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  simp only [cellApp_tensorator_hom]
  simp only [cellApp_inv]
  let g₀ := G.1.obj m
  let f₀ := F.1.obj g₀
  let o := E.1.obj f₀
  let r : ∀ x : M, 𝟙 x ≅ 𝟙 x := fun x => Iso.refl (𝟙 x)
  let S := tensorAssociator k A
  let I := (tensorUnit k A).unit
  refine IsTriv.eq (eg := ?eg) (ef := trivComp
    (trivComp (trivComp (trivMap (S.tensorObj (S.tensorObj E F) I).1.toPseudofunctor
      (r g₀)) (r o)) (r o))
    (trivComp (trivMap E.1.toPseudofunctor
      (trivComp (trivMap (S.tensorObj F I).1.toPseudofunctor (r g₀)) (r f₀))) (r o)))
    ?h₁ ?h₂
  all_goals
    repeat' first
      | with_reducible apply IsTriv.whiskerLeft
      | with_reducible apply IsTriv.whiskerRight
      | with_reducible apply IsTriv.comp
      | with_reducible apply IsTriv.inv
      | with_reducible simp only [cellIso_hom]
      | (with_reducible rw [cellApp_assocNat_hom])
        exact isTriv_oppSquare (Q := M) _ (isTriv_assocTransNatApp (Q := M) (P := M) (R := M) _ _)
      | (with_reducible rw [cellApp_mapComp])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [hcompComp_hom_app])
        exact isTriv_hcompComp (Q := M) (P := M) _
          (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))
      | (with_reducible rw [cellApp_tensorIdIso])
        exact isTriv_hcompId (Q := M) (P := M) _ _
      | with_reducible simp only [pentagonator_cellApp,
          twoUnitors_mu_cellApp, twoUnitors_rho_cellApp]
      | exact IsTriv.id (Q := M)
      | exact IsTriv.associator_hom (Q := M)
      | exact IsTriv.associator_inv (Q := M)
      | exact IsTriv.leftUnitor_hom (Q := M)
      | exact IsTriv.rightUnitor_hom (Q := M)
      | exact IsTriv.leftUnitor_inv (Q := M)
      | exact IsTriv.mapComp_hom (Q := M) (P := M) _
      | exact IsTriv.mapId_hom (Q := M) (P := M) _
      | refine IsTriv.map₂ (Q := M) (P := M) _ (ey := ?_) ?_
      | exact IsTriv.of_iso (Q := M) _ _
      | exact IsTriv.square (Q := M) (naturality_trivMap (Q := M) (P := M) _ _)
      | refine IsTriv.whiskerRight (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := o) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := f₀) (eg := ?_) ?_
      | refine IsTriv.whiskerLeft (Q := M) (o := g₀) (eg := ?_) ?_
      | refine IsTriv.whiskerRight (Q := M) (o := g₀) (eg := ?_) ?_

/-- The opposite tensor product makes the linear module endofunctors of a module 2-category a
monoidal bicategory: `F ⊗ G` is `G` followed by `F`. -/
def monoidal : MonoidalBicategory (LinearModuleEnd k A) where
  toTensorAssociator := tensorAssociator k A
  pentagonator := pentagonator k A
  associahedron := pentagonator_associahedron k A
  tensorUnit := tensorUnit k A
  twoUnitors := twoUnitors k A
  unitPrism₂ := unitPrism₂ k A
  unitPrism₃ := unitPrism₃ k A

end FarTopology.Fusion.OppEnd

end
