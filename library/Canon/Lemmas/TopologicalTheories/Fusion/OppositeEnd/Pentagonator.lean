import Canon.HigherFusion.FusionTwo.EndModifications
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Cells
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.InverseIso
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Rebracket

/-!
# The pentagonator of the opposite tensor product

The two sides of the pentagon of `(F, G) ↦ G.comp F` are inverse to the two sides of the pentagon
of composition.

* `FarTopology.Fusion.OppEnd.pentagonIso`: the component of the pentagonator.
* `FarTopology.Fusion.OppEnd.pentagonator`: the pentagonator.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The associativity transformation of composition followed by that of the opposite product. -/
abbrev assocCancel (X Y Z : LinearModuleEnd k A) :
    𝟙 _ ≅ (HigherFusion.LinearModuleEnd.tensorAssociator k A).assocApp X Y Z ≫
      (tensorAssociator k A).assocApp Z Y X :=
  InducedBicategory.isoMk (ModuleTwoFunctor.assocUnitIso X.1 Y.1 Z.1)

/-- The associativity transformation of the opposite product followed by that of composition. -/
abbrev assocCancel' (X Y Z : LinearModuleEnd k A) :
    𝟙 _ ≅ (tensorAssociator k A).assocApp Z Y X ≫
      (HigherFusion.LinearModuleEnd.tensorAssociator k A).assocApp X Y Z :=
  InducedBicategory.isoMk (ModuleTwoFunctor.assocCounitIso X.1 Y.1 Z.1).symm

/-- The cancellation of the long side of the pentagon. -/
def pentagonCancel (E F G H : LinearModuleEnd k A) :=
  let S := HigherFusion.LinearModuleEnd.tensorAssociator k A
  let T := tensorAssociator k A
  cancelComp
      ((S.tensorIdIso _ E).symm ≪≫ S.tensorHomIso (assocCancel k A H G F) (λ_ (𝟙 E)).symm ≪≫
        (tensorator S.tensor (S.assocApp H G F) (T.assocApp F G H) (𝟙 E) (𝟙 E)).symm)
      (cancelComp (assocCancel k A H (S.tensorObj G F) E)
        ((S.tensorIdIso H _).symm ≪≫ S.tensorHomIso (λ_ (𝟙 H)).symm (assocCancel k A G F E) ≪≫
          (tensorator S.tensor (𝟙 H) (𝟙 H) (S.assocApp G F E) (T.assocApp E F G)).symm)) ≪≫
    whiskerLeftIso _ (α_ _ _ _)

/-- The component of the pentagonator. -/
def pentagonIso (E F G H : LinearModuleEnd k A) :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).assocApp E F G) (𝟙 H) ≫
        (tensorAssociator k A).assocApp E ((tensorAssociator k A).tensorObj F G) H ≫
          (tensorAssociator k A).tensorHom (𝟙 E) ((tensorAssociator k A).assocApp F G H) ≅
      (tensorAssociator k A).assocApp ((tensorAssociator k A).tensorObj E F) G H ≫
        (tensorAssociator k A).assocApp E F ((tensorAssociator k A).tensorObj G H) :=
  inverseIso (HigherFusion.LinearModuleEnd.pentagonApp k A H G F E)
    (cancelComp (assocCancel' k A H G ((tensorAssociator k A).tensorObj E F))
      (assocCancel' k A ((tensorAssociator k A).tensorObj G H) F E))
    (pentagonCancel k A E F G H)

/-- The cancellation of a horizontal composite respects trivialisations. -/
theorem isTriv_hcompCancel {P Q : Type u₂} [Bicategory.{w₂, v₂} P] [Bicategory.{w₂, v₂} Q]
    (G : P ⥤ᵖ Q) {p : P} {x x' : p ⟶ p} {z z' q : G.obj p ⟶ G.obj p}
    {ex : x ≅ 𝟙 p} {ex' : x' ≅ 𝟙 p} {ez : z ≅ 𝟙 _} {ez' : z' ≅ 𝟙 _} {eq : q ≅ 𝟙 _}
    {ι : G.map (𝟙 p) ≫ 𝟙 (G.obj p) ≅ 𝟙 _} {u : 𝟙 p ⟶ x ≫ x'} {v : 𝟙 (G.obj p) ⟶ z ≫ z'}
    {N : G.map x' ≫ z ⟶ z ≫ q}
    (hι : IsTriv ι.hom (trivComp (trivMap G (Iso.refl (𝟙 p))) (Iso.refl _)) (Iso.refl _))
    (hu : IsTriv u (Iso.refl _) (trivComp ex ex')) (hv : IsTriv v (Iso.refl _) (trivComp ez ez'))
    (hN : IsTriv N (trivComp (trivMap G ex') ez) (trivComp ez eq)) :
    IsTriv (ι.inv ≫ (G.map₂ u ▷ 𝟙 (G.obj p) ≫ G.map (x ≫ x') ◁ v) ≫
        ((G.mapComp x x').hom ▷ (z ≫ z') ≫ (α_ _ _ _).hom ≫
          G.map x ◁ ((α_ _ _ _).inv ≫ N ▷ z' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv))
      (Iso.refl _) (trivComp (trivComp (trivMap G ex) ez) (trivComp eq ez')) :=
  hι.inv.comp (((IsTriv.map₂ G hu).whiskerRight.comp hv.whiskerLeft).comp
    (isTriv_hcompComp G hN))

/-- The comparison of tensors of identities respects trivialisations. -/
theorem isTriv_tensorIdIso (X Y : LinearModuleEnd k A) (m : M) :
    IsTriv (cellIso k A ((HigherFusion.LinearModuleEnd.tensorAssociator k A).tensorIdIso X Y) m).hom
      (trivComp (trivMap Y.1.toPseudofunctor (Iso.refl (𝟙 (X.1.obj m))))
        (Iso.refl (𝟙 (Y.1.obj (X.1.obj m)))))
      (Iso.refl (𝟙 (Y.1.obj (X.1.obj m)))) := by
  rw [HigherFusion.LinearModuleEnd.cellIso_hom, HigherFusion.LinearModuleEnd.cellApp_tensorIdIso]
  exact isTriv_hcompId (P := M) (Q := M) _ _

set_option backward.isDefEq.respectTransparency false in
/-- The component of the pentagonator compares the trivialisations of its two sides. -/
theorem pentagonIso_cellApp (E F G H : LinearModuleEnd k A) (m : M) :
    let T := tensorAssociator k A
    let o := E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))
    cellApp k A (pentagonIso k A E F G H).hom m =
      (trivComp
          (trivComp (trivMap (T.tensorObj (T.tensorObj E F) G).1.toPseudofunctor
            (Iso.refl (𝟙 (H.1.obj m)))) (Iso.refl (𝟙 o)))
          (trivComp (Iso.refl (𝟙 o))
            (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m))))))
              (Iso.refl (𝟙 o)))) ≪≫
        (trivComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))).symm).hom := by
  intro T o
  refine IsTriv.eq ?_ (IsTriv.of_iso _ _)
  refine isTriv_inverseIso (Q := M)
    (P := cellIso k A (HigherFusion.LinearModuleEnd.pentagonApp k A H G F E) m)
    (κ := cellIso k A (cancelComp (assocCancel' k A H G (T.tensorObj E F))
      (assocCancel' k A (T.tensorObj G H) F E)) m)
    (δ := cellIso k A (pentagonCancel k A E F G H) m)
    (ex := trivComp
      (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m))))))
        (Iso.refl (𝟙 o)))
      (trivComp (Iso.refl (𝟙 o))
        (trivComp (trivMap ((G.1.comp F.1).comp E.1).toPseudofunctor
          (Iso.refl (𝟙 (H.1.obj m)))) (Iso.refl (𝟙 o)))))
    (ex' := trivComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))) ?_ ?_ ?_
  · rw [HigherFusion.LinearModuleEnd.cellIso_hom]
    erw [HigherFusion.LinearModuleEnd.pentagonator_cellApp k A H G F E m]
    exact IsTriv.of_iso _ _
  · exact isTriv_cancelComp (Q := M)
      (δ := cellIso k A (assocCancel' k A H G (T.tensorObj E F)) m)
      (δ' := cellIso k A (assocCancel' k A (T.tensorObj G H) F E) m)
      (IsTriv.leftUnitor_inv (Q := M) (f := 𝟙 o) (ef := Iso.refl _))
      (IsTriv.leftUnitor_inv (Q := M) (f := 𝟙 o) (ef := Iso.refl _))
  · let S := HigherFusion.LinearModuleEnd.tensorAssociator k A
    let δ₁ := (S.tensorIdIso _ E).symm ≪≫
      S.tensorHomIso (assocCancel k A H G F) (λ_ (𝟙 E)).symm ≪≫
        (tensorator S.tensor (S.assocApp H G F) (T.assocApp F G H) (𝟙 E) (𝟙 E)).symm
    let δ₂ := assocCancel k A H (S.tensorObj G F) E
    let δ₃ := (S.tensorIdIso H _).symm ≪≫
      S.tensorHomIso (λ_ (𝟙 H)).symm (assocCancel k A G F E) ≪≫
        (tensorator S.tensor (𝟙 H) (𝟙 H) (S.assocApp G F E) (T.assocApp E F G)).symm
    refine (isTriv_cancelComp (Q := M) (δ := cellIso k A δ₁ m)
      (δ' := cancelComp (cellIso k A δ₂ m) (cellIso k A δ₃ m)) ?_
      (isTriv_cancelComp (Q := M) (δ := cellIso k A δ₂ m) (δ' := cellIso k A δ₃ m)
        (IsTriv.leftUnitor_inv (Q := M) (f := 𝟙 o) (ef := Iso.refl _)) ?_)).comp
      (IsTriv.associator_hom (Q := M)).whiskerLeft
    · simp only [δ₁, S, T, HigherFusion.LinearModuleEnd.cellIso_hom, Iso.trans_hom, Iso.symm_hom,
        HigherFusion.LinearModuleEnd.cellApp_comp,
        HigherFusion.LinearModuleEnd.cellApp_tensorHomIso,
        HigherFusion.LinearModuleEnd.cellApp_tensorator_inv, hcompComp_hom_app]
      refine isTriv_hcompCancel (P := M) (Q := M) E.1.toPseudofunctor
        (p := F.1.obj (G.1.obj (H.1.obj m)))
        (ι := cellIso k A (S.tensorIdIso (S.tensorObj (S.tensorObj H G) F) E) m)
        (ex := Iso.refl _) (ex' := Iso.refl _) (ez := Iso.refl _) (ez' := Iso.refl _)
        (eq := trivMap E.1.toPseudofunctor (Iso.refl _))
        ?_ IsTriv.leftUnitor_inv IsTriv.leftUnitor_inv
        (IsTriv.square (naturality_trivMap (Q := M) (P := M) (𝟙 E.1 : E.1 ⟶ E.1).trans
          (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m)))))))
      exact isTriv_tensorIdIso k A _ _ m
    · simp only [δ₃, S, T, HigherFusion.LinearModuleEnd.cellIso_hom, Iso.trans_hom, Iso.symm_hom,
        HigherFusion.LinearModuleEnd.cellApp_comp,
        HigherFusion.LinearModuleEnd.cellApp_tensorHomIso,
        HigherFusion.LinearModuleEnd.cellApp_tensorator_inv, hcompComp_hom_app]
      refine isTriv_hcompCancel (P := M) (Q := M) ((G.1.comp F.1).comp E.1).toPseudofunctor
        (p := H.1.obj m)
        (ι := cellIso k A (S.tensorIdIso H (S.tensorObj (S.tensorObj G F) E)) m)
        (ex := Iso.refl _) (ex' := Iso.refl _) (ez := Iso.refl _) (ez' := Iso.refl _)
        (eq := trivMap (G.1.comp (F.1.comp E.1)).toPseudofunctor (Iso.refl _))
        ?_ IsTriv.leftUnitor_inv IsTriv.leftUnitor_inv
        (IsTriv.square (naturality_trivMap (Q := M) (P := M)
          (assocTransformation G.1 F.1 E.1 : (G.1.comp F.1).comp E.1 ⟶ G.1.comp
              (F.1.comp E.1)).trans
          (Iso.refl (𝟙 (H.1.obj m)))))
      exact isTriv_tensorIdIso k A _ _ m

/-- The isomorphism of the pentagon is natural in the four 2-functors. -/
theorem pentagonIso_natural {E F G H E' F' G' H' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F')
    (h : G ⟶ G') (q : H ⟶ H') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom
      ((tensorAssociator k A).tensorHom f g) h) q ◁
        (pentagonIso k A E' F' G' H').hom ≫
        ((tensorAssociator k A).pentagonTargetNat f g h q).hom =
      ((tensorAssociator k A).pentagonSourceNat f g h q).hom ≫
        (pentagonIso k A E F G H).hom ▷
          (tensorAssociator k A).tensorHom f ((tensorAssociator k A).tensorHom g
            ((tensorAssociator k A).tensorHom h q)) := by
  let S := tensorAssociator k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  have hA := fun {a b c a' b' c' : LinearModuleEnd k A} (u : a ⟶ a') (v : b ⟶ b')
      (x : c ⟶ c') (n : M) => cellApp_assocNat k A u v x n
  let X := (S.tensorObj (S.tensorObj E F) G).1
  let X' := (S.tensorObj (S.tensorObj E' F') G').1
  let o := H.1.obj m
  let o' := H'.1.obj m
  have h₁ := cellApp_tensorNat k A (S.assocNat f g h) (idNat q) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hL := isUnitSquare_tensor_left (S.tensorHom (S.tensorHom f g) h).hom.trans
    (IsUnitSquare.refl (E.1.map (F.1.map (G.1.map (q.hom.trans.app m))))) (hA f g h o')
    (n := cellApp k A (S.tensorNat (S.assocNat f g h) (idNat q)).hom m) h₁
  have h₃ := cellApp_tensorNat k A (idNat f) (S.assocNat g h q) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hR := isUnitSquare_tensor_right f.hom.trans (hA g h q m)
    (n := cellApp k A (S.tensorNat (idNat f) (S.assocNat g h q)).hom m) h₃
  have ho : ∀ {p : M} (K : M ⥤ᵖ M), (K.map₂Iso (Iso.refl (𝟙 p)) ≪≫ K.mapId p) = K.mapId p :=
    fun K => Iso.ext (by
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
        Category.id_comp])
  have hL' := hL.congr rfl
    (e₁ := whiskerRightIso (X.map₂Iso (Iso.refl (𝟙 o)) ≪≫ X.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (X'.map₂Iso (Iso.refl (𝟙 o')) ≪≫ X'.mapId o') _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (by rw [ho]; rfl) (by rw [ho]; rfl)
  let r := F.1.obj (G.1.obj o)
  let r' := F'.1.obj (G'.1.obj o')
  have hR' := hR.congr rfl
    (e₁ := whiskerRightIso (E.1.map₂Iso (Iso.refl (𝟙 r)) ≪≫ E.1.mapId r) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (E'.1.map₂Iso (Iso.refl (𝟙 r')) ≪≫ E'.1.mapId r') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [Iso.trans_refl]; rfl) (by rw [Iso.trans_refl]; rfl)
  have hS := IsUnitSquare.paste (n := cellIso k A (S.tensorNat (S.assocNat f g h) (idNat q)) m) hL'
    (n₂ := cellIso k A (pasteNat (S.assocNat f (S.tensorHom g h) q)
      (S.tensorNat (idNat f) (S.assocNat g h q))) m)
    (IsUnitSquare.paste (n := cellIso k A (S.assocNat f (S.tensorHom g h) q) m)
      (hA f (S.tensorHom g h) q m)
      (n₂ := cellIso k A (S.tensorNat (idNat f) (S.assocNat g h q)) m) hR')
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat (S.tensorHom f g) h q) m)
    (hA (S.tensorHom f g) h q m)
    (n₂ := cellIso k A (S.assocNat f g (S.tensorHom h q)) m) (hA f g (S.tensorHom h q) m)
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _) (pentagonIso_cellApp k A E' F' G' H' m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _) (pentagonIso_cellApp k A E F G H m)).symm)
  refine IsUnitSquare.natural (hS.congr (κ₁ := _) ?_ rfl rfl) hT
  exact (pentagon_rebracket_inv F.1.toPseudofunctor E.1.toPseudofunctor
    (G.1.map (q.hom.trans.app m)) (h.hom.trans.app o') (g.hom.trans.app (G'.1.obj o'))
    (f.hom.trans.app r'))

/-- The pentagonator of the opposite tensor product. -/
def pentagonator : Pentagonator (tensorAssociator k A) where
  app := pentagonIso k A
  naturality := pentagonIso_natural k A

end FarTopology.Fusion.OppEnd

end
