import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Pentagonator
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Units

/-!
# The 2-unitors of the opposite tensor product

Each triangle of `(F, G) ↦ G.comp F` is a triangle of composition moved across an associativity
transformation.

* `FarTopology.Fusion.OppEnd.lambdaIso`, `FarTopology.Fusion.OppEnd.muIso`,
  `FarTopology.Fusion.OppEnd.rhoIso`: the three components.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

section Transpose

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c : Q}

/-- An isomorphism moved across an equivalence. -/
def transposeIso {x : b ⟶ c} {y : a ⟶ c} {f : a ⟶ b} {g : b ⟶ a} (P : y ≅ f ≫ x)
    (κ : 𝟙 b ≅ g ≫ f) : x ≅ g ≫ y :=
  (λ_ x).symm ≪≫ whiskerRightIso κ x ≪≫ α_ g f x ≪≫ whiskerLeftIso g P.symm

/-- An isomorphism moved across an equivalence respects trivialisations. -/
theorem isTriv_transposeIso {o : Q} {x y f g : o ⟶ o} {ex : x ≅ 𝟙 o} {ey : y ≅ 𝟙 o}
    {ef : f ≅ 𝟙 o} {eg : g ≅ 𝟙 o} {P : y ≅ f ≫ x} {κ : 𝟙 o ≅ g ≫ f}
    (hP : IsTriv P.hom ey (trivComp ef ex)) (hκ : IsTriv κ.hom (Iso.refl _) (trivComp eg ef)) :
    IsTriv (transposeIso P κ).hom ex (trivComp eg ey) :=
  IsTriv.leftUnitor_inv.comp
    (hκ.whiskerRight.comp (IsTriv.associator_hom.comp hP.inv.whiskerLeft))

end Transpose

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso unit)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The component of `λ`. -/
def lambdaIso (E F : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj
      (tensorUnit k A).unit E) F) ⟶ (tensorAssociator k A).tensorObj E F) _
      ((tensorAssociator k A).tensorHom ((tensorUnit k A).lApp E) (𝟙 F))
      ((tensorAssociator k A).assocApp (tensorUnit k A).unit E F ≫
        (tensorUnit k A).lApp ((tensorAssociator k A).tensorObj E F)) :=
  transposeIso (HigherFusion.LinearModuleEnd.rhoApp k A F E) (assocCancel' k A F E (unit k A))

/-- The component of `μ`. -/
def muIso (E F : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj E
      (tensorUnit k A).unit) F) ⟶ (tensorAssociator k A).tensorObj E F) _
      ((tensorAssociator k A).tensorHom ((tensorUnit k A).rApp E) (𝟙 F))
      ((tensorAssociator k A).assocApp E (tensorUnit k A).unit F ≫
        (tensorAssociator k A).tensorHom (𝟙 E) ((tensorUnit k A).lApp F)) :=
  transposeIso (HigherFusion.LinearModuleEnd.muApp k A F E) (assocCancel' k A F (unit k A) E)

/-- The component of `ρ`. -/
def rhoIso (E F : LinearModuleEnd k A) :
    @Iso (((tensorAssociator k A).tensorObj ((tensorAssociator k A).tensorObj E F)
      (tensorUnit k A).unit) ⟶ (tensorAssociator k A).tensorObj E F) _
      ((tensorUnit k A).rApp ((tensorAssociator k A).tensorObj E F))
      ((tensorAssociator k A).assocApp E F (tensorUnit k A).unit ≫
        (tensorAssociator k A).tensorHom (𝟙 E) ((tensorUnit k A).rApp F)) :=
  transposeIso (HigherFusion.LinearModuleEnd.lambdaApp k A F E) (assocCancel' k A (unit k A) F E)

set_option backward.isDefEq.respectTransparency false in
/-- The component of `λ` compares the trivialisations of its two sides. -/
theorem lambdaIso_cellApp (E F : LinearModuleEnd k A) (m : M) :
    let o := E.1.obj (F.1.obj m)
    cellApp k A (lambdaIso k A E F).hom m =
      (trivComp (trivMap (E.1.comp (ModuleTwoFunctor.id A)).toPseudofunctor
            (Iso.refl (𝟙 (F.1.obj m)))) (Iso.refl (𝟙 o)) ≪≫
        (trivComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))).symm).hom := by
  intro o
  refine IsTriv.eq ?_ (IsTriv.of_iso _ _)
  refine isTriv_transposeIso (Q := M)
    (P := cellIso k A (HigherFusion.LinearModuleEnd.rhoApp k A F E) m)
    (κ := cellIso k A (assocCancel' k A F E (unit k A)) m) (ef := Iso.refl (𝟙 o)) ?_
    (IsTriv.leftUnitor_inv (Q := M) (f := 𝟙 o) (ef := Iso.refl _))
  rw [HigherFusion.LinearModuleEnd.cellIso_hom]
  erw [HigherFusion.LinearModuleEnd.twoUnitors_rho_cellApp k A F E m]
  exact IsTriv.of_iso _ _

set_option backward.isDefEq.respectTransparency false in
/-- The component of `μ` compares the trivialisations of its two sides. -/
theorem muIso_cellApp (E F : LinearModuleEnd k A) (m : M) :
    let o := E.1.obj (F.1.obj m)
    cellApp k A (muIso k A E F).hom m =
      (trivComp (trivMap ((ModuleTwoFunctor.id A).comp E.1).toPseudofunctor
            (Iso.refl (𝟙 (F.1.obj m)))) (Iso.refl (𝟙 o)) ≪≫
        (trivComp (Iso.refl (𝟙 o))
          (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj m))))
            (Iso.refl (𝟙 o)))).symm).hom := by
  intro o
  refine IsTriv.eq ?_ (IsTriv.of_iso _ _)
  refine isTriv_transposeIso (Q := M)
    (P := cellIso k A (HigherFusion.LinearModuleEnd.muApp k A F E) m)
    (κ := cellIso k A (assocCancel' k A F (unit k A) E) m) (ef := Iso.refl (𝟙 o)) ?_
    (IsTriv.leftUnitor_inv (Q := M) (f := 𝟙 o) (ef := Iso.refl _))
  rw [HigherFusion.LinearModuleEnd.cellIso_hom]
  erw [HigherFusion.LinearModuleEnd.twoUnitors_mu_cellApp k A F E m]
  exact IsTriv.of_iso _ _

set_option backward.isDefEq.respectTransparency false in
/-- The component of `ρ` compares the trivialisations of its two sides. -/
theorem rhoIso_cellApp (E F : LinearModuleEnd k A) (m : M) :
    let o := E.1.obj (F.1.obj m)
    cellApp k A (rhoIso k A E F).hom m =
      (Iso.refl (𝟙 o) ≪≫
        (trivComp (Iso.refl (𝟙 o))
          (trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj m))))
            (Iso.refl (𝟙 o)))).symm).hom := by
  intro o
  refine IsTriv.eq ?_ (IsTriv.of_iso _ _)
  refine isTriv_transposeIso (Q := M)
    (P := cellIso k A (HigherFusion.LinearModuleEnd.lambdaApp k A F E) m)
    (κ := cellIso k A (assocCancel' k A (unit k A) F E) m) (ef := Iso.refl (𝟙 o)) ?_
    (IsTriv.leftUnitor_inv (Q := M) (f := 𝟙 o) (ef := Iso.refl _))
  rw [HigherFusion.LinearModuleEnd.cellIso_hom]
  erw [HigherFusion.LinearModuleEnd.twoUnitors_lambda_cellApp k A F E m]
  exact IsTriv.of_iso _ _

/-- The naturality of the left unitor is, at each object, a unit square along the right unitor. -/
theorem cellApp_lNat {X Y : LinearModuleEnd k A} (u : X ⟶ Y) (n : M) :
    IsUnitSquare (cellApp k A ((tensorUnit k A).lNat u).hom n)
      (ρ_ (u.hom.trans.app n)).hom (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
  (IsUnitSquare.mk_whiskerRight
    (u.hom.trans.app n ◁ 𝟙 (𝟙 _) ≫ (ρ_ (u.hom.trans.app n)).hom)).of_eq rfl
    (by rw [whiskerLeft_id, Category.id_comp])

/-- The naturality of the right unitor is, at each object, a unit square along the unit
constraint. -/
theorem cellApp_rNat {X Y : LinearModuleEnd k A} (u : X ⟶ Y) (n : M) :
    IsUnitSquare (cellApp k A ((tensorUnit k A).rNat u).hom n)
      ((X.1.mapId n).hom ▷ u.hom.trans.app n ≫ (λ_ _).hom) (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
  (IsUnitSquare.mk_whiskerRight ((X.1.mapId n).hom ▷ u.hom.trans.app n ≫ (λ_ _).hom)).of_eq
    rfl rfl

/-- The isomorphism of the left triangle is natural in the two 2-functors. -/
theorem lambdaIso_natural {E F E' F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom (𝟙
      (tensorUnit k A).unit) f) g ◁
        (lambdaIso k A E' F').hom ≫
        (pasteNat ((tensorAssociator k A).assocNat (𝟙 (tensorUnit k A).unit) f g)
          ((tensorUnit k A).lNat ((tensorAssociator k A).tensorHom f g))).hom =
      ((tensorAssociator k A).tensorNat ((tensorUnit k A).lNat f) (idNat g)).hom ≫
        (lambdaIso k A E F).hom ▷ (tensorAssociator k A).tensorHom f g := by
  let S := tensorAssociator k A
  let U := tensorUnit k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  let o := F.1.obj m
  let o' := F'.1.obj m
  let X := E.1.comp (ModuleTwoFunctor.id A)
  let X' := E'.1.comp (ModuleTwoFunctor.id A)
  have h₁ := cellApp_tensorNat k A (U.lNat f) (idNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hL := isUnitSquare_tensor_left (S.tensorHom (𝟙 U.unit) f).hom.trans
    (IsUnitSquare.refl (E.1.map (g.hom.trans.app m))) (cellApp_lNat k A f o')
    (n := cellApp k A (S.tensorNat (U.lNat f) (idNat g)).hom m) h₁
  have ho : ∀ {p : M} (K : M ⥤ᵖ M), (K.map₂Iso (Iso.refl (𝟙 p)) ≪≫ K.mapId p) = K.mapId p :=
    fun K => Iso.ext (by
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
        Category.id_comp])
  have hL' := hL.congr rfl
    (e₁ := whiskerRightIso (X.map₂Iso (Iso.refl (𝟙 o)) ≪≫ X.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (X'.map₂Iso (Iso.refl (𝟙 o')) ≪≫ X'.mapId o') _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (by rw [ho]; rfl) (by rw [ho]; rfl)
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat (𝟙 U.unit) f g) m)
    (cellApp_assocNat k A (𝟙 U.unit) f g m)
    (n₂ := cellIso k A (U.lNat (S.tensorHom f g)) m) (cellApp_lNat k A (S.tensorHom f g) m)
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _) (lambdaIso_cellApp k A E' F' m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _) (lambdaIso_cellApp k A E F m)).symm)
  refine IsUnitSquare.natural (hL'.congr (κ₁ := _) ?_ rfl rfl) hT
  exact left_rebracket_inv (E.1.map (g.hom.trans.app m)) (f.hom.trans.app o')

/-- The isomorphism of the middle triangle is natural in the two 2-functors. -/
theorem muIso_natural {E F E' F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom f (𝟙
      (tensorUnit k A).unit)) g ◁
        (muIso k A E' F').hom ≫
        (pasteNat ((tensorAssociator k A).assocNat f (𝟙 (tensorUnit k A).unit) g)
          ((tensorAssociator k A).tensorNat (idNat f) ((tensorUnit k A).lNat g))).hom =
      ((tensorAssociator k A).tensorNat ((tensorUnit k A).rNat f) (idNat g)).hom ≫
        (muIso k A E F).hom ▷ (tensorAssociator k A).tensorHom f g := by
  let S := tensorAssociator k A
  let U := tensorUnit k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  let o := F.1.obj m
  let o' := F'.1.obj m
  let X := (ModuleTwoFunctor.id A).comp E.1
  let X' := (ModuleTwoFunctor.id A).comp E'.1
  have h₁ := cellApp_tensorNat k A (U.rNat f) (idNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hL := isUnitSquare_tensor_left (S.tensorHom f (𝟙 U.unit)).hom.trans
    (IsUnitSquare.refl (E.1.map (g.hom.trans.app m))) (cellApp_rNat k A f o')
    (n := cellApp k A (S.tensorNat (U.rNat f) (idNat g)).hom m) h₁
  have h₃ := cellApp_tensorNat k A (idNat f) (U.lNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hR := isUnitSquare_tensor_right f.hom.trans (cellApp_lNat k A g m)
    (n := cellApp k A (S.tensorNat (idNat f) (U.lNat g)).hom m) h₃
  have ho : ∀ {p : M} (K : M ⥤ᵖ M), (K.map₂Iso (Iso.refl (𝟙 p)) ≪≫ K.mapId p) = K.mapId p :=
    fun K => Iso.ext (by
      simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.refl_hom, PrelaxFunctor.map₂_id,
        Category.id_comp])
  have hL' := hL.congr rfl
    (e₁ := whiskerRightIso (X.map₂Iso (Iso.refl (𝟙 o)) ≪≫ X.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (X'.map₂Iso (Iso.refl (𝟙 o')) ≪≫ X'.mapId o') _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (by rw [ho]; rfl) (by rw [ho]; rfl)
  have hR' := hR.congr rfl
    (e₁ := whiskerRightIso (E.1.map₂Iso (Iso.refl (𝟙 o)) ≪≫ E.1.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (E'.1.map₂Iso (Iso.refl (𝟙 o')) ≪≫ E'.1.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [Iso.trans_refl]; rfl) (by rw [Iso.trans_refl]; rfl)
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat f (𝟙 U.unit) g) m)
    (cellApp_assocNat k A f (𝟙 U.unit) g m)
    (n₂ := cellIso k A (S.tensorNat (idNat f) (U.lNat g)) m) hR'
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _) (muIso_cellApp k A E' F' m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _) (muIso_cellApp k A E F m)).symm)
  refine IsUnitSquare.natural (hL'.congr (κ₁ := _) ?_ rfl rfl) hT
  exact middle_rebracket_inv E.1.toPseudofunctor (g.hom.trans.app m) (f.hom.trans.app o')

/-- The isomorphism of the right triangle is natural in the two 2-functors. -/
theorem rhoIso_natural {E F E' F' : LinearModuleEnd k A} (f : E ⟶ E') (g : F ⟶ F') :
    (tensorAssociator k A).tensorHom ((tensorAssociator k A).tensorHom f g) (𝟙
      (tensorUnit k A).unit) ◁
        (rhoIso k A E' F').hom ≫
        (pasteNat ((tensorAssociator k A).assocNat f g (𝟙 (tensorUnit k A).unit))
          ((tensorAssociator k A).tensorNat (idNat f) ((tensorUnit k A).rNat g))).hom =
      ((tensorUnit k A).rNat ((tensorAssociator k A).tensorHom f g)).hom ≫
        (rhoIso k A E F).hom ▷ (tensorAssociator k A).tensorHom f g := by
  let S := tensorAssociator k A
  let U := tensorUnit k A
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  let o := F.1.obj m
  let o' := F'.1.obj m
  have h₃ := cellApp_tensorNat k A (idNat f) (U.rNat g) m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hR := isUnitSquare_tensor_right f.hom.trans (cellApp_rNat k A g m)
    (n := cellApp k A (S.tensorNat (idNat f) (U.rNat g)).hom m) h₃
  have hR' := hR.congr rfl
    (e₁ := whiskerRightIso (E.1.map₂Iso (Iso.refl (𝟙 o)) ≪≫ E.1.mapId o) _ ≪≫ λ_ _ ≪≫ Iso.refl _)
    (e₁' := whiskerRightIso (E'.1.map₂Iso (Iso.refl (𝟙 o')) ≪≫ E'.1.mapId o') _ ≪≫ λ_ _ ≪≫
      Iso.refl _)
    (by rw [Iso.trans_refl]; rfl) (by rw [Iso.trans_refl]; rfl)
  have hT := IsUnitSquare.paste (n := cellIso k A (S.assocNat f g (𝟙 U.unit)) m)
    (cellApp_assocNat k A f g (𝟙 U.unit) m)
    (n₂ := cellIso k A (S.tensorNat (idNat f) (U.rNat g)) m) hR'
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _) (rhoIso_cellApp k A E' F' m))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _) (rhoIso_cellApp k A E F m)).symm)
  refine IsUnitSquare.natural
    ((cellApp_rNat k A (S.tensorHom f g) m).congr (κ₁ := _) ?_ rfl rfl) hT
  exact right_rebracket_inv E.1.toPseudofunctor (F.1.mapId m).hom (g.hom.trans.app m)
    (f.hom.trans.app o')

/-- The 2-unitors of the opposite tensor product. -/
def twoUnitors : TwoUnitors (tensorUnit k A) where
  lambda := lambdaIso k A
  lambda_naturality := lambdaIso_natural k A
  mu := muIso k A
  mu_naturality := muIso_natural k A
  rho := rhoIso k A
  rho_naturality := rhoIso_natural k A

end FarTopology.Fusion.OppEnd

end
