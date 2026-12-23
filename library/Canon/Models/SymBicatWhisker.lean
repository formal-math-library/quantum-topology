import Canon.Models.SymBicatTri

/-!
# Whiskering of symmetric monoidal modifications

For symmetric monoidal homomorphism data `F : M → M′`, `G, G′ : M′ → M″`, `K : M″ → M‴`,
symmetric monoidal transformation data `θ, θ̃ : G ⇒ G′` and a symmetric monoidal modification
`m : θ ⇛ θ̃`, the whiskered modifications `mF : θF ⇛ θ̃F`, `Km : Kθ ⇛ Kθ̃` and
`KmF : KθF ⇛ Kθ̃F` are symmetric monoidal modifications between the whiskered transformation
data of `SymBicatTri` (Schommer-Pries, Definition 2.13), over arbitrary symmetric monoidal
bicategories.

## Main definitions

* `SymBicatTri.preMod F m`: the pre-whiskering `mF`.
* `SymBicatTri.postMod m K`: the post-whiskering `Km`.
* `SymBicatTri.whiskerMod F m K`: the whiskering `KmF` of `m` by `K` and `F`.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatTri

open SymBicatGeneral

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {M''' : Type u₄} [Bicategory.{w₄, v₄} M''']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {S''' : TensorAssociator M'''}
  {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''} {π''' : Pentagonator S'''}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
  {hπ''' : π'''.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''} {U''' : TensorUnit S'''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''} {ν''' : TwoUnitors U'''}

/-- Fig. 2.15 for the pre-whiskering `mF : θF ⇛ θ′F` of a modification satisfying
Fig. 2.15. -/
theorem law_pre_unit_comm (F : MonoidalHomomorphismData U U')
    {G G' : MonoidalHomomorphismData U' U''} {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (hm : UnitComm θ θ' m) :
    UnitComm (preMTD F θ) (preMTD F θ')
      (Pseudofunctor.StrongTrans.Modification.preWhisker F.toPseudofunctor m) := by
  show (G.ι.hom ≫ G.map F.ι.hom) ◁ m.app (F.obj U.unit) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (θ'.naturality F.ι.hom) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso θ'.unitMod _).hom =
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.naturality F.ι.hom) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso θ.unitMod _).hom
  have hu : G.ι.hom ◁ m.app U'.unit ≫ θ'.unitMod.hom = θ.unitMod.hom := hm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← hu,
    comp_whiskerRight]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, m.naturality,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]

/-- Fig. 2.15 for the post-whiskering `Km : Kθ ⇛ Kθ′` of a modification satisfying
Fig. 2.15. -/
theorem law_post_unit_comm {G G' : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (hm : UnitComm θ θ' m) (K : MonoidalHomomorphismData U' U'') :
    UnitComm (postMTD θ K) (postMTD θ' K)
      (Pseudofunctor.StrongTrans.Modification.postWhisker m K.toPseudofunctor) := by
  show (K.ι.hom ≫ K.map G.ι.hom) ◁ K.map₂ (m.app U.unit) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((K.mapComp _ _).symm ≪≫ K.map₂Iso θ'.unitMod)).hom =
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((K.mapComp _ _).symm ≪≫ K.map₂Iso θ.unitMod)).hom
  have hu : G.ι.hom ◁ m.app U.unit ≫ θ'.unitMod.hom = θ.unitMod.hom := hm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, ← hu,
    PrelaxFunctor.map₂_comp, K.map₂_whisker_left, whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [associator_naturality_right_assoc]

variable {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}
  {Sm''' : SymmetricMonoidalBicategory S''' π''' hπ''' U''' ν'''}

/-- The pre-whiskering `mF : θF ⇛ θ̃F` of a symmetric monoidal modification `m : θ ⇛ θ̃` by
symmetric monoidal homomorphism data `F` (Def. 2.13). -/
def preMod (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ θ' : SymmetricMonoidalTransformationData G G'}
        (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData) :
    MonoidalModification (preSMTD F θ).toMonoidalTransformationData
        (preSMTD F θ').toMonoidalTransformationData where
  toModification :=
    Pseudofunctor.StrongTrans.Modification.preWhisker F.toPseudofunctor m.toModification
  tensor_comm := aux2_pre_tensor_comm F.toMonoidalHomomorphismData m.toModification m.tensor_comm
  unit_comm := law_pre_unit_comm F.toMonoidalHomomorphismData m.toModification m.unit_comm

/-- The post-whiskering `Km : Kθ ⇛ Kθ̃` of a symmetric monoidal modification `m : θ ⇛ θ̃` by
symmetric monoidal homomorphism data `K` (Def. 2.13). -/
def postMod {G G' : SymmetricMonoidalHomomorphismData Sm Sm'}
    {θ θ' : SymmetricMonoidalTransformationData G G'}
        (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    MonoidalModification (postSMTD θ K).toMonoidalTransformationData
        (postSMTD θ' K).toMonoidalTransformationData where
  toModification :=
    Pseudofunctor.StrongTrans.Modification.postWhisker m.toModification K.toPseudofunctor
  tensor_comm := aux2_post_tensor_comm m.toModification m.tensor_comm K.toMonoidalHomomorphismData
  unit_comm := law_post_unit_comm m.toModification m.unit_comm K.toMonoidalHomomorphismData

/-- The whiskering `KmF : KθF ⇛ Kθ̃F` of a symmetric monoidal modification `m : θ ⇛ θ̃` by
symmetric monoidal homomorphism data `K` and `F` (Def. 2.13). -/
def whiskerMod (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ θ' : SymmetricMonoidalTransformationData G G'}
        (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (K : SymmetricMonoidalHomomorphismData Sm'' Sm''') :
    MonoidalModification (postSMTD (preSMTD F θ) K).toMonoidalTransformationData
        (postSMTD (preSMTD F θ') K).toMonoidalTransformationData :=
  postMod (preMod F m) K

/-- The underlying modification of `whiskerMod` is the whiskering `MonoidalModification.whisker`
of the underlying modifications. -/
theorem whiskerMod_toModification (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ θ' : SymmetricMonoidalTransformationData G G'}
        (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (K : SymmetricMonoidalHomomorphismData Sm'' Sm''') :
    (whiskerMod F m K).toModification =
      MonoidalModification.whisker F.toMonoidalHomomorphismData m
        K.toMonoidalHomomorphismData :=
  rfl

/-- The components of `whiskerMod`: `K(m_{F(A)})`. -/
theorem whiskerMod_app (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ θ' : SymmetricMonoidalTransformationData G G'}
        (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (K : SymmetricMonoidalHomomorphismData Sm'' Sm''') (A : M) :
    (whiskerMod F m K).app A = K.map₂ (m.app (F.obj A)) :=
  rfl

end SymBicatTri
