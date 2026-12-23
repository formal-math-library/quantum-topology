import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.TensorCat.FreeMod.Fusion

/-!
# The two embeddings of `B` become isomorphic over the canonical algebra

Let `L = ⨁ₓ T (ι x*, ι' x)` be the canonical algebra of a braided fusion category `B` in a
Deligne product `T : N × N' ⥤ P` of two categories to which `B` maps by `ι` and `ι'`
(`Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra`).

* `TensorCat.canonicalAlgebra.swapIso`: the free `L`-modules on `T (ι b, ι' 𝟙)` and on
  `T (ι 𝟙, ι' b)` are isomorphic, naturally in the object `b` of `B`; the isomorphism is given
  by the coevaluation of `b` and the canonical morphism of the dual of `b` to `L`.
* `TensorCat.canonicalAlgebra.fstUnitIso`, `TensorCat.canonicalAlgebra.sndUnitIso`: the unit
  isomorphisms of `ι'` and of `ι` give monoidal isomorphisms `T (ι b, 𝟙) ≅ T (ι b, ι' 𝟙)` and
  `T (𝟙, ι' b) ≅ T (ι 𝟙, ι' b)`.
* `TensorCat.canonicalAlgebra.freeIso`: the composite isomorphism between the two functors
  from `B` to the modules over `L` that send `b` to the free module on `T (ι b, 𝟙)`, resp. on
  `T (𝟙, ι' b)`.  It is monoidal as soon as `swapIso` is
  (`TensorCat.canonicalAlgebra.freeIso_isMonoidal`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

section Algebra

open CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal] [Fact (IsDeligneProduct ℂ T)]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- The isomorphism of free modules over the canonical algebra between the free modules on
`T (ι b, ι' 𝟙)` and on `T (ι 𝟙, ι' b)`: it is given by the coevaluation of `b` and the
canonical morphism of a dual of `b` to the canonical algebra. -/
noncomputable def canonicalAlgebra.swapIsoApp (b : B) :
    (FreeMod.of ((pairFunctor ι ι' T).obj (b, 𝟙_ B)) : FreeMod (canonicalAlgebra ι ι' T)) ≅
      FreeMod.of ((pairFunctor ι ι' T).obj (𝟙_ B, b)) :=
  letI : ExactPairing (bᘁ) b := BraidedCategory.exactPairing_swap b bᘁ
  { hom := ⟨toSnd (pairFunctor ι ι' T) (fun c : SimpleClass B => (c.out)ᘁ)
      (isSplitSemisimple_out ℂ inferInstance) (bᘁ) b⟩
    inv := ⟨toFst (pairFunctor ι ι' T) (fun c : SimpleClass B => (c.out)ᘁ)
      (isSplitSemisimple_out ℂ inferInstance) b (bᘁ)⟩
    hom_inv_id := FreeMod.hom_ext (toSnd_comp_toFst (fun c : SimpleClass B => (c.out)ᘁ)
      (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance) (bᘁ) b (bᘁ))
    inv_hom_id := FreeMod.hom_ext (toFst_comp_toSnd (fun c : SimpleClass B => (c.out)ᘁ)
      (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance) (bᘁ) b (bᘁ)) }

/-- The isomorphisms `canonicalAlgebra.swapIsoApp` are natural: over the canonical algebra, the
free modules on `T (ι b, ι' 𝟙)` and on `T (ι 𝟙, ι' b)` are isomorphic, naturally in the object
`b` of `B`. -/
noncomputable def canonicalAlgebra.swapIso :
    fstFunctor (pairFunctor ι ι' T) ⋙ FreeMod.free (canonicalAlgebra ι ι' T) ≅
      sndFunctor (pairFunctor ι ι' T) ⋙ FreeMod.free (canonicalAlgebra ι ι' T) :=
  NatIso.ofComponents (fun b => canonicalAlgebra.swapIsoApp ι ι' T b) (fun {b c} f => by
    change (FreeMod.inc (emap (pairFunctor ι ι' T) f (𝟙 (𝟙_ B))) :
        (FreeMod.of ((pairFunctor ι ι' T).obj (b, 𝟙_ B)) : FreeMod (canonicalAlgebra ι ι' T)) ⟶
          FreeMod.of ((pairFunctor ι ι' T).obj (c, 𝟙_ B))) ≫
        (canonicalAlgebra.swapIsoApp ι ι' T c).hom =
      (canonicalAlgebra.swapIsoApp ι ι' T b).hom ≫
        (FreeMod.inc (emap (pairFunctor ι ι' T) (𝟙 (𝟙_ B)) f) :
          (FreeMod.of ((pairFunctor ι ι' T).obj (𝟙_ B, b)) : FreeMod (canonicalAlgebra ι ι' T)) ⟶
            FreeMod.of ((pairFunctor ι ι' T).obj (𝟙_ B, c)))
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    ext
    rw [FreeMod.comp_inc_hom, FreeMod.inc_comp_hom]
    exact (emap_comp_toFst (fun c : SimpleClass B => (c.out)ᘁ)
      (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance) b (bᘁ)
      c (cᘁ) f).symm)

/-- The functor `b ↦ T (ι b, 𝟙)` is the first variable of `(b, b') ↦ T (ι b, ι' b')`, by the
unit isomorphism of `ι'`. -/
noncomputable def canonicalAlgebra.fstUnitIso :
    RevBraided.toRev ι ⋙ fstFunctor T ≅ fstFunctor (pairFunctor ι ι' T) :=
  fstFunctorProdIso (RevBraided.toRev ι) ι' T

/-- The functor `b ↦ T (𝟙, ι' b)` is the second variable of `(b, b') ↦ T (ι b, ι' b')`, by
the unit isomorphism of `ι`. -/
noncomputable def canonicalAlgebra.sndUnitIso :
    ι' ⋙ sndFunctor T ≅ sndFunctor (pairFunctor ι ι' T) :=
  sndFunctorProdIso (RevBraided.toRev ι) ι' T

/-- The isomorphism `canonicalAlgebra.fstUnitIso` is monoidal. -/
instance canonicalAlgebra.fstUnitIso_isMonoidal :
    NatTrans.IsMonoidal (canonicalAlgebra.fstUnitIso ι ι' T).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (fstFunctorProdIso (RevBraided.toRev ι) ι' T).hom)

/-- The isomorphism `canonicalAlgebra.sndUnitIso` is monoidal. -/
instance canonicalAlgebra.sndUnitIso_isMonoidal :
    NatTrans.IsMonoidal (canonicalAlgebra.sndUnitIso ι ι' T).hom :=
  inferInstanceAs (NatTrans.IsMonoidal (sndFunctorProdIso (RevBraided.toRev ι) ι' T).hom)

/-- The isomorphism `canonicalAlgebra.swapIso`, for the retracts of free modules. -/
noncomputable def canonicalAlgebra.swapProjIso :
    fstFunctor (pairFunctor ι ι' T) ⋙ ProjMod.free (canonicalAlgebra ι ι' T) ≅
      sndFunctor (pairFunctor ι ι' T) ⋙ ProjMod.free (canonicalAlgebra ι ι' T) :=
  (Functor.associator (fstFunctor (pairFunctor ι ι' T))
      (FreeMod.free (canonicalAlgebra ι ι' T))
      (CategoryTheory.Idempotents.toKaroubi (FreeMod (canonicalAlgebra ι ι' T)))).symm ≪≫
    Functor.isoWhiskerRight (canonicalAlgebra.swapIso ι ι' T)
      (CategoryTheory.Idempotents.toKaroubi (FreeMod (canonicalAlgebra ι ι' T))) ≪≫
    Functor.associator (sndFunctor (pairFunctor ι ι' T))
      (FreeMod.free (canonicalAlgebra ι ι' T))
      (CategoryTheory.Idempotents.toKaroubi (FreeMod (canonicalAlgebra ι ι' T)))

/-- **The two embeddings of `B` become isomorphic over the canonical algebra**: the functors
from `B` to the modules over the canonical algebra that send `b` to the free module on
`T (ι b, 𝟙)`, resp. on `T (𝟙, ι' b)`, are isomorphic. -/
noncomputable def canonicalAlgebra.freeIso :
    RevBraided.toRev ι ⋙ fstFunctor T ⋙ ProjMod.free (canonicalAlgebra ι ι' T) ≅
      ι' ⋙ sndFunctor T ⋙ ProjMod.free (canonicalAlgebra ι ι' T) :=
  (Functor.associator (RevBraided.toRev ι) (fstFunctor T)
      (ProjMod.free (canonicalAlgebra ι ι' T))).symm ≪≫
    Functor.isoWhiskerRight (canonicalAlgebra.fstUnitIso ι ι' T)
      (ProjMod.free (canonicalAlgebra ι ι' T)) ≪≫
    canonicalAlgebra.swapProjIso ι ι' T ≪≫
    Functor.isoWhiskerRight (canonicalAlgebra.sndUnitIso ι ι' T).symm
      (ProjMod.free (canonicalAlgebra ι ι' T)) ≪≫
    Functor.associator ι' (sndFunctor T) (ProjMod.free (canonicalAlgebra ι ι' T))

variable [BraidedCategory P] [Fact (IsProdBraided T)]

/-- The isomorphism `canonicalAlgebra.swapProjIso` is monoidal when
`canonicalAlgebra.swapIso` is. -/
instance canonicalAlgebra.swapProjIso_isMonoidal
    [NatTrans.IsMonoidal (canonicalAlgebra.swapIso ι ι' T).hom] :
    NatTrans.IsMonoidal (canonicalAlgebra.swapProjIso ι ι' T).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (fstFunctor (pairFunctor ι ι' T))
      (FreeMod.free (canonicalAlgebra ι ι' T))
      (CategoryTheory.Idempotents.toKaroubi (FreeMod (canonicalAlgebra ι ι' T)))).inv ≫
    Functor.whiskerRight (canonicalAlgebra.swapIso ι ι' T).hom
      (CategoryTheory.Idempotents.toKaroubi (FreeMod (canonicalAlgebra ι ι' T))) ≫
    (Functor.associator (sndFunctor (pairFunctor ι ι' T))
      (FreeMod.free (canonicalAlgebra ι ι' T))
      (CategoryTheory.Idempotents.toKaroubi (FreeMod (canonicalAlgebra ι ι' T)))).hom))

/-- The isomorphism `canonicalAlgebra.freeIso` is monoidal when its middle part
`canonicalAlgebra.swapIso` is. -/
instance canonicalAlgebra.freeIso_isMonoidal
    [NatTrans.IsMonoidal (canonicalAlgebra.swapIso ι ι' T).hom] :
    NatTrans.IsMonoidal (canonicalAlgebra.freeIso ι ι' T).hom :=
  inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (RevBraided.toRev ι) (fstFunctor T)
      (ProjMod.free (canonicalAlgebra ι ι' T))).inv ≫
    Functor.whiskerRight (canonicalAlgebra.fstUnitIso ι ι' T).hom
      (ProjMod.free (canonicalAlgebra ι ι' T)) ≫
    (canonicalAlgebra.swapProjIso ι ι' T).hom ≫
    Functor.whiskerRight (canonicalAlgebra.sndUnitIso ι ι' T).inv
      (ProjMod.free (canonicalAlgebra ι ι' T)) ≫
    (Functor.associator ι' (sndFunctor T) (ProjMod.free (canonicalAlgebra ι ι' T))).hom))

end Algebra

end TensorCat
