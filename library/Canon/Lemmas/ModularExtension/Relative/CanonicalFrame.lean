import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraMonoidal
import Canon.Lemmas.ModularExtension.Relative.Frame

/-!
# The central embeddings of the factors over the canonical algebra

Let `L` be the canonical algebra of a braided fusion category `B` with full embeddings `ι₁ : B ⥤ M₁`
and `ι₂ : B ⥤ M₂`, in the Deligne product of `M₁`, with the reverse braiding, and `M₂`. The free
modules on the objects of the two factors are central embeddings in the category of `L`-modules,
their values centralize each other, and they agree on `B`.

* `TensorCat.canonicalAlgebra.isCentralEmbedding_fst`,
  `TensorCat.canonicalAlgebra.isCentralEmbedding_snd`
* `TensorCat.canonicalAlgebra.centralize_fst_snd`
* `TensorCat.canonicalAlgebra.monoidallyIso_fst_snd`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₁ v u₁ u₂ u₃ u₄

namespace TensorCat

/-- The underlying functor of a monoidal functor followed by the central functor. -/
theorem ProjMod.monoidallyIso_comp_central {P : Type u₁} [Category.{v} P] [MonoidalCategory P]
    [BraidedCategory P] (A : P) [MonObj A] [IsCommMonObj A] {X : Type u₂} [Category.{v₁} X]
    [MonoidalCategory X] (K : X ⥤ P) [K.Monoidal] :
    MonoidallyIso ((K ⋙ ProjMod.central A) ⋙ DrinfeldCenter.forget (ProjMod A))
      (K ⋙ ProjMod.free A) :=
  (MonoidallyIso.assoc K (ProjMod.central A) (DrinfeldCenter.forget (ProjMod A))).trans
    ((ProjMod.monoidallyIso_central A).comp_left K)

namespace canonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {M₁ : Type u₂} [Category.{v} M₁] [Preadditive M₁] [Linear ℂ M₁] [MonoidalCategory M₁]
  [BraidedCategory M₁]
  {M₂ : Type u₃} [Category.{v} M₂] [Preadditive M₂] [Linear ℂ M₂] [MonoidalCategory M₂]
  [BraidedCategory M₂]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  (ι₁ : B ⥤ M₁) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear ℂ]
  (ι₂ : B ⥤ M₂) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear ℂ]
  (T : RevBraided M₁ × M₂ ⥤ P) [T.Monoidal]
  [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]

/-- The free modules on the first factor are a central embedding. -/
theorem isCentralEmbedding_fst [IsFusion ℂ M₂] [ι₂.Full] :
    IsCentralEmbedding (fstFunctor T ⋙ ProjMod.central (canonicalAlgebra ι₁ ι₂ T)) where
  additive := by
    have := hT.out.additive_fstFunctor
    infer_instance
  linear := by
    have := hT.out.additive_fstFunctor
    have := hT.out.linear_fstFunctor
    infer_instance
  full := full_fstFunctor_comp_free ι₁ ι₂ T
  faithful := faithful_fstFunctor_comp_free ι₁ ι₂ T

/-- The free modules on the second factor are a central embedding. -/
theorem isCentralEmbedding_snd [IsFusion ℂ M₁] [ι₁.Full] :
    IsCentralEmbedding (sndFunctor T ⋙ ProjMod.central (canonicalAlgebra ι₁ ι₂ T)) where
  additive := by
    have := hT.out.additive_sndFunctor
    infer_instance
  linear := by
    have := hT.out.additive_sndFunctor
    have := hT.out.linear_sndFunctor
    infer_instance
  full := full_sndFunctor_comp_free ι₁ ι₂ T
  faithful := faithful_sndFunctor_comp_free ι₁ ι₂ T

omit [MonoidalLinear ℂ P] in
/-- The two central embeddings have values that centralize each other. -/
theorem centralize_fst_snd (X : RevBraided M₁) (Y : M₂) :
    Centralize ((fstFunctor T ⋙ ProjMod.central (canonicalAlgebra ι₁ ι₂ T)).obj X)
      ((sndFunctor T ⋙ ProjMod.central (canonicalAlgebra ι₁ ι₂ T)).obj Y) :=
  Centralize.map (ProjMod.central (canonicalAlgebra ι₁ ι₂ T))
    (hb.out.centralize_obj_obj (centralize_unit_right X) (centralize_unit_left Y))

omit [MonoidalLinear ℂ P] in
/-- The two central embeddings agree on `B`. -/
theorem monoidallyIso_fst_snd :
    MonoidallyIso (RevBraided.toRev ι₁ ⋙ (fstFunctor T ⋙ ProjMod.central
        (canonicalAlgebra ι₁ ι₂ T)) ⋙ DrinfeldCenter.forget (ProjMod (canonicalAlgebra ι₁ ι₂ T)))
      (ι₂ ⋙ (sndFunctor T ⋙ ProjMod.central (canonicalAlgebra ι₁ ι₂ T)) ⋙
        DrinfeldCenter.forget (ProjMod (canonicalAlgebra ι₁ ι₂ T))) :=
  ((ProjMod.monoidallyIso_comp_central _ (fstFunctor T)).comp_left _).trans
    (MonoidallyIso.trans ⟨freeIso ι₁ ι₂ T, inferInstance⟩
      ((ProjMod.monoidallyIso_comp_central _ (sndFunctor T)).comp_left ι₂).symm)

end canonicalAlgebra

end TensorCat
