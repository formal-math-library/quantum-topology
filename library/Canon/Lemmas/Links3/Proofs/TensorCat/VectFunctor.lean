import Canon.Lemmas.Links3.TensorCat.UnitFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Points

/-!
# The functor from vector spaces to a tensor category

A proof on framed field theories chooses a monoidal functor from the vector spaces to every tensor
category that is linear and preserves small colimits.  It is the official unit functor, up to a
monoidal isomorphism.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability.TensBridge

namespace Published3.Links.VectFunctor

universe u

variable {k : Type u} [Field k] (C : TensCat k)

instance : Limits.HasCoproducts.{u} C.carrier := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal (C := C.carrier)
    (self := C.isPrTensor.locallyPresentable)
  exact fun J => inferInstance

instance : MonoidalPreadditive C.carrier := C.isPrTensor.monoidalPreadditiveB

instance : MonoidalLinear k C.carrier := C.isPrTensor.monoidalLinear

instance (X : C.carrier) : Limits.PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  C.isPrTensor.preservesColimits_tensorRight X

/-- **The chosen functor is the unit functor**, up to a monoidal isomorphism. -/
theorem exists_monoidal_iso :
    ∃ φ : @Iso (ModuleCat.{u} k ⥤ C.carrier) _ (LabelData.vectFunctor C)
      (Published3.TensorCat.unitFunctor k C.carrier),
      @NatTrans.IsMonoidal (ModuleCat.{u} k) (ModuleCat.moduleCategory k) ModuleCat.monoidalCategory
        C.carrier _ _ _ _ φ.hom (LabelData.vectFunctorMonoidal C).toLaxMonoidal
        (Published3.TensorCat.unitFunctor.monoidal k C.carrier).toLaxMonoidal :=
  @exists_iso_isMonoidal_of_vect k _ C (LabelData.vectFunctor C)
    (Published3.TensorCat.unitFunctor k C.carrier) (LabelData.vectFunctorMonoidal C)
    (Published3.TensorCat.unitFunctor.monoidal k C.carrier)
    (LabelData.isCocontinuousLinear_vectFunctor C)
    (Published3.TensorCat.isCocontinuousLinear_unitFunctor k C.carrier)

end Published3.Links.VectFunctor
