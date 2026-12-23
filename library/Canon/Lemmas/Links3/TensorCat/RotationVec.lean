/-
The rotation of the morphisms from the unit object for finite-dimensional vector spaces.
-/
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Published3.TensorCat.VectorSpacePivotal

/-!
# The rotation for vector spaces

For finite-dimensional vector spaces the rotation of a morphism `𝟙 ⟶ V ⊗ W` is composition with the
exchange of the factors.

## Main result

* `Published3.Links.Rotation.rotate_vectorSpace`
-/

universe u

namespace Published3.Links.Rotation

open CategoryTheory MonoidalCategory TensorCat

variable (K : Type u) [Field K]

/-- The pivotal structure of the trivial twist is the canonical one. -/
theorem twistPivotal_refl_eq :
    twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) isRibbon_refl_of_symmetric.1 =
      vectorSpacePivotal K := by
  have h : (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K)))
      isRibbon_refl_of_symmetric.1).pivotalIso = (vectorSpacePivotal K).pivotalIso :=
    funext fun V => @fgModuleCat_pivotalIso_eq K _ (twistPivotal _ isRibbon_refl_of_symmetric.1) V
  cases h' : twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) isRibbon_refl_of_symmetric.1
  rw [h'] at h
  cases h
  rfl

/-- For finite-dimensional vector spaces the rotation exchanges the two tensor factors. -/
theorem rotate_vectorSpace {V W : FGModuleCat.{u} K} (f : 𝟙_ (FGModuleCat.{u} K) ⟶ V ⊗ W) :
    @FrobeniusSchur.rotate _ _ _ _ (vectorSpacePivotal K) V W f = f ≫ (β_ V W).hom := by
  rw [← twistPivotal_refl_eq, FrobeniusSchur.rotate_twistPivotal_of_isRibbon
    isRibbon_refl_of_symmetric]
  simp

end Published3.Links.Rotation
