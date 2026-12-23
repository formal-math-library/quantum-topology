/-
Uniqueness of the central structure of a tensor category over the vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.BraidedDualizability.VectCenterUnique
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.Published3.TensorCat.VectAlgebra

/-!
# The central algebra of a tensor category is unique

Central algebras over the vector spaces on both sides have the same central functor as soon as they
have the same underlying tensor category.

* `Published3.TensorCat.exists_monoidal_natIso_vectAlgebra`
* `Published3.TensorCat.exists_monoidal_natIso_unitFunctor`: the functor underlying the central
  functor.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory PrTensor
open _root_.TensorCat (DrinfeldCenter)

variable {k : Type u} [Field k]

attribute [local instance] sectLMonoidal sectRMonoidal

/-- The central functor of a central algebra over the vector spaces on both sides is
`(V, W) ↦ (V ⊗ W) ⊗ 𝟙`, up to a monoidal isomorphism. So a tensor category has exactly one central
structure over the vector spaces on both sides. -/
theorem exists_monoidal_natIso_vectAlgebra
    (D : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)) :
    ∃ e : D.functor ≅ tensor (ModuleCat.{u} k) ⋙ unitFunctor k (DrinfeldCenter D.carrier),
      @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom D.monoidal.toLaxMonoidal
        (vectAlgebra D.toTensCat).monoidal.toLaxMonoidal := by
  let E := vectAlgebra D.toTensCat
  let L₁ : ModuleCat.{u} k ⥤ Center D.carrier := D.left
  let L₂ : ModuleCat.{u} k ⥤ Center D.carrier := E.left
  let R₁ : ModuleCat.{u} k ⥤ Center D.carrier := D.right
  let R₂ : ModuleCat.{u} k ⥤ Center D.carrier := E.right
  let _ : L₁.Monoidal := (inferInstance : D.left.Monoidal)
  let _ : L₂.Monoidal := (inferInstance : E.left.Monoidal)
  let _ : R₁.Monoidal := (inferInstance : D.right.Monoidal)
  let _ : R₂.Monoidal := (inferInstance : E.right.Monoidal)
  obtain ⟨a, ha⟩ := BraidedDualizability.exists_monoidal_natIso_center D.toTensCat L₁ L₂
    (PrTensorLemmas.isCocontinuousLinear_left_forget D)
    (PrTensorLemmas.isCocontinuousLinear_left_forget E)
  obtain ⟨b, hb⟩ := BraidedDualizability.exists_monoidal_natIso_center D.toTensCat R₁ R₂
    D.isCocontinuousLinear_right_forget E.isCocontinuousLinear_right_forget
  exact @BraidedDualizability.exists_monoidal_natIso_of_sections _ _ _ _ _ _ _ _ _ _ _ _
    D.functor E.functor D.monoidal E.monoidal D.isProdBraided E.isProdBraided a ha b hb

/-- The unit functor of the centre of a tensor category lies over that of the category. -/
theorem exists_monoidal_natIso_unitFunctor (C : TensCat k) :
    ∃ e : unitFunctor k (DrinfeldCenter C.carrier) ⋙ DrinfeldCenter.forget C.carrier ≅
      unitFunctor k C.carrier, NatTrans.IsMonoidal e.hom := by
  obtain ⟨h₁, h₂, h₃⟩ := isCocontinuousLinear_unitFunctor k (DrinfeldCenter C.carrier)
  obtain ⟨h₄, h₅, h₆⟩ := isCocontinuousLinear_unitFunctor k C.carrier
  exact BraidedDualizability.exists_monoidal_natIso_of_moduleCat _ _

end Published3.TensorCat
