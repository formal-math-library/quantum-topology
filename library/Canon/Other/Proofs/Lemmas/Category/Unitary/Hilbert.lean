import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Linear.Basic
import Canon.Other.Proofs.Category.Unitary

/-!
# Finite-dimensional Hilbert spaces as a unitary category

Finite-dimensional complex inner product spaces with linear maps, the adjoint as dagger and the
flip of tensor factors as braiding.
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped TensorProduct

namespace Canon.Witness

noncomputable section

/-- A finite-dimensional complex inner product space. -/
structure HilbertSpace : Type 1 where
  /-- The underlying space. -/
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]

namespace HilbertSpace

noncomputable instance (H : HilbertSpace) : NormedAddCommGroup H.carrier :=
  H.normedAddCommGroup

noncomputable instance (H : HilbertSpace) : InnerProductSpace ℂ H.carrier :=
  H.innerProductSpace

instance (H : HilbertSpace) : FiniteDimensional ℂ H.carrier :=
  H.finiteDimensional

/-- The underlying vector space. -/
abbrev toModuleCat (H : HilbertSpace) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ H.carrier

/-- Finite-dimensional Hilbert spaces and all linear maps between them. -/
abbrev Hilb : Type 1 :=
  InducedCategory (ModuleCat.{0} ℂ) toModuleCat

/-- The functor that forgets the inner products. -/
abbrev forget : Hilb ⥤ ModuleCat.{0} ℂ :=
  inducedFunctor toModuleCat

/-- The tensor product of two spaces, with the product inner product. -/
noncomputable abbrev tensor (H K : HilbertSpace) : HilbertSpace :=
  ⟨H.carrier ⊗[ℂ] K.carrier⟩

/-- The line. -/
noncomputable abbrev line : HilbertSpace :=
  ⟨ℂ⟩

noncomputable instance : MonoidalCategoryStruct Hilb where
  tensorObj H K := tensor H K
  whiskerLeft H _ _ f := InducedCategory.homMk (H.toModuleCat ◁ f.hom)
  whiskerRight f K := InducedCategory.homMk (f.hom ▷ K.toModuleCat)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := line
  associator H K L :=
    InducedCategory.isoMk (α_ H.toModuleCat K.toModuleCat L.toModuleCat)
  leftUnitor H := InducedCategory.isoMk (λ_ H.toModuleCat)
  rightUnitor H := InducedCategory.isoMk (ρ_ H.toModuleCat)

/-- The data by which `forget` induces the monoidal structure. -/
noncomputable def inducingData : Monoidal.InducingFunctorData forget where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  associator_eq X Y Z := by
    simp only [forget, inducedFunctor_map, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, tensorIso_hom,
      Iso.refl_hom]
    erw [tensorHom_id, id_whiskerRight, id_tensorHom, whiskerLeft_id]
    rfl
  leftUnitor_eq X := by
    simp only [forget, inducedFunctor_map, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, tensorIso_hom]
    erw [id_tensorHom_id, Category.id_comp]
    rfl
  rightUnitor_eq X := by
    simp only [forget, inducedFunctor_map, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, tensorIso_hom]
    erw [id_tensorHom_id, Category.id_comp]
    rfl

noncomputable instance : MonoidalCategory Hilb :=
  Monoidal.induced forget inducingData

noncomputable instance : BraidedCategory Hilb where
  braiding H K := InducedCategory.isoMk (β_ H.toModuleCat K.toModuleCat)
  braiding_naturality_right _ _ _ _ :=
    InducedCategory.hom_ext (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ :=
    InducedCategory.hom_ext (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := InducedCategory.hom_ext (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := InducedCategory.hom_ext (BraidedCategory.hexagon_reverse _ _ _)

/-- The linear map under a morphism. -/
abbrev lin {H K : Hilb} (f : H ⟶ K) : H.carrier →ₗ[ℂ] K.carrier :=
  f.hom.hom

/-- The morphism of a linear map. -/
abbrev ofLin {H K : Hilb} (f : H.carrier →ₗ[ℂ] K.carrier) : H ⟶ K :=
  InducedCategory.homMk (ModuleCat.ofHom f)

theorem hom_ext {H K : Hilb} {f g : H ⟶ K} (h : lin f = lin g) : f = g :=
  InducedCategory.hom_ext (ModuleCat.hom_ext h)

/-- The adjoint makes finite-dimensional Hilbert spaces a unitary category. -/
noncomputable def unitaryStructure : UnitaryStructure Hilb where
  dagger f := ofLin (LinearMap.adjoint (lin f))
  dagger_comp f g := hom_ext (LinearMap.adjoint_comp (lin g) (lin f))
  dagger_dagger f := hom_ext (LinearMap.adjoint_adjoint (lin f))
  dagger_add f g := hom_ext (map_add LinearMap.adjoint (lin f) (lin g))
  dagger_smul z f := hom_ext (LinearMap.adjoint.map_smulₛₗ z (lin f))
  eq_zero_of_dagger_comp_self f h := hom_ext <| by
    have h0 : lin f ∘ₗ LinearMap.adjoint (lin f) = 0 := congrArg lin h
    have h1 : LinearMap.adjoint (lin f) = 0 := by
      ext x
      have h2 : inner ℂ x ((lin f ∘ₗ LinearMap.adjoint (lin f)) x) =
          inner ℂ (LinearMap.adjoint (lin f) x) (LinearMap.adjoint (lin f) x) := by
        rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]
      rw [h0, LinearMap.zero_apply, inner_zero_right] at h2
      simpa using inner_self_eq_zero.mp h2.symm
    rw [← LinearMap.adjoint_adjoint (lin f), h1, map_zero]
    rfl
  dagger_tensorHom f g := hom_ext (TensorProduct.adjoint_map (lin f) (lin g))
  dagger_associator H K L := hom_ext <|
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm
      (TensorProduct.assocIsometry ℂ H.carrier K.carrier L.carrier)
  dagger_leftUnitor H := hom_ext <|
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm (TensorProduct.lidIsometry ℂ H.carrier)
  dagger_rightUnitor H := hom_ext <|
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm (TensorProduct.ridIsometry ℂ H.carrier)
  dagger_braiding H K := hom_ext <|
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm
      (TensorProduct.commIsometry ℂ H.carrier K.carrier)

/-- Finite-dimensional Hilbert spaces are unitary. -/
theorem isUnitary : IsUnitary Hilb :=
  ⟨unitaryStructure⟩

end HilbertSpace

end

end Canon.Witness
