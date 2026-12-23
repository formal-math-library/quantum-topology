/-
Existence of the Deligne tensor product of categories of finitely generated modules.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorFunctor
import Canon.Lemmas.TensorCat.FiniteModules.Universal
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.DeligneTensor

/-!
# The Deligne tensor product of module categories

For finite-dimensional algebras `A` and `B` over a field `k`, the category of finitely
generated modules over `A ⊗[k] B`, with the tensor product of modules
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[k] B)`, is a Deligne tensor product of the
categories of finitely generated modules over `A` and over `B`
(`isDeligneTensorProduct_tensorFunctor`). For `A = B = k` the same argument shows that the
tensor product of finite-dimensional vector spaces exhibits `FGModuleCat k` as the Deligne
tensor product of two copies of itself (`isDeligneTensorProduct_curriedTensor`).

Both are instances of `isDeligneTensorProduct_of_ringIso`, which assembles the three parts
of the universal property proved in `Canon.Lemmas.TensorCat.FiniteModules.Universal`.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe v w

namespace TensorCat.FiniteModules

section General

variable (k : Type w) [Field k] {A B R : Type v} [Ring A] [Ring B] [Ring R]
variable [Algebra k A] [Algebra k B] [Algebra k R]
variable [Module.Finite k A] [Module.Finite k B] [Module.Finite k R]
variable {T : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ FGModuleCat.{v} R}

/-- Let `A`, `B` and `R` be finite-dimensional algebras over a field `k`, and let `T` be a
right exact bilinear functor from finitely generated `A`-modules and `B`-modules to
finitely generated `R`-modules. If `T (A, B) ≅ R` as `R`-modules and `A ⊗ B ≃ R` as
algebras, so that the right multiplications by `a` and `b` in the two variables become the
right multiplications by the images of `a ⊗ 1` and `1 ⊗ b`, then `T` exhibits
`FGModuleCat R` as a Deligne tensor product of `FGModuleCat A` and `FGModuleCat B`. -/
theorem isDeligneTensorProduct_of_ringIso
    (i : (T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅ FGModuleCat.of R R)
    (φ : A ⊗[k] B ≃ₐ[k] R) (hT : IsRightExactBilinear k T)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (φ (a ⊗ₜ[k] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (φ ((1 : A) ⊗ₜ[k] b))) :
    IsDeligneTensorProduct k T := by
  have hR : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  refine ⟨hT, ⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' h
    obtain ⟨hadd, -, hcolim⟩ := G.property
    apply ObjectProperty.hom_ext
    exact natTrans_ext_of_whiskerLeft i (congrArg (fun t => t.hom) h)
  · intro G G' η
    obtain ⟨θ, hθ⟩ :=
      exists_natTrans_of_whiskerLeft k i φ.toAlgHom φ.surjective hT hA hB G.property
        G'.property.1 η.hom
    exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ⟩
  · intro F
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_functor_of_bilinear k i φ hT hA hB F.property
    exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end General

section Modules

variable (k : Type w) [Field k] (A B : Type v) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

/-- Existence of the Deligne tensor product of module categories: for finite-dimensional
algebras `A` and `B` over a field `k`, the tensor product functor
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗ B)` exhibits the category of finitely
generated modules over `A ⊗ B` as a Deligne tensor product of those over `A` and `B`. -/
theorem isDeligneTensorProduct_tensorFunctor :
    IsDeligneTensorProduct k (tensorFunctor k (A := A) (B := B)) :=
  isDeligneTensorProduct_of_ringIso k (tensorRingIso k A B) AlgEquiv.refl
    (isRightExactBilinear_tensorFunctor k) (tensorFunctor_map_mulRight_comp_iso k A B)
    (tensorFunctor_obj_map_mulRight_comp_iso k A B)

end Modules

section Vect

variable (k : Type w) [Field k]

/-- The tensor product of finite-dimensional vector spaces over a field `k` exhibits the
category of finite-dimensional vector spaces as the Deligne tensor product of two copies of
itself. -/
theorem isDeligneTensorProduct_curriedTensor :
    IsDeligneTensorProduct k (curriedTensor (FGModuleCat.{w} k)) :=
  isDeligneTensorProduct_of_ringIso k (curriedTensorUnitIso k) (Algebra.TensorProduct.lid k k)
    (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory)
    (curriedTensor_map_mulRight_comp_unitIso k) (curriedTensor_obj_map_mulRight_comp_unitIso k)

end Vect

end TensorCat.FiniteModules
