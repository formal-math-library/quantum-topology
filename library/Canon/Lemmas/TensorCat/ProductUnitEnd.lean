/-
The endomorphisms of the unit object of a product of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.UnitReduced
import Canon.TensorCat.TC.Product

/-!
# Endomorphisms of the unit object of a product of finite tensor categories

Let `T` present the finite tensor category `E` as the product `C ⊠ D` of two finite tensor
categories over a field `k`. The Hom formula of the Deligne tensor product, at the unit
objects, is multiplicative, because `T` is a functor, and `T` takes the pair of unit objects
to the unit object. Hence the endomorphism algebra of the unit object of `E` is the tensor
product of those of `C` and `D` (`FinTensorCat.Product.nonempty_algEquiv_end_unit`). As the
endomorphism ring of the unit object of a finite tensor category is reduced, so is this
tensor product (`FinTensorCat.Product.isReduced_tensorProduct_end_unit`).

For a finite tensor category presented as a triple product `C ⊠ (D ⊠ E)`, the ring
`End 𝟙_C ⊗ (End 𝟙_D ⊗ End 𝟙_E)` is therefore reduced
(`FinTensorCat.Product.isReduced_tensorProduct_end_unit₃`), and `End 𝟙_C ⊗ End 𝟙_E` is
reduced when the unit object of `D` is not zero
(`FinTensorCat.Product.isReduced_tensorProduct_end_unit_outer`). For the modules over a
commutative semisimple algebra `S` this says that `S ⊗[k] S` is reduced as soon as some
finite tensor category is presented as `Mod_S ⊠ (D ⊠ Mod_S)` with the unit object of `D` not
zero (`CommModules.isReduced_tensorProduct_of_product`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w

namespace TensorCat

namespace FinTensorCat

variable {k : Type w} [Field k] {C D E P W : FinTensorCat.{w, w, w + 1} k}

/-- The endomorphism algebra of the unit object of a product `C ⊠ D` of finite tensor
categories is the tensor product of the endomorphism algebras of the unit objects of `C`
and `D`: the Hom formula of the Deligne tensor product at the unit objects is an
isomorphism of algebras. -/
theorem Product.nonempty_algEquiv_end_unit (T : Product C D E) :
    Nonempty (End (𝟙_ C.carrier) ⊗[k] End (𝟙_ D.carrier) ≃ₐ[k] End (𝟙_ E.carrier)) := by
  obtain ⟨e, he⟩ := T.isDeligneTensorProduct.exists_linearEquiv_hom (𝟙_ C.carrier)
    (𝟙_ C.carrier) (𝟙_ D.carrier) (𝟙_ D.carrier)
  let i : T.functor.obj (𝟙_ C.carrier, 𝟙_ D.carrier) ≅ 𝟙_ E.carrier :=
    (Functor.Monoidal.εIso T.functor).symm
  let L : End (𝟙_ C.carrier) ⊗[k] End (𝟙_ D.carrier) ≃ₗ[k] End (𝟙_ E.carrier) :=
    e ≪≫ₗ Linear.homCongr k i i
  have hL : ∀ (a : End (𝟙_ C.carrier)) (b : End (𝟙_ D.carrier)),
      L (a ⊗ₜ[k] b) =
        i.inv ≫ (((Functor.curry.obj T.functor).map a).app (𝟙_ D.carrier) ≫
          ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map b) ≫ i.hom := by
    intro a b
    change (Linear.homCongr k i i) (e (a ⊗ₜ[k] b)) = _
    rw [he, Linear.homCongr_apply, Category.assoc]
  refine ⟨Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct L (fun a₁ a₂ b₁ b₂ => ?_) ?_⟩
  · rw [hL, hL, hL, End.mul_def, End.mul_def, End.mul_def, Functor.map_comp, Functor.map_comp,
      NatTrans.comp_app]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    congr 2
    rw [NatTrans.naturality_assoc]
  · rw [hL]
    have h1 : ((Functor.curry.obj T.functor).map (𝟙 (𝟙_ C.carrier))).app (𝟙_ D.carrier) ≫
        ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map (𝟙 (𝟙_ D.carrier)) =
          𝟙 (T.functor.obj (𝟙_ C.carrier, 𝟙_ D.carrier)) := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]
      rfl
    exact (congrArg (fun t => i.inv ≫ t ≫ i.hom) h1).trans
      ((congrArg (fun t => i.inv ≫ t) (Category.id_comp i.hom)).trans i.inv_hom_id)

/-- If a finite tensor category is a product `C ⊠ D` of two finite tensor categories, then
the tensor product of the endomorphism rings of the unit objects of `C` and `D` is reduced:
it is the endomorphism ring of the unit object of the product. -/
theorem Product.isReduced_tensorProduct_end_unit (T : Product C D E) :
    IsReduced (End (𝟙_ C.carrier) ⊗[k] End (𝟙_ D.carrier)) := by
  obtain ⟨e⟩ := T.nonempty_algEquiv_end_unit
  obtain ⟨r⟩ := E.rigid
  have : IsReduced (End (𝟙_ E.carrier)) := isReduced_end_unit_of_rigid E.isFiniteAbelian.abelian
  exact isReduced_of_injective e e.injective

/-- If a finite tensor category is presented as a product `C ⊠ P` and `P` as a product
`D ⊠ E`, then the tensor product of the endomorphism rings of the unit objects of `C`, `D`
and `E` is reduced. -/
theorem Product.isReduced_tensorProduct_end_unit₃ (T : Product C P W) (T' : Product D E P) :
    IsReduced (End (𝟙_ C.carrier) ⊗[k] (End (𝟙_ D.carrier) ⊗[k] End (𝟙_ E.carrier))) := by
  obtain ⟨e'⟩ := T'.nonempty_algEquiv_end_unit
  have h := T.isReduced_tensorProduct_end_unit
  let ψ : End (𝟙_ C.carrier) ⊗[k] (End (𝟙_ D.carrier) ⊗[k] End (𝟙_ E.carrier)) ≃ₐ[k]
      End (𝟙_ C.carrier) ⊗[k] End (𝟙_ P.carrier) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e'
  exact isReduced_of_injective ψ.toRingEquiv ψ.injective

/-- If a finite tensor category is presented as a product `C ⊠ P`, and `P` as a product
`D ⊠ E` in which the unit object of `D` is not zero, then the tensor product over `k` of the
endomorphism rings of the unit objects of `C` and `E` is reduced. -/
theorem Product.isReduced_tensorProduct_end_unit_outer (T : Product C P W)
    (T' : Product D E P) (hD : ¬ IsZero (𝟙_ D.carrier)) :
    IsReduced (End (𝟙_ C.carrier) ⊗[k] End (𝟙_ E.carrier)) := by
  have h := T.isReduced_tensorProduct_end_unit₃ T'
  have hinj : Function.Injective (algebraMap k (End (𝟙_ D.carrier))) := by
    have : Nontrivial (End (𝟙_ D.carrier)) :=
      ⟨⟨𝟙 _, 0, fun h0 => hD ((IsZero.iff_id_eq_zero _).2 h0)⟩⟩
    exact (algebraMap k (End (𝟙_ D.carrier))).injective
  let φ : End (𝟙_ C.carrier) ⊗[k] End (𝟙_ E.carrier) →ₐ[k]
      End (𝟙_ C.carrier) ⊗[k] (End (𝟙_ D.carrier) ⊗[k] End (𝟙_ E.carrier)) :=
    Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := End (𝟙_ C.carrier))
      (Algebra.TensorProduct.includeRight (R := k) (A := End (𝟙_ D.carrier))
        (B := End (𝟙_ E.carrier))).toLinearMap
      (Algebra.TensorProduct.includeRight_injective hinj)
  exact isReduced_of_injective φ.toRingHom hφ

end FinTensorCat

namespace CommModules

open FinTensorCat

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S]

/-- The scalars of a commutative `k`-algebra `S` act on the unit object of the category of
finitely generated `S`-modules, the module `S`: a homomorphism of `k`-algebras from `S` to
the endomorphisms of the unit object. -/
noncomputable def unitEndAlgHom : S →ₐ[k] End (𝟙_ (FGModuleCat.{w} S)) where
  toFun a := a • 𝟙 (𝟙_ (FGModuleCat.{w} S))
  map_one' := one_smul S _
  map_mul' a b := by
    rw [End.mul_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      mul_comm]
  map_zero' := zero_smul S _
  map_add' a b := add_smul a b _
  commutes' c := by
    have h : algebraMap k (End (𝟙_ (FGModuleCat.{w} S))) c = c • 𝟙 (𝟙_ (FGModuleCat.{w} S)) :=
      Algebra.algebraMap_eq_smul_one c
    rw [h]
    exact (smul_hom_eq k S c (𝟙 (𝟙_ (FGModuleCat.{w} S)))).symm

/-- The value at `1` of the endomorphism of the unit object given by a scalar is the
scalar. -/
theorem unitEndAlgHom_apply_one (a : S) :
    (unitEndAlgHom k S a).hom.hom (1 : S) = a :=
  mul_one a

/-- The action of the scalars on the unit object is injective. -/
theorem unitEndAlgHom_injective : Function.Injective (unitEndAlgHom k S) := fun a b h => by
  rw [← unitEndAlgHom_apply_one k S a, ← unitEndAlgHom_apply_one k S b, h]

variable [Module.Finite k S] [IsSemisimpleRing S]

/-- If some finite tensor category is presented as a product `Mod_S ⊠ P`, where `Mod_S` is
the finite tensor category of modules over a commutative semisimple finite-dimensional
`k`-algebra `S`, and `P` as a product `D ⊠ Mod_S` in which the unit object of `D` is not
zero, then the ring `S ⊗[k] S` is reduced. -/
theorem isReduced_tensorProduct_of_product {D P W : FinTensorCat.{w, w, w + 1} k}
    (T : Product (commAlg k S) P W) (T' : Product D (commAlg k S) P)
    (hD : ¬ IsZero (𝟙_ D.carrier)) : IsReduced (S ⊗[k] S) := by
  have h : IsReduced (End (𝟙_ (FGModuleCat.{w} S)) ⊗[k] End (𝟙_ (FGModuleCat.{w} S))) :=
    T.isReduced_tensorProduct_end_unit_outer T' hD
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (unitEndAlgHom k S) (unitEndAlgHom k S)).toRingHom
    (TensorProduct.map_injective_of_flat_flat (unitEndAlgHom k S).toLinearMap
      (unitEndAlgHom k S).toLinearMap (unitEndAlgHom_injective k S)
      (unitEndAlgHom_injective k S))

end CommModules

end TensorCat
