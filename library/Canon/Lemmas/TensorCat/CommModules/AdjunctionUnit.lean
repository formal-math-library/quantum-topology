/-
The unit of the adjunction between the bimodule categories of modules over a commutative
algebra, read in the two directions.
-/
import Canon.Lemmas.TensorCat.CommModules.RelAssocObj
import Canon.Lemmas.TensorCat.CommModules.RelScalars
import Canon.Lemmas.TensorCat.CommModules.UnitInduced

/-!
# The unit of the adjunction of a commutative algebra

Let `S` and `T` be commutative semisimple finite-dimensional algebras over a field `k` and
`A` a commutative finite-dimensional algebra over both. The modules over `A` form a
1-morphism `commBimod k S T A` from `commAlg k S` to `commAlg k T` and a 1-morphism
`commBimod k T S A` in the other direction; their composite is the bimodule category
`relBimod k S T S A A` of modules over `A ⊗[T] A`.

* `mulObj k T A`: the algebra `A`, as a module over `A ⊗[T] A` through the multiplication.
* `unitFunctor k S T A`: the functor `X ↦ A ⊗[S] X` from `S`-modules to modules over
  `A ⊗[T] A`.
* `adjUnit k S T A`: this functor as a 2-morphism from the identity bimodule category of
  `commAlg k S` to `relBimod k S T S A A`, the unit of the adjunction.
* `adjUnitLeft k S T A`, `isInduced_adjUnitLeft`: the 2-morphism `m ↦ A ⊗[S] m` from
  `commBimod k S T A` to the triple composite, induced by the unit and the identity.
* `adjUnitRight k S T A`, `isInduced_adjUnitRight`: the 2-morphism `g ↦ g ⊗[S] A` from
  `commBimod k T S A` to the triple composite, induced by the identity and the unit.
-/

open CategoryTheory MonoidalCategory TensorProduct

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.FiniteModules (restrictFunctor)

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule

section MulObj

variable (k : Type w) [Field k] (T : Type w) [CommRing T] [Algebra k T] (A : Type w)
  [CommRing A] [Algebra k A] [Module.Finite k A] [Algebra T A] [IsScalarTower k T A]

/-- A commutative algebra `A` over a commutative ring `T`, as a module over `A ⊗[T] A`
through the multiplication: `(a ⊗ b) • x = a * b * x`. -/
noncomputable def mulObj : FGModuleCat.{w} (A ⊗[T] A) :=
  haveI : Module.Finite k (A ⊗[T] A) := finite_relTensorRing k T
  (restrictFunctor k ((Algebra.TensorProduct.lmul' T (S := A)).restrictScalars k)).obj
    (FGModuleCat.of A A)

/-- An element of `A`, as an element of the module `A` over `A ⊗[T] A`. -/
def mulObj.mk (x : A) : mulObj k T A := x

/-- The action of a pure tensor on the module `A` over `A ⊗[T] A`. -/
theorem mulObj_tmul_smul (a b x : A) :
    (a ⊗ₜ[T] b : A ⊗[T] A) • mulObj.mk k T A x = mulObj.mk k T A (a * b * x) :=
  rfl

/-- The two factors of `A ⊗[T] A` act in the same way on the module `A`. -/
theorem mulObj_tmul_smul_comm (a b x : A) :
    (a ⊗ₜ[T] b : A ⊗[T] A) • mulObj.mk k T A x = (b ⊗ₜ[T] a : A ⊗[T] A) • mulObj.mk k T A x := by
  rw [mulObj_tmul_smul, mulObj_tmul_smul, mul_comm a b]

end MulObj

section Unit

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A]
  [Algebra S A] [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- The functor `X ↦ A ⊗[S] X` from the modules over `S` to the modules over `A ⊗[T] A`, for
a commutative algebra `A` over `S` and `T`: the action of the `S`-modules on the module `A`
over `A ⊗[T] A`, with `S` acting through the first factor. -/
noncomputable def unitFunctor : FGModuleCat.{w} S ⥤ FGModuleCat.{w} (A ⊗[T] A) :=
  (MonoidalLeftAction.curriedAction (commAlg k S).carrier
    (relBimod k S T S A A).carrier).flip.obj (mulObj k T A)

omit [Module.Finite k T] [IsSemisimpleRing T] in
/-- The functor `X ↦ A ⊗[S] X` is additive, linear and right exact. -/
theorem isRightExactLinear_unitFunctor : IsRightExactLinear k (unitFunctor k S T A) :=
  (relBimod k S T S A A).leftAction_bilinear.2 (mulObj k T A)

omit [Module.Finite k T] [IsSemisimpleRing T] in
/-- The value of the functor `X ↦ A ⊗[S] X` on an `S`-module. -/
theorem unitFunctor_obj (X : FGModuleCat.{w} S) :
    (unitFunctor k S T A).obj X = actObj S (mulObj k T A) X :=
  rfl

/-- The unit of the adjunction between the 1-morphisms `commBimod k S T A` and
`commBimod k T S A` of a commutative algebra `A` over `S` and `T`: the functor
`X ↦ A ⊗[S] X`, as a 2-morphism from the identity bimodule category of `commAlg k S` to the
bimodule category of modules over `A ⊗[T] A`. -/
noncomputable def adjUnit : FinBimodCat.regular (commAlg k S) ⟶ relBimod k S T S A A :=
  homOfScalar k (unitFunctor k S T A) (isRightExactLinear_unitFunctor k S T A)
    (fun (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) X =>
      actObj_hom_ext S fun a x =>
      (congrArg (fun y => actObj.tmul S a y) (leftScalar_regular_apply k S e X x)).trans
        ((TensorProduct.smul_tmul (e.hom.hom (1 : S)) a x).symm.trans
          (leftScalar_relBimod_apply k S T S A A e ((unitFunctor k S T A).obj X)
            (actObj.tmul S a x)).symm))
    (fun (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) X =>
      actObj_hom_ext S fun a x =>
      (congrArg (fun y => actObj.tmul S a y) (rightScalar_regular_apply k S e X x)).trans
        ((TensorProduct.smul_tmul (e.hom.hom (1 : S)) a x).symm.trans
          ((congrArg (fun y => actObj.tmul S y x)
            (mulObj_tmul_smul_comm k T A (algebraMap S A (e.hom.hom (1 : S))) 1 a)).trans
              (rightScalar_relBimod_apply k S T S A A e ((unitFunctor k S T A).obj X)
                (actObj.tmul S a x)).symm)))

end Unit

section UnitLeft

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A]
  [Algebra S A] [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- The functor `m ↦ A ⊗[S] m` from the modules over `A` to the modules over
`A ⊗[T] (A ⊗[S] A)`: the composite of the module `A` over `A ⊗[T] A` with a module over
`A`. -/
noncomputable def unitLeftFunctor : FGModuleCat.{w} A ⥤ FGModuleCat.{w} (A ⊗[T] (A ⊗[S] A)) :=
  (relAssocComposite k S T S T A A A).functor.functor.obj (mulObj k T A)

/-- The functor `m ↦ A ⊗[S] m` is additive, linear and right exact. -/
theorem isRightExactLinear_unitLeftFunctor : IsRightExactLinear k (unitLeftFunctor k S T A) :=
  (relAssocComposite k S T S T A A A).functor.isRightExactBilinear.1 (mulObj k T A)

/-- The functor `m ↦ A ⊗[S] m`, as a 2-morphism from the modules over `A` to the modules over
`A ⊗[T] (A ⊗[S] A)`: the unit of the adjunction on the first factor of the composite of the
identity bimodule category with `commBimod k S T A`. -/
noncomputable def adjUnitLeft : commBimod k S T A ⟶ relAssocBimod k S T S T A A A :=
  homOfScalar k (unitLeftFunctor k S T A) (isRightExactLinear_unitLeftFunctor k S T A)
    (fun (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) _ =>
      relAssocObj.hom_ext k T S fun x y =>
        (relAssocObj.smul_tmul k T S (e.hom.hom (1 : S)) x y).symm.trans
          ((congrArg (fun z => relAssocObj.tmul k T S z y)
            (mulObj_tmul_smul_comm k T A 1 (algebraMap S A (e.hom.hom (1 : S))) x)).trans
            ((relAssocObj.tmul_one_one_smul_tmul k T S (algebraMap S A (e.hom.hom (1 : S)))
              x y).symm.trans
              (leftScalar_relAssocBimod_apply k S T S T A A A e _
                (relAssocObj.tmul k T S x y)).symm)))
    (fun (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T)) _ =>
      relAssocObj.hom_ext k T S fun x y =>
        (relAssocObj.one_one_tmul_smul_tmul k T S (algebraMap T A (e.hom.hom (1 : T)))
          x y).symm.trans
          (rightScalar_relAssocBimod_apply k S T S T A A A e _
            (relAssocObj.tmul k T S x y)).symm)

/-- The 2-morphism `adjUnitLeft` is the one induced on the composites by the unit of the
adjunction and the identity of `commBimod k S T A`: it relates the unit law of
`commBimod k S T A` with the composite `relAssocComposite`. -/
theorem isInduced_adjUnitLeft :
    (FinBimodCat.Composite.leftUnit (commBimod k S T A)).IsInduced
      (relAssocComposite k S T S T A A A) (adjUnit k S T A) (𝟙 _) (adjUnitLeft k S T A) :=
  isInduced_leftUnit_of_natIso k (relAssocComposite k S T S T A A A) (adjUnit k S T A)
    (adjUnitLeft k S T A)
    ((relAssocComposite k S T S T A A A).functor.functor.mapIso
      (actUnitIso S (mulObj k T A)).symm)

end UnitLeft

section UnitRight

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] (T : Type w) [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T] (A : Type w) [CommRing A] [Algebra k A] [Module.Finite k A]
  [Algebra S A] [IsScalarTower k S A] [Algebra T A] [IsScalarTower k T A]

/-- The functor `g ↦ g ⊗[S] A` from the modules over `A` to the modules over
`A ⊗[S] (A ⊗[T] A)`: the composite of a module over `A` with the module `A` over
`A ⊗[T] A`. -/
noncomputable def unitRightFunctor : FGModuleCat.{w} A ⥤ FGModuleCat.{w} (A ⊗[S] (A ⊗[T] A)) :=
  (relAssocCompositeRight k T S T S A A A).functor.functor.flip.obj (mulObj k T A)

/-- The functor `g ↦ g ⊗[S] A` is additive, linear and right exact. -/
theorem isRightExactLinear_unitRightFunctor :
    IsRightExactLinear k (unitRightFunctor k S T A) :=
  (relAssocCompositeRight k T S T S A A A).functor.isRightExactBilinear.2 (mulObj k T A)

/-- The functor `g ↦ g ⊗[S] A`, as a 2-morphism from the modules over `A` to the modules over
`A ⊗[S] (A ⊗[T] A)`: the unit of the adjunction on the second factor of the composite of
`commBimod k T S A` with the identity bimodule category. -/
noncomputable def adjUnitRight : commBimod k T S A ⟶ relAssocBimod k T S T S A A A :=
  homOfScalar k (unitRightFunctor k S T A) (isRightExactLinear_unitRightFunctor k S T A)
    (fun (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T)) g =>
      relTensorObj_hom_ext S fun y a =>
        (congrArg (fun z => relTensorObj.tmul S z a)
          (leftScalar_commBimod_apply k T S A e g y)).trans
          ((congrArg (fun z => relTensorObj.tmul S (algebraMap T A (e.hom.hom (1 : T)) • y) z)
            (one_smul (A ⊗[T] A) a).symm).trans
            (leftScalar_relAssocBimod_apply k T S T S A A A e _
              (relTensorObj.tmul S y a)).symm))
    (fun (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) g =>
      relTensorObj_hom_ext S fun y a =>
        (congrArg (fun z => relTensorObj.tmul S z a)
          (rightScalar_commBimod_apply k T S A e g y)).trans
          ((TensorProduct.smul_tmul (e.hom.hom (1 : S)) y a).trans
            ((congrArg (fun z => relTensorObj.tmul S y z)
              (mulObj_tmul_smul_comm k T A (algebraMap S A (e.hom.hom (1 : S))) 1 a)).trans
              ((congrArg (fun z => relTensorObj.tmul S z
                (((1 : A) ⊗ₜ[T] algebraMap S A (e.hom.hom (1 : S)) : A ⊗[T] A) • a))
                (one_smul A y).symm).trans
                (rightScalar_relAssocBimod_apply k T S T S A A A e _
                  (relTensorObj.tmul S y a)).symm))))

/-- The 2-morphism `adjUnitRight` is the one induced on the composites by the identity of
`commBimod k T S A` and the unit of the adjunction: it relates the unit law of
`commBimod k T S A` with the composite `relAssocCompositeRight`. -/
theorem isInduced_adjUnitRight :
    (FinBimodCat.Composite.rightUnit (commBimod k T S A)).IsInduced
      (relAssocCompositeRight k T S T S A A A) (𝟙 _) (adjUnit k S T A) (adjUnitRight k S T A) :=
  isInduced_rightUnit_of_natIso k (relAssocCompositeRight k T S T S A A A) (adjUnit k S T A)
    (adjUnitRight k S T A)
    ((relAssocCompositeRight k T S T S A A A).functor.functor.flip.mapIso
      (actUnitIso S (mulObj k T A)).symm)

end UnitRight

end TensorCat.CommModules
