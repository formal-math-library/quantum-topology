/-
The canonical regular central algebra structure of a braided tensor category, and a central
algebra as the composite of itself with a regular central algebra.
-/
import Canon.Lemmas.PrTensor.CenterBalancing
import Canon.Lemmas.PrTensor.CenterBalancingBraided
import Canon.Lemmas.PrTensor.CenterCompositeBraiding
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.PrTensor.Central

/-!
# The right unit of the composition of central algebras

* `PrTensor.CentralAlg.Regular.canonical A`: the regular central algebra structure of a
  braided tensor category `A`, with central functor
  `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)`.
* `PrTensor.CentralAlg.Regular.leftFunctor R`, `PrTensor.CentralAlg.Regular.rightFunctor R`:
  the endofunctors `a ↦ F (a ⊠ 𝟙)` and `b ↦ F (𝟙 ⊠ b)` of `A` given by a regular structure,
  with their monoidal structures and their isomorphisms with the identity.
* `PrTensor.CentralAlg.Composite.rightUnit C R`: an `A₁`–`A₂`-central algebra `C` as the
  composite of `C` and a regular central algebra of `A₂`.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace CentralAlg

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

/-- The canonical regular central algebra structure on a braided tensor category `A`, with
central functor `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)`: the tensor product in the Drinfeld
centre of the images of `a` and `b` under the two canonical functors. -/
noncomputable def Regular.canonical (A : BrTensCat k) : Regular A where
  functor := PrTensorLemmas.regularFunctor A.carrier
  monoidal := PrTensorLemmas.regularFunctorMonoidal A.carrier
  isProdBraided := PrTensorLemmas.isProdBraided_regularFunctor A.carrier
  isCocontinuousBilinear :=
    PrTensorLemmas.isCocontinuousBilinear_regularFunctor k A.carrier A.isPrTensor
  leftIso := PrTensorLemmas.sectLCompProdCompTensorIso _ _
  leftIso_isMonoidal :=
    PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)
  rightIso := PrTensorLemmas.sectRCompProdCompTensorIso _ _
  rightIso_isMonoidal :=
    PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso _ _ rfl (fun _ _ => rfl)

variable {A A₁ A₂ : BrTensCat k}

/-- The functor `a ↦ F (a ⊠ 𝟙)` of a regular structure on `A`, as an endofunctor of `A`. -/
noncomputable abbrev Regular.leftFunctor (R : Regular A) : A.carrier ⥤ A.carrier :=
  (Prod.sectL A.carrier (𝟙_ A.bop.carrier) ⋙ R.functor) ⋙ Center.forget A.carrier

/-- The functor `b ↦ F (𝟙 ⊠ b)` of a regular structure on `A`, as an endofunctor of `A`. -/
noncomputable abbrev Regular.rightFunctor (R : Regular A) : A.carrier ⥤ A.carrier :=
  (Prod.sectR (𝟙_ A.carrier) A.bop.carrier ⋙ R.functor) ⋙ Center.forget A.carrier

/-- The endofunctor `a ↦ F (a ⊠ 𝟙)` of a regular structure is monoidal. -/
@[instance_reducible]
noncomputable def Regular.leftFunctorMonoidal (R : Regular A) : R.leftFunctor.Monoidal :=
  letI := R.monoidal
  inferInstance

/-- The endofunctor `b ↦ F (𝟙 ⊠ b)` of a regular structure is monoidal. -/
@[instance_reducible]
noncomputable def Regular.rightFunctorMonoidal (R : Regular A) : R.rightFunctor.Monoidal :=
  letI := R.monoidal
  inferInstance

attribute [local instance] Regular.leftFunctorMonoidal Regular.rightFunctorMonoidal

/-- In a regular structure the endofunctor `a ↦ F (a ⊠ 𝟙)` of `A` is isomorphic to the
identity. -/
noncomputable def Regular.leftFunctorIso (R : Regular A) : R.leftFunctor ≅ 𝟭 A.carrier :=
  PrTensorLemmas.ofBraidedForgetIso R.leftIso

/-- In a regular structure the endofunctor `b ↦ F (𝟙 ⊠ b)` of `A` is isomorphic to the
identity. -/
noncomputable def Regular.rightFunctorIso (R : Regular A) : R.rightFunctor ≅ 𝟭 A.carrier :=
  PrTensorLemmas.ofBraidedForgetIso (C := A.bop.carrier) R.rightIso

/-- The isomorphism of `a ↦ F (a ⊠ 𝟙)` with the identity is monoidal. -/
theorem Regular.leftFunctorIso_isMonoidal (R : Regular A) :
    NatTrans.IsMonoidal R.leftFunctorIso.hom :=
  letI := R.monoidal
  PrTensorLemmas.isMonoidal_ofBraidedForgetIso R.leftIso R.leftIso_isMonoidal

/-- The isomorphism of `b ↦ F (𝟙 ⊠ b)` with the identity is monoidal. -/
theorem Regular.rightFunctorIso_isMonoidal (R : Regular A) :
    NatTrans.IsMonoidal R.rightFunctorIso.hom :=
  letI := R.monoidal
  PrTensorLemmas.isMonoidal_ofBraidedForgetIso (C := A.bop.carrier) R.rightIso
    R.rightIso_isMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

/-- The restriction `b ↦ F (𝟙 ⊠ b)` of the central functor of a central algebra, as a
functor to the algebra, is cocontinuous and linear. -/
theorem isCocontinuousLinear_right_forget (C : CentralAlg A₁ A₂) :
    IsCocontinuousLinear k (C.right ⋙ Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (C.isCocontinuousBilinear.1 (𝟙_ A₁.carrier))

/-- The right action `c ⊙ᵣ a = c ⊗ F (𝟙 ⊠ a)` of `A₂` on an `A₁`–`A₂`-central algebra is
cocontinuous and linear in each variable. -/
theorem rightAction_isCocontinuousBilinear (C : CentralAlg A₁ A₂) :
    IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A₂.carrier C.carrier) :=
  PrTensorLemmas.isCocontinuousBilinear_curriedAction_of_functor k
    (C.right ⋙ Center.forget C.carrier) C.isCocontinuousLinear_right_forget
    C.toTensCat.isPrTensor

/-- The right unit law for the composition of central algebras: an `A₁`–`A₂`-central
algebra `C` is the composite of `C` and a regular central algebra of `A₂`. The functor
`(c, a) ↦ c ⊠ a` is the action `c ⊗ F_C (𝟙 ⊠ a)`, balanced by the associator and the
isomorphism `F_R (a ⊠ 𝟙) ≅ a`, and monoidal through the half-braidings of `C`. -/
noncomputable def Composite.rightUnit (C : CentralAlg A₁ A₂) (R : Regular A₂) :
    Composite C R.toCentralAlg C where
  balanced := PrTensorLemmas.twistedOfRightAction
    R.leftFunctor R.leftFunctorIso
    R.leftFunctorIso_isMonoidal C.rightAction_isCocontinuousBilinear.isRightExactBilinear
  isRelativeDeligneKellyProduct :=
    PrTensorLemmas.isRelativeDeligneKellyProduct_twistedOfRightAction
      R.leftFunctor R.leftFunctorIso
      R.leftFunctorIso_isMonoidal C.toTensCat.isPrTensor.locallyPresentable
      C.rightAction_isCocontinuousBilinear
  monoidal := PrTensorLemmas.actFunctorMonoidal C.right
  balancing_tensor_left c₁ c₂ a d₁ d₂ :=
    PrTensorLemmas.twistedBalancing_tensor_left C.right R.leftFunctor R.leftFunctorIso
      c₁ c₂ a d₁ d₂
  balancing_tensor_right c₁ c₂ a d₁ d₂ :=
    PrTensorLemmas.twistedBalancing_tensor_right C.right R.leftFunctor R.leftFunctorIso
      c₁ c₂ a d₁ d₂ (β_ a d₁) (PrTensorLemmas.braided_sectR C.isProdBraided d₁ a) _
      (PrTensorLemmas.halfBraiding_hom_eq_of_iso A₂.carrier (R.leftIso.app a) d₁)
  centralIso := PrTensorLemmas.centerCentralIso C.left C.right C.functor
    (PrTensorLemmas.prodSectIso C.functor) R.rightFunctor R.rightFunctorIso
  centralIso_isMonoidal := PrTensorLemmas.centerCentralIso_isMonoidal C.left C.right C.functor
    (PrTensorLemmas.prodSectIso C.functor) R.rightFunctor R.rightFunctorIso
    (PrTensorLemmas.isMonoidal_prodSectIso C.functor rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
      C.isProdBraided)
    R.rightFunctorIso_isMonoidal
  centralIso_halfBraiding p c d :=
    PrTensorLemmas.centerCentralIso_halfBraiding C.left C.right C.functor
      (PrTensorLemmas.prodSectIso C.functor) R.rightFunctor R.rightFunctorIso
      (fun a b => congrArg (fun f => f.f)
        (PrTensorLemmas.centralize_sectL_sectR C.isProdBraided a b)) p c d
      (@BraidedCategory.braiding A₂.carrier _ _ _ d p.2)
      (PrTensorLemmas.braided_sectR C.isProdBraided p.2 d) _
      (PrTensorLemmas.halfBraiding_hom_eq_of_iso A₂.carrier (R.rightIso.app p.2) d)

end CentralAlg

end PrTensor
