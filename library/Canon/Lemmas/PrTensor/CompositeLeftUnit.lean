/-
The left unit of the composition of central algebras.
-/
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.TwistedLeftAction

/-!
# The left unit of the composition of central algebras

For a composite `E` of a regular central algebra of `A₁` and an `A₁`–`A₂`-central algebra `C`, the
monoidal functor `c ↦ 𝟙 ⊠ c` from `C` to `E` is an equivalence that carries the central functor of
`C` to that of `E`.

* `PrTensor.CentralAlg.Composite.unitFunctor c`: the functor `c ↦ 𝟙 ⊠ c` to a composite.
* `PrTensor.CentralAlg.Composite.isEquivalence_unitFunctor`: the left unit law.
* `PrTensor.CentralAlg.Composite.nonempty_functor_unitFunctor_iso`: its compatibility with the
  central functors.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace CentralAlg

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] Regular.leftFunctorMonoidal Regular.rightFunctorMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ : BrTensCat k}

/-- The left action `a ⊙ₗ c = F (a ⊠ 𝟙) ⊗ c` of `A₁` on an `A₁`–`A₂`-central algebra is
cocontinuous and linear in each variable. -/
theorem leftAction_isCocontinuousBilinear (C : CentralAlg A₁ A₂) :
    IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A₁.carrier C.carrier) := by
  obtain ⟨hl, hr⟩ := C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hF : IsCocontinuousLinear k (C.left ⋙ Center.forget C.carrier) :=
    PrTensorLemmas.isCocontinuousLinear_of_iso k
      (NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f
        exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (C.isCocontinuousBilinear.2 (𝟙_ A₂.carrier))
  refine ⟨fun a => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_ (hl (C.left.obj a).1),
    fun c => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_ (hF.comp k (hr c))⟩
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The action functor `(a, c) ↦ F_C (a ⊠ 𝟙) ⊗ c` of a central algebra `C`, balanced for the right
action of `A₁` on a regular central algebra. -/
noncomputable abbrev leftUnitBalanced (C : CentralAlg A₁ A₂) (R : Regular A₁) :
    TensorCat.BalancedFunctor k A₁.carrier R.toCentralAlg.carrier C.carrier C.carrier :=
  PrTensorLemmas.twistedOfLeftAction R.rightFunctor R.rightFunctorIso
    R.rightFunctorIso_isMonoidal C.leftAction_isCocontinuousBilinear.isRightExactBilinear

/-- The balanced action functor exhibits a central algebra `C` as the relative Deligne–Kelly tensor
product of a regular central algebra and `C`. -/
theorem isRelativeDeligneKellyProduct_leftUnitBalanced (C : CentralAlg A₁ A₂) (R : Regular A₁) :
    IsRelativeDeligneKellyProduct k (C.leftUnitBalanced R) :=
  PrTensorLemmas.isRelativeDeligneKellyProduct_twistedOfLeftAction R.rightFunctor
    R.rightFunctorIso R.rightFunctorIso_isMonoidal C.toTensCat.isPrTensor.locallyPresentable
    C.leftAction_isCocontinuousBilinear

attribute [local instance] Composite.monoidal

/-- The functor `c ↦ 𝟙 ⊠ c` from `C` to a composite of a central algebra `R` and `C`. -/
noncomputable abbrev Composite.unitFunctor {B : CentralAlg A₁ A₁} {C E : CentralAlg A₁ A₂}
    (c : Composite B C E) : C.carrier ⥤ E.carrier :=
  Prod.sectR (𝟙_ B.carrier) C.carrier ⋙ Functor.uncurry.obj c.balanced.functor

/-- The functor `c ↦ 𝟙 ⊠ c` to a composite is monoidal. -/
@[instance_reducible]
noncomputable def Composite.unitFunctorMonoidal {B : CentralAlg A₁ A₁} {C E : CentralAlg A₁ A₂}
    (c : Composite B C E) : c.unitFunctor.Monoidal :=
  inferInstance

/-- The functor `c ↦ 𝟙 ⊠ c` is the functor `(b, c) ↦ b ⊠ c` at the unit object. -/
noncomputable def Composite.unitFunctorIso {B : CentralAlg A₁ A₁} {C E : CentralAlg A₁ A₂}
    (c : Composite B C E) : c.unitFunctor ≅ c.balanced.functor.obj (𝟙_ B.carrier) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    change ((c.balanced.functor.map (𝟙 (𝟙_ B.carrier))).app x ≫
      (c.balanced.functor.obj (𝟙_ B.carrier)).map f) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id])

/-- The left unit law for the composition of central algebras: for a composite `E` of a regular
central algebra of `A₁` and an `A₁`–`A₂`-central algebra `C`, the functor `c ↦ 𝟙 ⊠ c` from `C` to
`E` is an equivalence. -/
theorem Composite.isEquivalence_unitFunctor (R : Regular A₁) {C E : CentralAlg A₁ A₂}
    (c : Composite R.toCentralAlg C E) : c.unitFunctor.IsEquivalence := by
  obtain ⟨e, he, ⟨i⟩⟩ := c.isRelativeDeligneKellyProduct.exists_equivalence
    (C.isRelativeDeligneKellyProduct_leftUnitBalanced R)
  have j₂ : c.balanced.functor.obj (𝟙_ A₁.carrier) ⋙ e.functor ≅
      (MonoidalLeftAction.curriedAction A₁.carrier C.carrier).obj (𝟙_ A₁.carrier) :=
    (TensorCat.BalancedFunctor.functorIso i).app (𝟙_ A₁.carrier)
  have j₃ : (MonoidalLeftAction.curriedAction A₁.carrier C.carrier).obj (𝟙_ A₁.carrier) ≅
      𝟭 C.carrier :=
    NatIso.ofComponents (fun x => λₗ[A₁.carrier] x)
      (fun f => (MonoidalLeftAction.actionUnitIso_hom_naturality f).symm)
  have : (c.unitFunctor ⋙ e.functor).IsEquivalence :=
    Functor.isEquivalence_of_iso
      (Functor.isoWhiskerRight c.unitFunctorIso e.functor ≪≫ j₂ ≪≫ j₃).symm
  exact Functor.isEquivalence_of_comp_right _ e.functor

/-- The left unit law for the composition of central algebras, the central functors: for a
composite `E` of a regular central algebra of `A₁` and a central algebra `C`, the equivalence
`c ↦ 𝟙 ⊠ c` carries the central functor of `C` to that of `E`. -/
theorem Composite.nonempty_functor_unitFunctor_iso (R : Regular A₁) {C E : CentralAlg A₁ A₂}
    (c : Composite R.toCentralAlg C E) (p : A₁.carrier × A₂.bop.carrier) :
    Nonempty (c.unitFunctor.obj (C.functor.obj p).1 ≅ (E.functor.obj p).1) := by
  have e₁ : (C.functor.obj p).1 ≅ (C.left.obj p.1).1 ⊗ (C.right.obj p.2).1 :=
    (Center.forget C.carrier).mapIso ((PrTensorLemmas.prodSectIso C.functor).symm.app p)
  have e₂ := c.balanced.balancing (𝟙_ A₁.carrier) p.1 (C.right.obj p.2).1
  have e₃ : 𝟙_ A₁.carrier ⊗ R.rightFunctor.obj p.1 ≅ (R.toCentralAlg.left.obj p.1).1 :=
    λ_ _ ≪≫ R.rightFunctorIso.app p.1 ≪≫ (R.leftFunctorIso.app p.1).symm
  exact ⟨(c.balanced.functor.obj (𝟙_ A₁.carrier)).mapIso e₁ ≪≫ e₂.symm ≪≫
    (c.balanced.functor.mapIso e₃).app _ ≪≫ c.centralIso.app p⟩

end CentralAlg

end PrTensor
