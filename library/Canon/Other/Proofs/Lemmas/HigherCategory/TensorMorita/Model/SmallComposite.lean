import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeTensorLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Code
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CompositeTransport

/-!
# Relative tensor products in coded categories

A relative tensor product whose target is the lift of a coded category by one universe gives one
whose target is the coded category. Every relative tensor product of finite categories therefore
has a code.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.2.17.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

/-- An equivalence that is additive and linear is right exact linear. -/
theorem isRightExactLinear_of_isEquivalence {k : Type w} [CommRing k] {X : Type u₁}
    [Category.{v₁} X] [Preadditive X] [Linear k X] {Y : Type u₂} [Category.{v₂} Y] [Preadditive Y]
    [Linear k Y] (F : X ⥤ Y) [F.Additive] [F.Linear k] [F.IsEquivalence] :
    IsRightExactLinear k F :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable {k : Type w} [Field k]

theorem FiniteCode.isRightExactLinear_down (A : FiniteCode k) : IsRightExactLinear k A.down :=
  isRightExactLinear_of_isEquivalence _

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {A : FiniteCode k} {B : BalancedFunctor k C M N A.Carrier}

/-- A relative tensor product into the lift of a code gives one into the code. -/
theorem BalancedFunctor.IsRelativeTensor.postcompObj_down (hB : B.IsRelativeTensor) :
    (B.postcompObj ⟨A.down, A.isRightExactLinear_down⟩).IsRelativeTensor := fun L _ _ _ ↦
  B.postcompObj_postcomp_isEquivalence ⟨A.down, A.isRightExactLinear_down⟩ L
    (B.postcomp_isEquivalence_of_universeLift L (hB (UniverseLift.{w + 1, 0} L)))

/-- Finite module categories on either side of a finite rigid category have a relative tensor
product in a coded category. -/
theorem exists_code_isRelativeTensor (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [IsFiniteCategory k C]
    (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
    [IsFiniteCategory k M]
    (N : Type u₃) [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [IsFiniteCategory k N]
    (hM : ∀ m : M, IsRightExactLinear k (MonoidalRightAction.actionLeft C m))
    (hM' : ∀ c : C, IsRightExactLinear k (MonoidalRightAction.actionRight M c))
    (hN : ∀ c : C, IsRightExactLinear k (MonoidalLeftAction.actionLeft N c)) :
    ∃ (A : FiniteCode k) (Φ : BalancedFunctor k C M N A.Obj), Φ.IsRelativeTensor := by
  have : ∀ m : M, (MonoidalRightAction.actionLeft C m).Additive := fun m ↦ (hM m).additive
  have : ∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms := fun m ↦ by
    have := (hM m).preservesFiniteColimits
    infer_instance
  have : ∀ c : C, (MonoidalRightAction.actionRight M c).Additive := fun c ↦ (hM' c).additive
  have : ∀ c : C, (MonoidalRightAction.actionRight M c).Linear k := fun c ↦ (hM' c).linear
  have : ∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive := fun c ↦ (hN c).additive
  have : ∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k := fun c ↦ (hN c).linear
  obtain ⟨P, _, _, _, hP, Φ, hΦ⟩ := exists_isRelativeTensor k C M N
  obtain ⟨A, e, hadd, hlin⟩ := FiniteCode.exists_equivalence k P
  let E : A.Carrier ≌ P := A.carrierEquivalence.trans e
  have : E.functor.Additive := inferInstanceAs (A.down ⋙ e.functor).Additive
  have : E.functor.Linear k := inferInstanceAs ((A.down ⋙ e.functor).Linear k)
  exact ⟨A, _, (hΦ.postcompObj_isEquivalence
    ⟨E.inverse, isRightExactLinear_of_isEquivalence E.inverse⟩).postcompObj_down⟩

end Canon

end
