import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.VectorBasics
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vector spaces as the ind-completion of finite-dimensional vector spaces

The category of all vector spaces over a field is the ind-completion of a finite semisimple
category and, with the tensor product, a cocomplete fusion category. Its compact objects are the
finite-dimensional spaces.
-/

universe w

namespace Canon

open CategoryTheory Limits MonoidalCategory

variable {k : Type w} [Field k]

namespace VectorSpaces

instance isIndFiniteSemisimple : IsIndFiniteSemisimple k (ModuleCat.{w} k) where
  hasCoproducts := inferInstance
  finite_simpleClass :=
    have : Subsingleton (SimpleClass (ModuleCat.{w} k)) := ⟨fun a b ↦
      Quotient.inductionOn₂ a b fun S T ↦ Quotient.sound <|
        have := S.2
        have := T.2
        ⟨(nonempty_iso_self S.1).some.symm ≪≫ (nonempty_iso_self T.1).some⟩⟩
    inferInstance
  finiteDimensional_hom S T _ _ := by
    obtain ⟨a⟩ := nonempty_iso_self S
    obtain ⟨b⟩ := nonempty_iso_self T
    have : Module.Finite k (ModuleCat.of k k ⟶ ModuleCat.of k k) :=
      (inferInstance : Module.Finite k (k →ₗ[k] k)).equiv
        (ModuleCat.homLinearEquiv (M := ModuleCat.of k k) (N := ModuleCat.of k k) (S := k)).symm
    exact Module.Finite.equiv (Linear.homCongr k a b)
  isFinitelyPresentable_simple S _ := by
    obtain ⟨a⟩ := nonempty_iso_self S
    have : Fact (Cardinal.aleph0.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
    have := isFinitelyPresentable_self (k := k)
    exact isCardinalPresentable_of_iso a _
  exists_simple_cofan X := by
    let b := Module.Basis.ofVectorSpace k X
    exact ⟨Module.Basis.ofVectorSpaceIndex k X, fun _ ↦ ModuleCat.of k k, basisCofan b,
      fun _ ↦ simple_self, ⟨isColimitBasisCofan b⟩, ⟨Iso.refl _⟩⟩

/-- A compact vector space is finite-dimensional. -/
theorem finite_of_isFinitelyPresentable (X : ModuleCat.{w} k) [IsFinitelyPresentable.{w} X] :
    Module.Finite k X := by
  have := isFinitelyPresentable_self (k := k)
  have := IsIndFiniteSemisimple.finite_hom k X (ModuleCat.of k k)
  have : Module.Finite k (Module.Dual k X) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (M := X) (N := ModuleCat.of k k) (S := k))
  exact (Module.finite_dual_iff k).1 this

/-- A finite-dimensional vector space is compact. -/
theorem isFinitelyPresentable_of_finite (X : ModuleCat.{w} k) [Module.Finite k X] :
    IsFinitelyPresentable.{w} X := by
  let b := Module.Basis.ofVectorSpace k X
  have : Finite (Module.Basis.ofVectorSpaceIndex k X) := Module.Finite.finite_basis b
  exact (IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k X).2
    ⟨_, ‹_›, fun _ ↦ ModuleCat.of k k, basisCofan b, fun _ ↦ simple_self,
      ⟨isColimitBasisCofan b⟩, ⟨Iso.refl _⟩⟩

/-- A finite-dimensional vector space and its dual space form an exact pairing. -/
@[instance_reducible]
noncomputable def exactPairing (V : FGModuleCat.{w} k) :
    ExactPairing V.obj (FGModuleCat.FGModuleCatDual k V).obj where
  coevaluation' := (η_ V (FGModuleCat.FGModuleCatDual k V)).hom
  evaluation' := (ε_ V (FGModuleCat.FGModuleCatDual k V)).hom
  coevaluation_evaluation' :=
    congrArg (fun f ↦ f.hom) (ExactPairing.coevaluation_evaluation V
      (FGModuleCat.FGModuleCatDual k V))
  evaluation_coevaluation' :=
    congrArg (fun f ↦ f.hom) (ExactPairing.evaluation_coevaluation V
      (FGModuleCat.FGModuleCatDual k V))

instance isIndFusionCategory : IsIndFusionCategory k (ModuleCat.{w} k) where
  preservesColimits_tensorLeft X := (ihom.adjunction X).leftAdjoint_preservesColimits
  preservesColimits_tensorRight X :=
    have := (ihom.adjunction X).leftAdjoint_preservesColimits
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  hasDuals_of_compact X hX := by
    have := finite_of_isFinitelyPresentable X
    let e := exactPairing (k := k) ⟨X, this⟩
    exact ⟨⟨{ leftDual := (FGModuleCat.FGModuleCatDual k ⟨X, this⟩).obj
              exact := BraidedCategory.exactPairing_swap X _ }⟩,
      ⟨{ rightDual := _, exact := e }⟩⟩
  simple_unit := simple_self
  end_unit f := ⟨f.hom (1 : k), by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp⟩

end VectorSpaces

end Canon
