/-
A semisimple C*-tensor category with a monoidal auto-equivalence that is not isomorphic to a
unitary one.
-/
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.PositiveTwist
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.UnitaryEquivalence

/-!
# The positive factor of the polar decomposition cannot be omitted

The category of finite-dimensional `ℤ × ℤ`-graded Hilbert spaces is a semisimple C*-tensor
category with duals, simple unit and infinitely many simple objects, and its twist by the
positive 2-cocycle `exp (a₁ b₂)` is a linear monoidal auto-equivalence that is not monoidally
isomorphic to a unitary monoidal equivalence
(`TensorCat.exists_semisimpleCStarTensor_equivalence_not_unitary`).
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- For every group, `Vec_G^ω` over the complex numbers is a semisimple C*-category. -/
theorem isSemisimpleCStarCategory : IsSemisimpleCStarCategory (VecG ℂ ω) :=
  have := (isTensor (k := ℂ) (ω := ω)).toIsLocallyFinite
  have := isSemisimple ω
  have := isCStarCat ω
  IsSemisimpleCStarCategory.of_isCStarCat _

/-- For every group and every 3-cocycle of absolute value one, `Vec_G^ω` over the complex
numbers is a C*-tensor category. -/
theorem isCStarTensorCategory [IsUnitaryCocycle ω] : IsCStarTensorCategory (VecG ℂ ω) :=
  { (isSemisimpleCStarCategory ω).toIsCStarCategory with
    monoidalPreadditive := inferInstance
    monoidalLinear := inferInstance
    dagger_tensorHom := adjoint_tensorHom
    dagger_associator := adjoint_associator_hom
    dagger_leftUnitor := adjoint_leftUnitor_hom
    dagger_rightUnitor := adjoint_rightUnitor_hom }

end VecG

open VecG in
/-- Some semisimple C*-tensor category with duals, simple unit and infinitely many simple objects
has a linear monoidal auto-equivalence that is monoidally isomorphic to no unitary monoidal
equivalence. -/
theorem exists_semisimpleCStarTensor_equivalence_not_unitary :
    ∃ (C' : Type 1) (_ : Category.{0} C') (_ : Preadditive C') (_ : Linear ℂ C')
      (_ : MonoidalCategory C') (_ : DaggerCategory C'),
      IsCStarTensorCategory C' ∧ IsSemisimpleCStarCategory C' ∧ IsTensor ℂ C' ∧
        Infinite (SimpleClass C') ∧
        ∃ (F : C' ⥤ C') (_ : F.Monoidal), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
          ∀ (G : C' ⥤ C') [G.Monoidal] (η : F ≅ G),
            IsUnitaryMonoidalEquivalence G → ¬ NatTrans.IsMonoidal η.hom := by
  let := relabelMonoidal latticeTwist latticeTwist_cocycle
  refine ⟨VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ℤ × ℤ)) ℂˣ), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, isCStarTensorCategory 1,
    isSemisimpleCStarCategory 1, isTensor, ?_, relabel 1, inferInstance,
    IsTensorFunctor.of_isEquivalence _, inferInstance, ?_⟩
  · exact Infinite.of_injective _ (simpleClassEquiv ℂ _).injective
  · intro G _ η hG
    exact not_iso_isUnitaryMonoidalFunctor_latticeTwist G hG.2.2.1 η

end TensorCat
