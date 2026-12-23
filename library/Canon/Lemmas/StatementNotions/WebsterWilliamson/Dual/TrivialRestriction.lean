import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Exact
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Restrictions of a constant sheaf for the trivial topology

For the trivial topology, the restriction of a constant sheaf to an object, extended by zero, is not
zero.

## Main definitions and results

* `WebsterWilliamson.trivialConstant R`: the constant sheaf for the trivial topology.
* `WebsterWilliamson.not_isZero_derivedRestriction_trivialConstant`
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite TensorProduct
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] (R : Type) [CommRing R]

/-- The constant sheaf for the trivial topology. -/
def trivialConstant : Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{0} R) :=
  ⟨(Functor.const _).obj (.of R R), Presheaf.isSheaf_bot _⟩

variable [EssentiallySmall.{0} C] (X : C)

theorem not_isZero_extendedRestriction_trivialConstant [Nontrivial R] :
    ¬ IsZero (((extendedRestriction ⊥ R).obj X).obj (trivialConstant R)) := by
  intro h
  let P := (yoneda.obj X ⋙ ModuleCat.free R) ⊗ (trivialConstant (C := C) R).obj
  have := isIso_toSheafify (⊥ : GrothendieckTopology C) (P := P) (Presheaf.isSheaf_bot _)
  have h₁ : IsZero (P.obj (op X)) :=
    ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op X)).map_isZero h).of_iso
      ((asIso (toSheafify ⊥ P)).app (op X))
  let f : ((X ⟶ X) →₀ R) ⊗[R] R →ₗ[R] R :=
    TensorProduct.lift (Finsupp.lsum R fun _ ↦ LinearMap.id.smulRight LinearMap.id)
  have h₂ : f (Finsupp.single (𝟙 X) 1 ⊗ₜ[R] 1) = 1 := by simp [f]
  have h₃ := congr($(h₁.eq_zero_of_src (ModuleCat.ofHom f))
    (Finsupp.single (𝟙 X) 1 ⊗ₜ[R] (1 : R)))
  exact one_ne_zero (h₂.symm.trans h₃)

variable [HasDerivedCategory (Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{0} R))]

/-- The derived restriction of the constant sheaf to an object is a sheaf in degree zero. -/
def derivedRestrictionTrivialConstantIso : ((extendedRestriction ⊥ R).obj X).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (trivialConstant R)) ≅
    (Plus.singleFunctor _ 0).obj (((extendedRestriction ⊥ R).obj X).obj (trivialConstant R)) :=
  (singlePlusIso ((extendedRestriction ⊥ R).obj X)).app (trivialConstant R)

instance : (((extendedRestriction ⊥ R).obj X).mapDerivedPlus.obj
    ((Plus.singleFunctor _ 0).obj (trivialConstant R))).IsGE 0 :=
  Plus.TStructure.t.isGE_of_iso (derivedRestrictionTrivialConstantIso R X).symm 0

/-- The derived restriction of the constant sheaf to an object is not zero. -/
theorem not_isZero_derivedRestriction_trivialConstant [Nontrivial R] :
    ¬ IsZero (((extendedRestriction ⊥ R).obj X).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (trivialConstant R))) := fun h ↦
  not_isZero_extendedRestriction_trivialConstant R X (((Plus.homologyFunctor _ 0).map_isZero
    (h.of_iso (derivedRestrictionTrivialConstantIso R X).symm)).of_iso
      ((singleFunctorCompHomologyFunctorIso _ 0).symm.app _))

end WebsterWilliamson
