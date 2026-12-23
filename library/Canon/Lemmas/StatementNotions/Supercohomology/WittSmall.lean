import Canon.Lemmas.ComplementaryLemmas.SuperFusion.SmallModels
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Algebras
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup

/-!
# The super Witt group is small

A fusion category over the complex numbers is equivalent to the modules over an algebra with
underlying space `ℂⁿ`.  So the elements of the super Witt group form a small set, although its
categories form a larger type.

## Main results

* `StatementNotions.small_superWittGroup`: the super Witt group of the complex numbers is small.
-/

open CategoryTheory TensorCat ComplementaryLemmas.SuperFusion

namespace StatementNotions

/-- The space `ℂⁿ`, without its product. -/
def Coordinates (n : ℕ) : Type := Fin n → ℂ

/-- An algebra with underlying space `ℂⁿ` and a braided monoidal structure on a small model of the
category of its finitely generated modules. -/
structure BraidedCode where
  /-- The dimension of the algebra. -/
  n : ℕ
  /-- The multiplication of the algebra. -/
  [ring : Ring (Coordinates n)]
  /-- The multiples by complex numbers. -/
  [algebra : Algebra ℂ (Coordinates n)]
  /-- A tensor product of modules. -/
  [monoidal : MonoidalCategory (SmallObjects.{0} (FGModuleCat.{0} (Coordinates n)))]
  /-- The braiding. -/
  [braided : BraidedCategory (SmallObjects.{0} (FGModuleCat.{0} (Coordinates n)))]

attribute [local instance] BraidedCode.ring BraidedCode.algebra BraidedCode.monoidal
  BraidedCode.braided

/-- The modules over the algebra of a code. -/
abbrev BraidedCode.Obj (c : BraidedCode) : Type :=
  SmallObjects.{0} (FGModuleCat.{0} (Coordinates c.n))

section Restrict

variable {R S : Type} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S] (φ : R ≃ₐ[ℂ] S)

instance : (FiniteModules.restrictEquivalence φ.toRingEquiv).functor.Additive where
  map_add := rfl

instance : (FiniteModules.restrictEquivalence φ.toRingEquiv).functor.Linear ℂ where
  map_smul {M N} f r := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact (congrArg (· • f.hom.hom x) (φ.commutes r).symm :)

end Restrict

/-- A braided tensor product can be carried along a linear equivalence. -/
theorem exists_isBraidedEquivalent_of_equivalence {C D : Type*} [Category C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [Category D] [Preadditive D] [Linear ℂ D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear ℂ] :
    ∃ (_ : MonoidalCategory D) (_ : BraidedCategory D), IsBraidedEquivalent ℂ C D := by
  let _ := Monoidal.transport e
  let b : BraidedCategory D := (inferInstance : BraidedCategory (Monoidal.Transported e))
  let _ : e.functor.Braided :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)
  exact ⟨_, b, e.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- Every braided fusion category is braided equivalent to that of a code. -/
theorem exists_isBraidedEquivalent_braidedCode (C : Type 1) [Category.{0} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] :
    ∃ c : BraidedCode, IsBraidedEquivalent ℂ C c.Obj := by
  obtain ⟨A, _, _, _, e, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat ℂ C
  let ε : Coordinates (Module.finrank ℂ A) ≃ A := (Module.finBasis ℂ A).equivFun.symm.toEquiv
  let _ := ε.ring
  let _ := ε.algebra ℂ
  let r := FiniteModules.restrictEquivalence (ε.algEquiv ℂ).toRingEquiv
  let s := smallEquivalence.{0} (FGModuleCat.{0} (Coordinates (Module.finrank ℂ A)))
  have : ((e.trans r).trans s).functor.Additive :=
    inferInstanceAs ((e.functor ⋙ r.functor) ⋙ s.functor).Additive
  have : ((e.trans r).trans s).functor.Linear ℂ :=
    inferInstanceAs (((e.functor ⋙ r.functor) ⋙ s.functor).Linear ℂ)
  obtain ⟨_, _, h⟩ := exists_isBraidedEquivalent_of_equivalence ((e.trans r).trans s)
  exact ⟨{ n := Module.finrank ℂ A }, h⟩

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion

/-- **The super Witt group of the complex numbers is small.** -/
instance small_superWittGroup : Small.{0} (SuperWittGroup.{0, 0} ℂ) := by
  classical
  let r (c : BraidedCode) : SuperWittGroup.{0, 0} ℂ :=
    if h : ∃ D : SuperBraidedFusionCat.{0, 0} ℂ, IsBraidedEquivalent ℂ D.Obj c.Obj then
      PresentedGroup.of h.choose else 1
  refine small_of_surjective (f := r) fun x => ?_
  obtain ⟨D, rfl⟩ := SuperBraidedFusionCat.of_surjective x
  obtain ⟨c, hc⟩ := exists_isBraidedEquivalent_braidedCode D.Obj
  have h : ∃ D : SuperBraidedFusionCat.{0, 0} ℂ, IsBraidedEquivalent ℂ D.Obj c.Obj := ⟨D, hc⟩
  exact ⟨c, (dif_pos h).trans (SuperBraidedFusionCat.of_eq_of_iff.2
    (SuperBraidedFusionCat.superClass_eq_iff.1
      (SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent (h.choose_spec.trans hc.symm))))⟩

end StatementNotions
