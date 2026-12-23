import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.Supplements.AlgebrasUnder.Proofs.FunctorsFromBase

/-!
# The associative algebra that a symmetric monoidal infinity-category defines

A presentable symmetric monoidal infinity-category with a symmetric monoidal functor from the base
defines an associative algebra among the presentable infinity-categories that are linear over the
base.  Read as a monoidal infinity-category, this algebra is the given one, without its
commutativity.

## Main results

* `FurtherTheory.exists_definesAlgebra_iff_isSymmetricMonoidalFunctor`: when there is an algebra.
* `FurtherTheory.DefinesAlgebra.exists_isClassifyingEquivalence`: it is the monoidal
  infinity-category.
-/

universe w u

open CategoryTheory SSet Simplicial Limits InfinityCat InfinityCat.PrLTensor

namespace FurtherTheory

/-- **The infinity-category `C` defines an associative algebra** over the base `B`, by a functor `f`
from the symmetric monoidal infinity-category `D` that `B` is, exactly if `C` is presentable with a
tensor product that preserves small colimits in each variable, and `f` is symmetric monoidal and
preserves small colimits. -/
theorem exists_definesAlgebra_iff_isSymmetricMonoidalFunctor
    {B : (commutativeAlgebras PrLTensor.proj.{w, w + 1}) _⦋0⦌}
    {C D : SymmetricMonoidalInfinityCategory.{w + 1}}
    {c : catElements (algebraDiagram B) ⟶ D.total}
    (hD : IsClassifyingEquivalence (algebraDiagram B) D.proj c) {f : D.total ⟶ C.total}
    (hf : f ≫ C.proj = D.proj) :
    (∃ A, DefinesAlgebra B C.proj (c ≫ f) A) ↔ C.IsPresentablySymmetricMonoidal.{w} ∧
      D.IsSymmetricMonoidalFunctor C f ∧ SSet.PreservesSmallColimits.{w} (underlyingMap f hf) := by
  rw [← exists_isAlgebraOver_iff_isSymmetricMonoidalFunctor hD hf]
  exact ⟨fun ⟨_, H, hH, _⟩ => ⟨H, hH⟩, fun ⟨_, hH⟩ => ⟨_, definesAlgebra_underlyingAssociative hH⟩⟩

/-- **The algebra that `C` defines is `C`**, as a monoidal infinity-category. -/
theorem DefinesAlgebra.exists_isClassifyingEquivalence
    {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌} {C : SSet.{u}} {qC : C ⟶ NFin.{u}}
    {f : catElements (algebraDiagram B) ⟶ C}
    {A : assNerve.{u + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B}
    (h : DefinesAlgebra B qC f A) :
    ∃ c, IsClassifyingEquivalence (liftedNerveMap (DeltaN.changeUniverse 1) ≫
      (AssociativeCut.simplexMap ≫ cutNerve ≫ A) ≫ forgetLinear B ≫ PrLTensor.inclusion ≫
        CatInftyTimes.product) (associativeMonoidal qC) c := by
  obtain ⟨H, ⟨G, -, -, hH, hG, h⟩, hA⟩ := h
  have hC := (exists_isClassifyingEquivalence_diagram (h.isAssociatedMap
    (isCoCartesianFibration_catElementsProj _) (isPullback_firstPart hG)).2).2
  rw [hH] at hC
  obtain ⟨c, hc⟩ := hC
  have hq' := IsPullback.of_hasPullback qC (NDelta.cut.{u} 1)
  obtain ⟨c', -, hc'⟩ := hc.2.exists_baseChange (isCoCartesianFibration_catElementsProj _) hc.1
    (isPullback_elementsPull CatObj.forget (NDelta.cut.{u} 1) _) hq'
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have := quasicategory_nDelta_one.{u}
  have hA' := hA.areNaturallyEquivalent.comp_left (AssociativeCut.simplexMap ≫ cutNerve)
  rw [Category.assoc, Category.assoc, cutNerve_comp_underlyingAssociative] at hA'
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent
    ((hA'.comp_right (forgetLinear B ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)).comp_left
      (liftedNerveMap (DeltaN.changeUniverse 1))).symm
  exact ⟨a ≫ c', hc.1.of_isPullback hq', ha.comp hc' (isCoCartesianFibration_catElementsProj _)⟩

end FurtherTheory
