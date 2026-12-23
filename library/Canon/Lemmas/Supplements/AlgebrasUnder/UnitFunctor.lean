import Canon.Lemmas.InfinityCat.ModuleCategory.UnitFunctor

/-!
# The symmetric monoidal functor of an algebra over the base

Let `B` be a commutative algebra among presentable infinity-categories.  Every commutative algebra
among the presentable infinity-categories that are linear over `B` is a symmetric monoidal
infinity-category with a symmetric monoidal functor from `B`.  A functor from `B` is that of the
algebra exactly when it is equivalent to this one.

## Main results

* `Supplements.AlgebrasUnder.isAlgebraOver_iff_exists_isEquivalenceOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat FurtherTheory

namespace Supplements.AlgebrasUnder

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)) _⦋0⦌}
  {C C' : SSet.{u}} {qC : C ⟶ NFin.{u}} {qC' : C' ⟶ NFin.{u}}
  {f : catElements (PrLTensor.algebraDiagram B) ⟶ C}
  {f' : catElements (PrLTensor.algebraDiagram B) ⟶ C'}

/-- **The symmetric monoidal functor of an algebra over `B` is unique**, up to an equivalence of its
targets. -/
theorem isAlgebraOver_iff_exists_isEquivalenceOver (h : IsAlgebraOver B H qC f) :
    IsAlgebraOver B H qC' f' ↔
      ∃ c, IsEquivalenceOver qC qC' c ∧ AreNaturallyEquivalentOver qC' f' (f ≫ c) := by
  refine ⟨h.exists_isEquivalenceOver, fun ⟨c, hc, hf⟩ => ?_⟩
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, hG, hB, hH, hφ, h⟩ := h
  have hP := isCoCartesianFibration_catElementsProj (mapDiagram (forgetLinear B) G)
  exact ⟨G, hG, hB, hH, hφ, h.comp hP (hc.isCoCartesianFibration
    ((h.isAssociatedMap hP (isPullback_firstPart _)).2.isCoCartesianFibration hP)) hc hf⟩

end Supplements.AlgebrasUnder
