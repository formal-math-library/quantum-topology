import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ConstantTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Constant tuples of points

A tuple of rational points of a scheme is a point of the de Rham prestack of tuples, and the
constant tuples over any prestack come from this point.

## Main results

* `SatakeTheory.MainEquivalence.exists_point_withConstant`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsTheory
  LanglandsStatement SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductSnd)
open DerivedGeometry.Prestack (point toPoint)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Constant tuples come from one point** of the tuples. -/
theorem exists_point_withConstant {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {ι : Type u} (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    ∃ z : point k ⟶ tuplesDeRham X ι, ∀ B : ClassicalPrestack k,
      deRhamMap (withConstant x B) ≫ Tori.tuplePart B ι = toPoint _ ≫ z := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  refine ⟨s ≫ deRhamMap (constantPoints x (.base k)) ≫ stackTuples X ι, fun B => ?_⟩
  have h₀ : deRhamMap B.toFinal = toPoint _ ≫ s := hom_deRham_base_ext _ _
  have h : deRhamMap (withConstant x B) ≫ deRhamMap (fiberProductSnd _ _) =
      (toPoint _ ≫ s) ≫ deRhamMap (constantPoints x (.base k)) := by
    rw [← h₀, ← Hecke.deRhamMap_comp, ← Hecke.deRhamMap_comp]
    rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stackTuples X ι) h).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))

end SatakeTheory.MainEquivalence

end
