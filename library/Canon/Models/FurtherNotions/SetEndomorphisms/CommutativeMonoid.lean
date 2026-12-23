/-
A commutative monoid acts on itself as a module over itself.
-/
import Canon.Models.FurtherNotions.SetEndomorphisms.Criterion
import Canon.Models.FurtherNotions.SetEndomorphisms.PointArrows

/-!
# A commutative monoid acts on itself as a module over itself

## Main results

* `FurtherNotions.SetEndomorphisms.exists_monoidAction`: the action by addition is an action on the
  algebra of the monoid.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable (M : Type) [AddCommMonoid M]

/-- The identity arrow is the first object. -/
theorem arrowsIso_id : arrowsIso.hom.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 one))) =
    identityArrow (O := nerve FinPtd.{1}) (nerveEquiv.symm one) := by
  refine altSlice.vertex_ext ?_ fun k => (legEdge_underToSlice one (Under.mk (𝟙 one)) k).trans ?_
  · have h := congrArg (fun f : nerve (Under one) ⟶ nerve FinPtd.{1} =>
      f.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 one)))) (underToSlice_comp_forget one)
    exact h.trans (ComposableArrows.ext₀ rfl)
  · exact (nerve.σ₀_mk₀_eq one).symm.trans (congrArg
      (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve FinPtd.{1}).map φ.op (nerveEquiv.symm one))
        (Subsingleton.elim _ _))

/-- The action of the monoid on itself. -/
theorem exists_monoidAction : ∃ z : (selfActions (𝟙 NFin.{1}) TypeProd.proj (monoidAlgebra M)
    (nerveEquiv.symm one) : SSet.{1}) _⦋0⦌,
      reading arrowsIso z = ofFunctor (selfAction M (σ := Under.forget one) chosen_map) := by
  refine exists_reading_eq arrowsIso arrowsIso_forget rfl (isPointedAction_selfAction M chosen_map
    exists_chosen subsingleton_chosen fun f hf => (mk₁_mem_inertArrows f).1 hf)
      ((atModule_selfAction M chosen_map).trans ?_)
  exact (congrArg (· ≫ monoidAlgebra M) (underToSlice_comp_forget one)).symm

end FurtherNotions.SetEndomorphisms

end
