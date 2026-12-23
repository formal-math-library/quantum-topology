/-
Maps to the complement of graphs.
-/
import Canon.ClassicalLanglands.GraphsComplement

/-!
# Maps to the complement of graphs

A map with values off the graphs of some points lifts to the complement of the graphs.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.CoarseFunctor

/-- A map with values off the graphs lifts to their complement. -/
theorem exists_lift_graphsComplement {ι : Type u} [Fintype ι] {B : Scheme.{u}} {X S T : Over B}
    {x : ι → (S ⟶ X)} (t : T ⟶ X ⊗ S) (h : ∀ p, t.left p ∈ graphsComplementOpens x) :
    ∃ l : T ⟶ graphsComplement x, l ≫ graphsComplementι x = t := by
  have hr : Set.range t.left ⊆ Set.range (graphsComplementι x).left := by
    rintro _ ⟨p, rfl⟩
    exact (Set.ext_iff.1 (Scheme.Opens.range_ι (graphsComplementOpens x)) _).2 (h p)
  have e := IsOpenImmersion.lift_fac (graphsComplementι x).left t.left hr
  refine ⟨Over.homMk (IsOpenImmersion.lift (graphsComplementι x).left t.left hr) ?_,
    Over.OverMorphism.ext e⟩
  exact ((reassoc_of% e) (X ⊗ S).hom).trans (Over.w t)

end SatakeTheory.CoarseFunctor
