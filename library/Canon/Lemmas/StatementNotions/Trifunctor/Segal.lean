/-
The Segal condition for diagrams of categories.
-/
import Canon.Lemmas.StatementNotions.Tricategory.SegalCategories
import Canon.Lemmas.StatementNotions.Trifunctor.MonoidNerve
import Canon.StatementNotions.Trifunctor
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# The Segal condition for diagrams of categories

* `StatementNotions.Trifunctor.isSegal_locallyDiscrete`: a diagram of categories with the Segal
  condition satisfies it as a diagram of bicategories.
* `StatementNotions.Trifunctor.isSegal_diagram`: a simplicial set satisfies the Segal condition if its
  simplices are the families of its 1-simplices.
* `StatementNotions.Trifunctor.isSegal_monoidNerve`: the nerve of a monoid satisfies it.
-/

universe v u t uO

open CategoryTheory Opposite CobordismLurie Simplicial

namespace StatementNotions.Trifunctor

open Cocycle

/-- A diagram of categories with the Segal condition satisfies it as a diagram of bicategories. -/
theorem isSegal_locallyDiscrete {O : Type uO} {Q : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
    (hQ : IsSegalDiagram Q) : IsSegal (Q ⋙ locallyDiscrete) :=
  segal_locallyDiscrete hQ

/-- A simplicial set satisfies the Segal condition if its simplices are the families of its
1-simplices. -/
theorem isSegal_diagram {X : SSet.{t}} (h : ∀ n, Function.Bijective fun (x : X _⦋n⦌) (i : Fin n) =>
    X.map (SimplexCategory.mkOfSucc i).op x) : IsSegal (diagram X) :=
  segal_locallyDiscrete (isSegalDiagram_simplices h)

/-- The nerve of a monoid satisfies the Segal condition. -/
theorem isSegal_monoidNerve (S : Type t) [Monoid S] : IsSegal (diagram (monoidNerve S)) := by
  have h₀ (x y : (monoidNerve S) _⦋0⦌) : x = y := ComposableArrows.ext₀ rfl
  refine isSegal_diagram fun n => ?_
  have h := (Nerve.isStrictSegal (SingleObj Sᵐᵒᵖ)).segal n
  refine ⟨fun x y hxy => h.1 (SSet.Path.ext (funext fun _ => h₀ _ _) hxy), fun f => ?_⟩
  obtain ⟨x, hx⟩ := h.2
    { vertex _ := string₀, arrow := f, arrow_src _ := h₀ _ _, arrow_tgt _ := h₀ _ _ }
  exact ⟨x, congrArg (fun q : SSet.Path (monoidNerve S) n => q.arrow) hx⟩

end StatementNotions.Trifunctor
