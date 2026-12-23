import Canon.Lemmas.SSet.SpacesNerve.VertexEdges
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.InfinityCat.CoherentNerve

/-!
# Vertices and arrows of the Kan part of the coherent nerve of simplicial sets

Vertices given by discrete Kan complexes, and the arrow given by a map of Kan complexes.

## Main definitions and results

* `SpacesExamples.discrete`: the vertices.
* `SpacesExamples.infinite_π₀_discrete`, `SpacesExamples.not_isHomTerminal_discrete`.
* `SpacesExamples.arrow`: the arrow of a map.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory Opposite SSet
  CoherentNerve

noncomputable section

namespace SpacesExamples

/-- A vertex of a full sub-simplicial set is a vertex with the defining property. -/
theorem mem_fullSubcomplex_zero {X : SSet.{u}} (S : X _⦋0⦌ → Prop) (v : X _⦋0⦌) :
    v ∈ (fullSubcomplex X S).obj (op ⦋0⦌) ↔ S v := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · simpa only [op_id, Functor.map_id_apply] using h (𝟙 _)
  · rwa [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]

/-- The vertex of the discrete Kan complex on a type. -/
def discrete (T : Type u) : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨vertexOf ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u}), fun _ => SSet.kanComplex_const T⟩

/-- A discrete Kan complex on an infinite type has infinitely many components. -/
theorem infinite_π₀_discrete (T : Type u) [Infinite T] :
    Infinite (π₀ (NerveComponents.value (discrete T))) := by
  refine Infinite.of_injective (fun t : T => (π₀.mk t : π₀ (NerveComponents.value (discrete T))))
    fun s t h => ?_
  exact congrArg
    (π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u})) (fun t => (t : T))
      fun a b ε => ε.src_eq.symm.trans ε.tgt_eq) h

/-- A discrete Kan complex on a type with two points is not final. -/
theorem not_isHomTerminal_discrete {T : Type u} {s t : T} (hst : s ≠ t) :
    ¬ IsHomTerminal (SpacesNerve.KanPart.{u} : SSet.{u + 1}) (discrete T) := fun h => by
  have := NerveComponents.subsingleton_π₀_of_isHomTerminal _ h
  have e := congrArg
    (π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u})) (fun t => (t : T))
      fun a b ε => ε.src_eq.symm.trans ε.tgt_eq)
    (Subsingleton.elim (α := π₀ (NerveComponents.value (discrete T))) (π₀.mk s) (π₀.mk t))
  exact hst e

/-- The empty diagram is a finite simplicial set. -/
theorem finite_initial : SSet.Finite (⊥_ SSet.{u + 1}) where
  finite := by
    have h : ∀ n, IsEmpty ((⊥_ SSet.{u + 1}).obj n) := fun n => ⟨fun x =>
      PEmpty.elim ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2})).app n x)⟩
    have : IsEmpty (⊥_ SSet.{u + 1}).N := ⟨fun x => (h _).elim x.simplex⟩
    infer_instance

variable {v w : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌}

/-- The arrow given by a map between the values of two vertices. -/
def arrow (f : NerveComponents.value v ⟶ NerveComponents.value w) :
    (Δ[1] : SSet.{u + 1}) ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  NerveComponents.liftKan
    (SSet.yonedaEquiv.symm ((ofNerve SSet.{u}).app _ (ComposableArrows.mk₁ f))) fun d x i => by
      have key : ∀ j, KanComplex ((ComposableArrows.mk₁ f).obj j) := fun j => by
        fin_cases j
        exacts [SpacesNerve.kanComplex_obj v ⟨0⟩, SpacesNerve.kanComplex_obj w ⟨0⟩]
      exact key _

/-- The source of the arrow of a map. -/
theorem arrow_zero (f : NerveComponents.value v ⟶ NerveComponents.value w) :
    (arrow f).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  refine Subtype.ext ((NerveComponents.eq_vertexOf _).trans ?_)
  exact (congrArg vertexOf rfl).trans (NerveComponents.eq_vertexOf v.1).symm

/-- The target of the arrow of a map. -/
theorem arrow_one (f : NerveComponents.value v ⟶ NerveComponents.value w) :
    (arrow f).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  refine Subtype.ext ((NerveComponents.eq_vertexOf _).trans ?_)
  exact (congrArg vertexOf rfl).trans (NerveComponents.eq_vertexOf w.1).symm

/-- The source of the diagram vertex of an arrow. -/
theorem diagramVertex_arrow_zero (f : NerveComponents.value v ⟶ NerveComponents.value w) :
    (homOfVertex (diagramVertex (arrow f))).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [homOfVertex_diagramVertex_eq]
  exact arrow_zero f

/-- The target of the diagram vertex of an arrow. -/
theorem diagramVertex_arrow_one (f : NerveComponents.value v ⟶ NerveComponents.value w) :
    (homOfVertex (diagramVertex (arrow f))).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  rw [homOfVertex_diagramVertex_eq]
  exact arrow_one f

/-- The arrow from the point to a discrete space at an element. -/
abbrev pointArrow {T : Type u} (t : T) :
    (Δ[1] : SSet.{u + 1}) ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  arrow (v := SpacesNerve.point) (w := discrete T) { app := fun _ => ↾fun _ => t }

end SpacesExamples

end
