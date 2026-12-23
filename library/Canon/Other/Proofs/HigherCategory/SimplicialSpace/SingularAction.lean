import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Actions of topological groups on simplicial sets and diagrams

A topological group acts through its singular simplices; an action on a diagram of simplicial sets
is a natural family of such actions. An invariant pairing combines two actions.
-/

open CategoryTheory Opposite

namespace Canon

/-- An action of the simplicial monoid of singular simplices of a topological monoid on
a simplicial set: degreewise actions commuting with the simplicial operators.


-/
structure SingularAction (G : Type) [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    (M : SSet.{0}) where
  /-- The action in each degree. -/
  smul : ∀ ⦃a : SimplexCategoryᵒᵖ⦄, C(TopologicalSimplex a.unop.len, G) → M.obj a → M.obj a
  one_smul : ∀ ⦃a : SimplexCategoryᵒᵖ⦄ (x : M.obj a),
    smul (1 : C(TopologicalSimplex a.unop.len, G)) x = x
  mul_smul : ∀ ⦃a : SimplexCategoryᵒᵖ⦄ (g h : C(TopologicalSimplex a.unop.len, G)) (x : M.obj a),
    smul (g * h) x = smul g (smul h x)
  map_smul : ∀ ⦃a b : SimplexCategoryᵒᵖ⦄ (f : a ⟶ b) (g : C(TopologicalSimplex a.unop.len, G))
    (x : M.obj a), M.map f (smul g x) = smul (g.comp (TopologicalSimplex.map f.unop)) (M.map f x)

/-- An action on a diagram of simplicial sets: an action on each value, natural in the diagram,
or equally a diagram of simplicial sets with an action. For presheaves on cartesian spaces these
are the objects of `PSh(Cart, sSet^{Sing G})`.


-/
structure DiagramAction (G : Type) [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    {J : Type} [SmallCategory J] (P : J ⥤ SSet.{0}) where
  /-- The action on each value. -/
  action : ∀ j, SingularAction G (P.obj j)
  naturality : ∀ ⦃i j : J⦄ (u : i ⟶ j) ⦃a : SimplexCategoryᵒᵖ⦄
    (g : C(TopologicalSimplex a.unop.len, G)) (x : (P.obj i).obj a),
    (P.map u).app a ((action i).smul g x) = (action j).smul g ((P.map u).app a x)

namespace DiagramAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} [SmallCategory J] {P : J ⥤ SSet.{0}} {M : SSet.{0}}

/-- An invariant pairing `M × P j → Q j` of a simplicial set with a diagram: a family of maps of
simplicial sets, natural in `j`, unchanged when a group element acts on both arguments at once.

-/
structure Pairing (B : SingularAction G M) (A : DiagramAction G P) (Q : J ⥤ SSet.{0}) where
  /-- The pairing in each degree. -/
  app : ∀ (j : J) ⦃a : SimplexCategoryᵒᵖ⦄, M.obj a → (P.obj j).obj a → (Q.obj j).obj a
  naturality : ∀ ⦃i j : J⦄ (u : i ⟶ j) ⦃a : SimplexCategoryᵒᵖ⦄ (m : M.obj a)
    (x : (P.obj i).obj a), (Q.map u).app a (app i m x) = app j m ((P.map u).app a x)
  map_app : ∀ (j : J) ⦃a b : SimplexCategoryᵒᵖ⦄ (f : a ⟶ b) (m : M.obj a)
    (x : (P.obj j).obj a), (Q.obj j).map f (app j m x) = app j (M.map f m) ((P.obj j).map f x)
  smul_smul : ∀ (j : J) ⦃a : SimplexCategoryᵒᵖ⦄ (g : C(TopologicalSimplex a.unop.len, G))
    (m : M.obj a)
    (x : (P.obj j).obj a), app j (B.smul g m) ((A.action j).smul g x) = app j m x

end DiagramAction

end Canon
