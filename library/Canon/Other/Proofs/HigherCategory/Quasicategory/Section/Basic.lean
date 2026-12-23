import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Sections of relative nerves

For a diagram `F` of simplicial sets on a category `I` and a simplicial set `X` over the nerve of
`I`, a section is a map from `X` to the relative nerve of `F` over that nerve, recorded by the
simplices of `F` it attaches to the simplices of `X` at their last vertices.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {X X' : SSet.{0}}

namespace NerveSection

/-- The chain in `I` under a simplex. -/
abbrev chain (p : X ⟶ nerve I) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ComposableArrows I m.unop.len :=
  p.app m x

theorem right_chain_map (p : X ⟶ nerve I) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m) :
    (chain p (X.map g x)).right = (chain p x).obj (g.unop.toOrderHom (Fin.last m'.unop.len)) :=
  congrArg (fun σ : ComposableArrows I m'.unop.len ↦ σ.right) (NatTrans.naturality_apply p g x)

/-- The arrow of `I` from the last vertex of a restriction to the last vertex of a simplex. -/
def lastHom (p : X ⟶ nerve I) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m) :
    (chain p (X.map g x)).right ⟶ (chain p x).right :=
  eqToHom (right_chain_map p g x) ≫ (chain p x).map (homOfLE (Fin.le_last _))

end NerveSection

/-- A section of the relative nerve of `F` over `p : X ⟶ nerve I`: a map over the nerve of `I`
from `X` to the relative nerve, given by its components. To every simplex of `X` it attaches a
simplex of `F` at the last object of the chain below it, such that restricting the simplex
attached to `x` gives the simplex attached to the restricted `x`, pushed forward to that object.


-/
@[ext]
structure NerveSection (p : X ⟶ nerve I) (F : I ⥤ SSet.{u}) where
  /-- The simplex attached to a simplex of `X`. -/
  app : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain p x).right).obj m
  /-- Restriction corresponds to pushing forward. -/
  compat : ∀ {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m),
    (F.map (NerveSection.lastHom p g x)).app m' (app (X.map g x)) =
      (F.obj (NerveSection.chain p x).right).map g (app x)

/-- A section over the nerve of `G : D ⥤ I` preserves coCartesian arrows over a class `W` of
arrows of `I`: as a map from the nerve of `D` to the relative nerve of `F` it carries the
coCartesian arrows lying over `W` to coCartesian edges.


-/
def NerveSection.PreservesCocartesian {D : Type} [SmallCategory D] {G : D ⥤ I}
    {F : I ⥤ SSet.{u}} (s : NerveSection (nerveMap G) F) (W : MorphismProperty I) : Prop :=
  ∀ e : ComposableArrows D 1, G.IsStronglyCocartesian (G.map e.hom) e.hom → W (G.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))

end Canon
