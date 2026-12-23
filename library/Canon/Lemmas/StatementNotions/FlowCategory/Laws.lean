/-
The flow category of a diagram on the cube has the laws of a flow category.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.StatementNotions.FlowCategory.Compact
import Canon.StatementNotions.FlowCategory

/-!
# The laws of a flow category

The flow category of a diagram on the cube category `2^n` in the Burnside category has finitely many
objects and compact spaces of morphisms, and every morphism is an identity or goes to an object over
a vertex with fewer ones.

## Main results

* `StatementNotions.FlowCategory.compactSpace_hom`: the spaces of morphisms are compact.
* `StatementNotions.FlowCategory.eq_id_or_weight_lt`: a morphism is an identity or lowers the number
  of ones of the vertex.
-/

universe u

open CategoryTheory Bicategory

namespace StatementNotions.FlowCategory

variable {n : ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- The flow category has finitely many objects. -/
instance finite : Finite (FlowCategory F) := by
  have h : ∀ v : Burnside.Cube n, Finite (F.obj ⟨v⟩).carrier := fun v => (F.obj ⟨v⟩).finite
  have : Finite (Burnside.Cube n) := Finite.of_injective Burnside.Cube.vertex fun v w h => by
    cases v; cases w; exact congrArg _ h
  exact Finite.of_injective
    (fun x : FlowCategory F => (⟨x.vertex, x.element⟩ : Σ v : Burnside.Cube n, (F.obj ⟨v⟩).carrier))
    fun x y h => by cases x; cases y; cases h; rfl

/-- There are finitely many sheets between two objects. -/
instance finite_sheet (x y : FlowCategory F) : Finite (x.Sheet y) := by
  have h : ∀ f : x.vertex ⟶ y.vertex, Finite (F.map f.toLoc).carrier := fun f =>
    (F.map f.toLoc).finite
  have : Finite (x.vertex ⟶ y.vertex) := inferInstanceAs (Finite (ULift (PLift _)))
  exact inferInstanceAs (Finite (Σ f : x.vertex ⟶ y.vertex, {a : (F.map f.toLoc).carrier //
    (F.map f.toLoc).source a = x.element ∧ (F.map f.toLoc).target a = y.element}))

/-- The spaces of morphisms are compact. -/
instance compactSpace_hom (x y : FlowCategory F) : CompactSpace (x ⟶ y) := by
  have : CompactSpace (permutohedron (dropped x.vertex y.vertex)) :=
    isCompact_iff_compactSpace.1 (isCompact_permutohedron _)
  exact inferInstanceAs (CompactSpace (x.Sheet y × permutohedron (dropped x.vertex y.vertex)))

/-- A morphism of the flow category is an identity or goes to an object over a vertex with fewer
ones. -/
theorem eq_id_or_weight_lt {x y : FlowCategory F} (f : x ⟶ y) :
    (⟨y, f⟩ : Σ y : FlowCategory F, x ⟶ y) = ⟨x, 𝟙 x⟩ ∨ y.vertex.weight < x.vertex.weight := by
  by_cases h : ∃ h : x.vertex = y.vertex, f.1.1 = eqToHom h
  · left
    obtain ⟨h, -⟩ := h
    obtain ⟨v, a⟩ := x
    obtain ⟨w, b⟩ := y
    cases h
    obtain ⟨⟨h, i, hs, ht⟩, p⟩ := f
    have hh : h = 𝟙 v := rfl
    subst hh
    have hab : a = b := hs.symm.trans (((F.mapId ⟨v⟩).toEquiv.injective
      ((Burnside.mapId_source F v i).trans (Burnside.mapId_target F v i).symm)).trans ht)
    subst hab
    refine congrArg _ (Prod.ext ?_ (Subtype.ext (funext fun j => ?_)))
    · exact Sheet.mk_eq_mk (x := ⟨v, a⟩) (y := ⟨v, a⟩) (f := 𝟙 v)
        ((Burnside.mapId_source F v i).symm.trans (congrArg (F.mapId ⟨v⟩).toEquiv hs))
    · exact p.2.1 j (by rw [dropped_self]; exact Finset.notMem_empty j)
  · exact .inr (Burnside.Cube.weight_lt_of_hom f.1.1 fun h' hf => h ⟨h', hf⟩)

end StatementNotions.FlowCategory
