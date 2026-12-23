/-
The facets of the spaces of morphisms of a flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Composites
import Canon.Lemmas.StatementNotions.KhovanovFlow.Permutohedron

/-!
# The facets of the spaces of morphisms

A morphism of the flow category of a diagram on the cube lies in the facet of a set `T` of
coordinates if and only if it is a composite in which the coordinates in `T` drop last.

## Main results

* `StatementNotions.KhovanovFlow.exists_dropped_eq`: every set of coordinates that drop can be dropped
  last.
* `StatementNotions.KhovanovFlow.slack_comp`: a composite lies in a facet.
* `StatementNotions.KhovanovFlow.exists_comp_eq_of_slack_eq_zero`: a morphism in a facet is a
  composite.
-/

universe u

open CategoryTheory Finset Burnside

namespace StatementNotions.KhovanovFlow

section Cube

variable {n : ℕ} {u v : Cube n}

/-- A set of coordinates that drop from `u` to `v` can be dropped last. -/
theorem exists_dropped_eq (f : u ⟶ v) {B : Finset (Fin n)} (hB : B ⊆ dropped u v) :
    ∃ (w : Cube n) (_ : u ⟶ w) (_ : w ⟶ v), dropped w v = B := by
  have hv : ∀ i ∈ B, v.vertex i = false ∧ u.vertex i = true := fun i hi => by
    have h := (mem_filter.mp (hB hi)).2
    revert h
    generalize v.vertex i = a
    generalize u.vertex i = b
    revert a b
    decide
  refine ⟨⟨fun i => v.vertex i || decide (i ∈ B)⟩, ⟨⟨fun i => ?_⟩⟩, ⟨⟨fun i => ?_⟩⟩, ?_⟩
  · change (v.vertex i || decide (i ∈ B)) ≤ u.vertex i
    by_cases hi : i ∈ B
    · rw [(hv i hi).2]
      exact Bool.le_true _
    · rw [decide_eq_false hi, Bool.or_false]
      exact f.down.down i
  · exact Bool.left_le_or _ _
  · ext i
    simp only [dropped, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ B
    · simp [hi, (hv i hi).1]
    · simp [hi]

end Cube

section Glue

variable {ι : Type*} [DecidableEq ι] {S T : Finset ι} {x y p : ι → ℝ}

/-- The point made up of two points of permutohedra has the slack zero for the coordinates of the
second one. -/
theorem slack_glue (h : Disjoint S T) (hy : y ∈ permutohedron T) : slack (glue S T x y) T = 0 :=
  sub_eq_zero.2 (sum_glue h hy)

/-- A point of the facet of `T` is made up of two points of permutohedra. -/
theorem exists_glue_eq (h : Disjoint S T) (hp : p ∈ permutohedron (S ∪ T)) (hpT : slack p T = 0) :
    ∃ x ∈ permutohedron S, ∃ y ∈ permutohedron T, glue S T x y = p :=
  StatementNotions.exists_glue_eq h hp (sub_eq_zero.1 hpT)

end Glue

section Morphism

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {x y z : FlowCategory F}

/-- A composite lies in the facet of the coordinates that drop along its second morphism. -/
theorem slack_comp (f : x ⟶ z) (h : z ⟶ y) :
    slack ((f ≫ h).2 : Fin n → ℝ) (dropped z.vertex y.vertex) = 0 :=
  slack_glue (disjoint_dropped _ _ _) h.2.2

/-- A morphism in the facet of a set of coordinates is a composite in which these coordinates drop
last. -/
theorem exists_comp_eq_of_slack_eq_zero (f : x ⟶ y) {T : Finset (Fin n)}
    (hT : T ⊆ dropped x.vertex y.vertex) (hf : slack (f.2 : Fin n → ℝ) T = 0) :
    ∃ (z : FlowCategory F) (h : x ⟶ z) (h' : z ⟶ y),
      dropped z.vertex y.vertex = T ∧ h ≫ h' = f := by
  obtain ⟨w, a, b, rfl⟩ := exists_dropped_eq f.1.1 hT
  obtain ⟨p, hp, q, hq, h⟩ := exists_glue_eq (p := f.2) (disjoint_dropped x.vertex w y.vertex)
    (by rw [dropped_union_dropped a b]; exact f.2.2) hf
  obtain ⟨z, h, h', -, -, hf⟩ := FlowCategory.exists_comp_eq f a b ⟨p, hp⟩ ⟨q, hq⟩ h
  exact ⟨_, h, h', rfl, hf⟩

end Morphism

end StatementNotions.KhovanovFlow
