/-
Subgroups of finite covolume.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Subgroups of finite covolume

A closed subgroup of a topological group has finite covolume when the space of its left cosets
carries a non-zero finite Borel measure that the translations of the group preserve; for a
discrete subgroup, one then speaks of a lattice.

## Main definition

* `Subgroup.HasFiniteCovolume Γ`
-/

open MeasureTheory

namespace Subgroup

/-- The subgroup `Γ` of the group `G` has finite covolume: it is closed, and some Borel measure
on the quotient space of left cosets `G ⧸ Γ` is non-zero, has finite total mass and is preserved
by the left translations by elements of `G`.

See more: standard textbooks
Convention: finite covolume is asked of closed subgroups and expressed by an invariant measure on the coset space; for a discrete subgroup of a unimodular locally compact second countable Hausdorff group this is the finiteness of the Haar measure of a fundamental domain. -/
def HasFiniteCovolume {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G) : Prop :=
  letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  IsClosed (Γ : Set G) ∧ ∃ μ : Measure (G ⧸ Γ), μ ≠ 0 ∧ IsFiniteMeasure μ ∧ SMulInvariantMeasure G (G ⧸ Γ) μ

end Subgroup
