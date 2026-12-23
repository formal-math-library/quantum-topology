import Canon.NumberTheory.GaloisRepresentation.FiniteFlat
import Mathlib.Topology.Instances.ZMod

noncomputable section

open CategoryTheory

namespace FiniteFlatWidening.D0

/-- A finite module with the discrete topology and the trivial action of any topological group is
a profinite `O[G]`-module: compact, Hausdorff, and `0` is an open stable submodule.
See more: darmon-diamond-taylor-flt, §2.4, unnumbered, p. 62.

Catalogue: nt-def-category-d0-of-profinite-o-g-modules. -/
theorem isProfinite_trivial_of_finite {O G M : Type*} [CommRing O] [Group G]
    [TopologicalSpace G] [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M]
    [Finite M] : (Representation.trivial O G M).IsProfinite where
  isTopologicalAddGroup :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  compactSpace := inferInstance
  t2Space := inferInstance
  continuous_act := by simpa using continuous_snd
  hasBasis := ⟨fun t => by
    rw [nhds_discrete, Filter.mem_pure]
    exact ⟨fun h0 => ⟨⊥, ⟨isOpen_discrete _, fun g x hx => by
        rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]⟩, fun y hy => by
          rw [SetLike.mem_coe, Submodule.mem_bot] at hy; rw [hy]; exact h0⟩,
      fun ⟨U, _, hU⟩ => hU U.zero_mem⟩⟩

/-- An object of `ProfiniteOGRep (ℤ/3) ℤ` (`ℤ` discrete, written multiplicatively): the
module `ℤ/3` with the discrete topology and the trivial action of `ℤ`.
See more: darmon-diamond-taylor-flt, §2.6, unnumbered, p. 73.
Catalogue: nt-def-category-d0-of-profinite-o-g-modules. -/
def zmodThreeOverInt : ProfiniteOGRep.{0, 0, 0} (ZMod 3) (Multiplicative ℤ) :=
  ⟨TopRep.of (ContRepresentation.trivial (ZMod 3) (Multiplicative ℤ) (ZMod 3)),
    isProfinite_trivial_of_finite⟩

/-- The object is not the zero module: its carrier `ℤ/3` has three elements.
See more: darmon-diamond-taylor-flt, §2.6, unnumbered, p. 73.
Catalogue: nt-def-category-d0-of-profinite-o-g-modules. -/
theorem card_zmodThreeOverInt : Nat.card zmodThreeOverInt.obj = 3 :=
  Nat.card_zmod 3

/-- The group `G = ℤ` of this object is not compact, so it is not profinite: the source's standing
assumption on `G` fails.
See more: darmon-diamond-taylor-flt, §2.6, unnumbered, p. 73.
Catalogue: nt-def-category-d0-of-profinite-o-g-modules. -/
theorem not_compactSpace_multiplicative_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ => by
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact not_finite (Multiplicative ℤ)

end FiniteFlatWidening.D0
