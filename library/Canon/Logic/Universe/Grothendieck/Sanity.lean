import Canon.Logic.Universe.Grothendieck
import Canon.Lemmas.Logic.Universe.HereditarilyFinite
import Canon.Lemmas.Logic.Universe.HereditarilyCountable

/-!
# Tests for Grothendieck universes

The hereditarily finite sets `V_ ω` form a universe, the least non-empty one. Three sets show
that no axiom other than pairing can be left out: `V_ ω` without the empty set (not transitive),
the hereditarily countable sets (no power set of `ω`) and `V_ (ω + ω)` (no union of the stages
`V_ (ω + n)`). Pairing follows from the other three axioms.
-/

namespace ZFSet

universe u

open Ordinal

open scoped ZFSet

/-- The empty set satisfies the four axioms: no axiom asks for a member. -/
theorem isGrothendieckUniverse_empty : IsGrothendieckUniverse (∅ : ZFSet.{u}) :=
  ⟨isTransitive_empty, fun x _ hx => absurd hx (notMem_empty x),
    fun x hx => absurd hx (notMem_empty x), fun I hI => absurd hI (notMem_empty I)⟩

/-- The hereditarily finite sets form a universe. -/
theorem isGrothendieckUniverse_vonNeumann_omega0 :
    IsGrothendieckUniverse (V_ ω : ZFSet.{u}) :=
  ⟨isTransitive_vonNeumann ω, fun _ _ hx hy => pair_mem_vonNeumann_omega0 hx hy,
    fun _ hx => powerset_mem_vonNeumann_omega0 hx,
    fun _ hI f hf => iUnion_mem_vonNeumann_omega0 hI f hf⟩

/-- Axiom (U.I) is needed: the non-empty hereditarily finite sets are closed under pairs, power
sets and indexed unions, but they are not a universe. -/
theorem not_isGrothendieckUniverse_vonNeumann_omega0_sdiff :
    ¬ IsGrothendieckUniverse (V_ ω \ {∅} : ZFSet.{u}) := fun h =>
  not_isTransitive_vonNeumann_omega0_sdiff h.isTransitive

/-- Axiom (U.III) is needed: the hereditarily countable sets are transitive and closed under
pairs and indexed unions, but they are not a universe. -/
theorem not_isGrothendieckUniverse_hereditarilyCountable :
    ¬ IsGrothendieckUniverse hereditarilyCountable.{u} := fun h =>
  powerset_omega0_notMem_hereditarilyCountable
    (h.powerset_mem omega0_mem_hereditarilyCountable)

/-- Axiom (U.IV) is needed: `V_ (ω + ω)` is transitive and closed under pairs and power sets,
but it is not a universe. -/
theorem not_isGrothendieckUniverse_vonNeumann_omega0_add_omega0 :
    ¬ IsGrothendieckUniverse (V_ (ω + ω) : ZFSet.{u}) := fun h => by
  obtain ⟨I, hI, f, hf, hn⟩ := exists_iUnion_notMem_vonNeumann_omega0_add_omega0.{u}
  exact hn (h.iUnion_mem hI f hf)

/-- The one-element set `{∅}` is not a universe: it lacks the power set `{∅}` of its member. -/
theorem not_isGrothendieckUniverse_singleton_empty :
    ¬ IsGrothendieckUniverse ({∅} : ZFSet.{u}) := fun h => by
  have h1 := h.powerset_mem (mem_singleton.2 rfl)
  rw [mem_singleton] at h1
  exact ne_empty_of_mem (mem_powerset.2 (empty_subset ∅)) h1

/-- A subset of a member of a universe is a member. -/
theorem IsGrothendieckUniverse.mem_of_subset {U : ZFSet.{u}} (h : IsGrothendieckUniverse U)
    {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ⊆ x) : y ∈ U :=
  h.isTransitive _ (h.powerset_mem hx) (mem_powerset.2 hy)

/-- A universe with a member contains the empty set. -/
theorem IsGrothendieckUniverse.empty_mem {U : ZFSet.{u}} (h : IsGrothendieckUniverse U)
    (hU : U ≠ ∅) : (∅ : ZFSet.{u}) ∈ U := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hU
  exact h.mem_of_subset hx (empty_subset x)

/-- The singleton of a member of a universe is a member. -/
theorem IsGrothendieckUniverse.singleton_mem {U : ZFSet.{u}} (h : IsGrothendieckUniverse U)
    {x : ZFSet.{u}} (hx : x ∈ U) : ({x} : ZFSet.{u}) ∈ U := by
  simpa using h.pair_mem hx hx

/-- The union of the members of a member of a universe is a member. -/
theorem IsGrothendieckUniverse.sUnion_mem {U : ZFSet.{u}} (h : IsGrothendieckUniverse U)
    {x : ZFSet.{u}} (hx : x ∈ U) : (⋃₀ x : ZFSet.{u}) ∈ U := by
  have h1 : (⋃₀ x : ZFSet.{u}) = iUnion fun i : x => i.1 := by
    ext z
    simp only [mem_sUnion, mem_iUnion]
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨⟨y, hy⟩, hz⟩, fun ⟨i, hz⟩ => ⟨i.1, i.2, hz⟩⟩
  rw [h1]
  exact h.iUnion_mem hx _ fun i => h.isTransitive _ hx i.2

/-- The union of two members of a universe is a member. -/
theorem IsGrothendieckUniverse.union_mem {U : ZFSet.{u}} (h : IsGrothendieckUniverse U)
    {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : x ∪ y ∈ U :=
  h.sUnion_mem (h.pair_mem hx hy)

/-- The Kuratowski ordered pair of two members of a universe is a member. -/
theorem IsGrothendieckUniverse.orderedPair_mem {U : ZFSet.{u}} (h : IsGrothendieckUniverse U)
    {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : ZFSet.pair x y ∈ U :=
  h.pair_mem (h.singleton_mem hx) (h.pair_mem hx hy)

/-- Every stage `V_ n` with `n` finite is a member of a universe that has a member. -/
theorem IsGrothendieckUniverse.vonNeumann_natCast_mem {U : ZFSet.{u}}
    (h : IsGrothendieckUniverse U) (hU : U ≠ ∅) (n : ℕ) : V_ (n : Ordinal.{u}) ∈ U := by
  induction n with
  | zero => simpa using h.empty_mem hU
  | succ n ih =>
    rw [Nat.cast_succ, vonNeumann_add_one]
    exact h.powerset_mem ih

/-- The hereditarily finite sets are the least universe that has a member. -/
theorem IsGrothendieckUniverse.vonNeumann_omega0_subset {U : ZFSet.{u}}
    (h : IsGrothendieckUniverse U) (hU : U ≠ ∅) : (V_ ω : ZFSet.{u}) ⊆ U := by
  intro x hx
  rw [mem_vonNeumann] at hx
  obtain ⟨n, hn⟩ := lt_omega0.1 hx
  exact h.mem_of_subset (h.vonNeumann_natCast_mem hU n) (subset_vonNeumann.2 hn.le)

/-- Pairing is redundant: a set is a universe as soon as it is transitive and closed under power
sets and under unions of families indexed by a member. -/
theorem isGrothendieckUniverse_iff_of_powerset_of_iUnion (U : ZFSet.{u}) :
    IsGrothendieckUniverse U ↔ U.IsTransitive ∧ (∀ x ∈ U, x.powerset ∈ U) ∧
      ∀ I ∈ U, ∀ f : I → ZFSet.{u}, (∀ i, f i ∈ U) → (⋃ i, f i) ∈ U :=
  ⟨fun h => ⟨h.isTransitive, fun _ hx => h.powerset_mem hx, fun _ hI => h.iUnion_mem hI⟩,
    fun h => ⟨h.1, pair_mem_of_isTransitive_of_powerset_of_iUnion h.1 (fun x hx => h.2.1 x hx)
      (fun I hI => h.2.2 I hI), fun x hx => h.2.1 x hx, fun I hI => h.2.2 I hI⟩⟩

/-- The bundled universe of hereditarily finite sets. -/
noncomputable def hereditarilyFinite : GrothendieckUniverse.{u} :=
  ⟨V_ ω, isGrothendieckUniverse_vonNeumann_omega0⟩

/-- Its members are the sets of finite rank. -/
theorem mem_carrier_hereditarilyFinite (x : ZFSet.{u}) :
    x ∈ hereditarilyFinite.{u}.carrier ↔ rank x < ω :=
  mem_vonNeumann

/-- A bundled universe is determined by its underlying set. -/
theorem GrothendieckUniverse.carrier_injective :
    Function.Injective (GrothendieckUniverse.carrier.{u}) := by
  rintro ⟨U, hU⟩ ⟨V, hV⟩ (rfl : U = V)
  rfl

/-- The underlying set of a bundled universe is transitive. -/
theorem GrothendieckUniverse.isTransitive_carrier (U : GrothendieckUniverse.{u}) :
    U.carrier.IsTransitive :=
  U.isGrothendieckUniverse.isTransitive

/-- No bundled universe has the non-empty hereditarily finite sets as its underlying set. -/
theorem GrothendieckUniverse.carrier_ne_vonNeumann_omega0_sdiff (U : GrothendieckUniverse.{u}) :
    U.carrier ≠ (V_ ω \ {∅} : ZFSet.{u}) := fun h =>
  not_isGrothendieckUniverse_vonNeumann_omega0_sdiff (h ▸ U.isGrothendieckUniverse)

/-- No bundled universe has the stage `V_ (ω + ω)` as its underlying set: that stage is
transitive and closed under pairs and power sets, but not under the union of a family indexed by
its member `ω`. -/
theorem carrier_ne_vonNeumann_omega0_add_omega0 (U : GrothendieckUniverse.{u}) :
    U.carrier ≠ (V_ (ω + ω) : ZFSet.{u}) := fun h =>
  not_isGrothendieckUniverse_vonNeumann_omega0_add_omega0 (h ▸ U.isGrothendieckUniverse)

/-- A bundled universe other than the empty one contains the hereditarily finite sets. -/
theorem GrothendieckUniverse.carrier_hereditarilyFinite_subset (U : GrothendieckUniverse.{u})
    (hU : U.carrier ≠ ∅) : hereditarilyFinite.{u}.carrier ⊆ U.carrier :=
  U.isGrothendieckUniverse.vonNeumann_omega0_subset hU

end ZFSet
