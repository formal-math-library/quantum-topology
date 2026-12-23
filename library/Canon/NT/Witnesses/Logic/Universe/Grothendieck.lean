import Canon.Logic.Universe.Grothendieck
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Regular

universe u

namespace NT.Witnesses.Logic.Universe.Grothendieck

open ZFSet Cardinal Order

/-- The von Neumann stage `V_κ` at a regular cardinal `κ` with `preBeth κ.ord = κ` satisfies the
universe axioms (U.I)–(U.IV). -/
theorem isGrothendieckUniverse_vonNeumann_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hb : preBeth κ.ord = κ) : (V_ κ.ord).IsGrothendieckUniverse := by
  have lim : IsSuccLimit κ.ord := isSuccLimit_ord hκ.aleph0_le
  refine ⟨isTransitive_vonNeumann _, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [mem_vonNeumann] at hx hy ⊢
    rw [rank_pair]
    exact max_lt (lim.succ_lt hx) (lim.succ_lt hy)
  · intro x hx
    rw [mem_vonNeumann] at hx ⊢
    rw [rank_powerset]
    exact lim.succ_lt hx
  · intro I hI f hf
    rw [mem_vonNeumann] at hI ⊢
    rw [rank_iUnion]
    have hcard : card I < κ := by
      calc card I ≤ card (V_ (rank I)) := card_mono (subset_vonNeumann_self I)
        _ = preBeth (rank I) := card_vonNeumann _
        _ < preBeth κ.ord := preBeth_lt_preBeth.2 hI
        _ = κ := hb
    refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun i => mem_vonNeumann.1 (hf i)
    rw [← Ordinal.lift_cof, hκ.cof_ord, cardinalMk_coe_sort]
    simpa using hcard

/-- The hereditarily finite sets `V_ω` form a (countable, nonempty) Grothendieck universe. -/
theorem isGrothendieckUniverse_vonNeumann_omega :
    (V_ Ordinal.omega0 : ZFSet.{u}).IsGrothendieckUniverse := by
  have h := isGrothendieckUniverse_vonNeumann_ord isRegular_aleph0
    (by rw [ord_aleph0, preBeth_omega])
  rwa [ord_aleph0] at h

/-- `V_ω` is nonempty: it contains the empty set. -/
theorem empty_mem_vonNeumann_omega : (∅ : ZFSet.{u}) ∈ V_ Ordinal.omega0 := by
  rw [← vonNeumann_zero, vonNeumann_mem_vonNeumann_iff]
  exact Ordinal.omega0_pos

/-- The von Neumann stage `V_κ` of `ZFSet.{u+1}` at the inaccessible cardinal
`κ = Cardinal.univ.{u, u+1}` (the size of Lean's universe `Type u`) is a Grothendieck universe.
-/
theorem vInacc :
    (V_ (Cardinal.univ.{u, u + 1}).ord : ZFSet.{u + 1}).IsGrothendieckUniverse :=
  isGrothendieckUniverse_vonNeumann_ord IsInaccessible.univ.isRegular
    IsInaccessible.univ.preBeth_ord

/-- The universe `V_κ`, `κ = Cardinal.univ.{u, u+1}`, is uncountable: it contains `V_ω` as an
element, hence every hereditarily finite set and the infinite set `V_ω`. -/
theorem vonNeumann_omega_mem_vonNeumann_univ :
    (V_ Ordinal.omega0 : ZFSet.{u + 1}) ∈ V_ (Cardinal.univ.{u, u + 1}).ord := by
  rw [vonNeumann_mem_vonNeumann_iff, ← ord_aleph0, ord_lt_ord]
  exact IsInaccessible.univ.aleph0_lt

/-- The Grothendieck universe `V_ω` of hereditarily finite sets, bundled. -/
noncomputable def hereditarilyFiniteUniverse : ZFSet.GrothendieckUniverse.{u} where
  carrier := V_ Ordinal.omega0
  isGrothendieckUniverse := isGrothendieckUniverse_vonNeumann_omega

/-- The uncountable Grothendieck universe `V_κ ⊆ ZFSet.{u+1}`, `κ = Cardinal.univ.{u, u+1}`
inaccessible, bundled. -/
noncomputable def univInacc : ZFSet.GrothendieckUniverse.{u + 1} where
  carrier := V_ (Cardinal.univ.{u, u + 1}).ord
  isGrothendieckUniverse := vInacc

end NT.Witnesses.Logic.Universe.Grothendieck
