/-
The sides of one plate come from one listed plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting

/-!
# The receivers of one plate

Sides of plate data that follow one another are sides of one of the listed plates, so their
receivers are listed together.

## Main results

* `PlateData.IsPlateOf.exists_of_sameCycle`: the receivers at sides of one plate.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- **The receivers at sides of one plate are listed in one plate.** -/
theorem PlateData.IsPlateOf.exists_of_sameCycle {D : C.PlateData} {kept : Finset (Fin C.size)}
    {plates : List (List (Fin C.size) × ℕ)} (h : D.IsPlateOf kept plates) {i k : Fin D.sides}
    (hik : D.succ.SameCycle i k) {e e' : Fin C.size} (he : D.side i = some e)
    (he' : D.side k = some e') : ∃ p ∈ plates, e ∈ p.1 ∧ e' ∈ p.1 := by
  have hi : i.1 < (plateRows 0 plates).length := by simp [← h.rows_eq]
  obtain ⟨p, hp, off, m, hm, him, hrow⟩ := exists_block_plateRows plates 0 i.1 hi
  set n := p.1.length + p.2
  let inBlock : Fin D.sides → Prop := fun j => ∃ l < n, j.1 = off + l
  have key : ∀ j, inBlock j → (∀ a, D.side j = some a → a ∈ p.1) ∧ inBlock (D.succ j) := by
    rintro j ⟨l, hl, hj⟩
    have e := hrow l hl
    rw [← h.rows_eq, ← hj, List.getElem?_ofFn, dif_pos j.2] at e
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at e
    refine ⟨fun a ha => List.mem_of_getElem? (e.1.symm.trans ha), _, Nat.mod_lt _ (by omega), e.2.1⟩
  obtain ⟨t, ht⟩ := hik.exists_nat_pow_eq
  have hblock : ∀ t, inBlock ((D.succ ^ t) i) := by
    intro t
    induction t with
    | zero => exact ⟨m, hm, him⟩
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (key _ ih).2
  exact ⟨p, hp, (key i ⟨m, hm, him⟩).1 e he, (key k (ht ▸ hblock t)).1 e' he'⟩

end NormalSurfaces.Knottedness.PatternedComplex
