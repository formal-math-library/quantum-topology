/-
The sides of the plate of a group.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.PlateGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.RestComponents

/-!
# The sides of the plate of a group

The sides of the plate of a group are numbered along its chain, the lake sides last. They are the
sides of one plate.

## Main definitions

* `PlateData.IsNumbering`: the sides of the plate of a group in the order of its chain.

## Main results

* `PlateData.IsPlateOf.exists_isNumbering`: each listed group has such a numbering.
* `PlateData.IsNumbering.sameCycle_iff`: the numbered sides are those of one plate.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

namespace PlateData

/-- The sides of the plate of a group, numbered along its chain, the lake sides last. -/
structure IsNumbering (D : C.PlateData) (r : C.CapRecord)
    (e : Fin (r.out.length + (r.lakes : ℕ)) → Fin D.sides) : Prop where
  /-- No side is numbered twice. -/
  injective : Function.Injective e
  /-- The first sides are glued to the receivers in their order, the others are lakes. -/
  side_eq : ∀ k, D.side (e k) = (r.out.map C.glue)[(k : ℕ)]?
  /-- They follow one another round the plate. -/
  succ_eq : ∀ k, D.succ (e k) =
    e ⟨((k : ℕ) + 1) % (r.out.length + (r.lakes : ℕ)), Nat.mod_lt _ (Fin.pos k)⟩
  /-- Only the edge between two lake sides is marked. -/
  line_eq : ∀ k, D.line (e k) =
    (decide ((r.lakes : ℕ) = 2) && decide ((k : ℕ) = r.out.length))

variable {D : C.PlateData} {r : C.CapRecord}

/-- **Each listed group has its numbering.** -/
theorem IsPlateOf.exists_isNumbering {K : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : D.IsPlateOf K (C.receivedPlates rs)) (hr : r ∈ rs) :
    ∃ e, D.IsNumbering r e := by
  obtain ⟨off, hrow⟩ :=
    exists_offset_of_mem (List.mem_map.2 ⟨r, hr, rfl⟩ :
      (r.out.map C.glue, (r.lakes : ℕ)) ∈ C.receivedPlates rs)
  obtain ⟨e, hside, hsucc, hval⟩ := h.exists_sides hrow
  have hn : r.out.length + (r.lakes : ℕ) = (r.out.map C.glue).length + (r.lakes : ℕ) := by simp
  refine ⟨e ∘ Fin.cast hn, ⟨fun k l hkl => ?_, fun k => hside _, fun k => ?_, fun k => ?_⟩⟩
  · have := congrArg Fin.val hkl
    simp only [Function.comp_apply, hval, Fin.val_cast] at this
    exact Fin.ext (by omega)
  · simp only [Function.comp_apply, hsucc]
    exact congrArg e (Fin.ext (by simp))
  · have he := hrow (k : ℕ) (hn ▸ k.2)
    have hv := hval (Fin.cast hn k)
    have hrows : _ = plateRows 0 (rs.map fun r => (r.out.map C.glue, (r.lakes : ℕ))) := h.rows_eq
    rw [← hrows, List.getElem?_ofFn] at he
    split_ifs at he with hj
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rw [Function.comp_apply, show e (Fin.cast hn k) = ⟨_, hj⟩ from Fin.ext hv, he.2.2]
    simp

namespace IsNumbering

variable {e : Fin (r.out.length + (r.lakes : ℕ)) → Fin D.sides} (h : D.IsNumbering r e)
include h

/-- The numbered sides are the sides of one plate. -/
theorem sameCycle_iff (k : Fin (r.out.length + (r.lakes : ℕ))) (i : Fin D.sides) :
    D.succ.SameCycle (e k) i ↔ ∃ l, i = e l := by
  constructor
  · rintro hi
    obtain ⟨n, rfl⟩ := hi.exists_nat_pow_eq
    clear hi
    induction n with
    | zero => exact ⟨k, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨_, by rw [pow_succ', Perm.mul_apply, hl, h.succ_eq]⟩
  · rintro ⟨l, rfl⟩
    have hall : ∀ m, ∀ hm : m < r.out.length + (r.lakes : ℕ),
        D.succ.SameCycle (e ⟨0, Fin.pos k⟩) (e ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => exact fun _ => .refl _ _
      | succ m ih =>
        intro hm
        have := h.succ_eq ⟨m, by omega⟩
        simp only [Nat.mod_eq_of_lt hm] at this
        exact this ▸ (ih (by omega)).apply_right
    exact (hall k k.2).symm.trans (hall l l.2)

end IsNumbering

end PlateData

end NormalSurfaces.Knottedness.PatternedComplex
