/-
Tables written from codes, in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Restrict
import Canon.Lemmas.NormalSurfaces.PolyTimeTools

/-!
# Writing tables in polynomial time

The table of a closed list of darts given on codes is written in polynomial time, the place of a
code being found with `NormalSurfaces.polyTime_idxOf`.

## Main results

* `DartTable.polyTime_ofCodes`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Complexity.PCode

variable {γ α : Type} [PCode γ] [PCode α] [DecidableEq α]

/-- The table of listed codes under maps given on codes is written in polynomial time. -/
theorem DartTable.polyTime_ofCodes (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    {L : γ → List α} {rot flip glue : γ → α → α} {kind : γ → α → Fin 3} {mark : γ → α → Bool}
    (hL : PolyTime L) (hrot : PolyTime fun p : γ × α => rot p.1 p.2)
    (hflip : PolyTime fun p : γ × α => flip p.1 p.2)
    (hglue : PolyTime fun p : γ × α => glue p.1 p.2)
    (hkind : PolyTime fun p : γ × α => kind p.1 p.2)
    (hmark : PolyTime fun p : γ × α => mark p.1 p.2) :
    PolyTime fun c =>
      DartTable.ofCodes (L c) (rot c) (flip c) (glue c) (kind c) (mark c) := by
  have hplace := fun {f : γ × α → α} (hf : PolyTime f) =>
    polyTime_idxOf heq (hL.comp PolyTime.fst') hf
  exact PolyTime.map
    (g := fun c a => ((L c).idxOf (rot c a), (L c).idxOf (flip c a), kind c a,
      (L c).idxOf (glue c a), mark c a))
    ((hplace hrot).prodMk ((hplace hflip).prodMk
      (hkind.prodMk ((hplace hglue).prodMk hmark)))) hL

end NormalSurfaces.Knottedness
