/-
First properties of least surfaces in good stages.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeNull
import Canon.Lemmas.NormalSurfaces.Knottedness.Least
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing

/-!
# Least surfaces meet the lakes and are no small discs

A surface whose boundary has a colouring in the lakes separates, as mod two the colours are values
at the vertices that account for its boundary. So a connected two-sided surface of non-zero class
has a boundary, and in a useful complex it is no disc crossing the pattern at most three times.

## Main results

* `PatternedComplex.Pattern.IsColouring.isNull_count`.
* `PatternedComplex.Pattern.IsLeastSurface.exists_lake_point`.
* `PatternedComplex.Pattern.IsLeastSurface.four_le_crossings_of_isDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern}

/-- The colour changes at every point of an edge. -/
theorem IsColouring.colour_eq_zero_add {col : Place P.count → Bool} (hc : P.IsColouring col)
    {d : Fin C.size} (hd : C.kind d = .lake) (i : ℕ) (hi : i < P.count d + 1) :
    (if col ⟨d, ⟨i, hi⟩⟩ = true then 1 else 0 : ZMod 2) =
      (if col ⟨d, 0⟩ = true then 1 else 0) + i := by
  induction i with
  | zero => rw [Nat.cast_zero, add_zero]; rfl
  | succ i ih =>
    have hp := hc.point ⟨d, ⟨i, by omega⟩⟩ hd
    rw [show (⟨d, ⟨i + 1, hi⟩⟩ : Place P.count) = Point.place ⟨d, ⟨i, by omega⟩⟩ from rfl, hp,
      Nat.cast_succ, ← add_assoc, ← ih (by omega)]
    change (if (!col ⟨d, ⟨i, _⟩⟩) = true then 1 else 0 : ZMod 2) = _
    generalize col ⟨d, ⟨i, _⟩⟩ = b
    revert b
    decide

/-- **A surface with a colouring of its boundary separates.** -/
theorem IsColouring.isNull_count {col : Place P.count → Bool} (hc : P.IsColouring col)
    (hex : C.IsExact (ZMod 2)) (hsph : C.IsSpherical) (hreg : C.HasRegularVertices)
    (hsep : C.HasSeparateCaps) : C.IsNull fun d => (P.count d : ZMod 2) := by
  refine IsExact.isNull_of_lakePotential (c := fun d => if col ⟨d, 0⟩ = true then 1 else 0)
    hex hsph hreg hsep P.isCocycle_count
    (fun d hd => by rw [P.count_eq_zero_of_cap d hd, Nat.cast_zero]) (fun d hd => ?_)
    fun d hd => ?_
  · rw [(hc.colour_eq_of_sameCycle hsep hd (e := C.turn d)
      ⟨1, by rw [zpow_one, turn_apply]⟩).2.1]
  · rw [hc.corner d hd]
    exact hc.colour_eq_zero_add hd (P.count d) (Nat.lt_succ_self _)

namespace IsLeastSurface

variable (h : P.IsLeastSurface) (hG : C.IsGoodStage)
include h hG

/-- A least surface does not separate. -/
theorem not_isNull_count : ¬ C.IsNull fun d => (P.count d : ZMod 2) := fun hn =>
  have ⟨_, hs, hne⟩ := h.1
  hne (hs.isNull_signedCount hG.spherical h.isConnected hn)

/-- **A least surface meets the lakes.** -/
theorem exists_lake_point : ∃ p : Point P.count, C.kind p.1 = .lake := by
  by_contra hno
  refine h.not_isNull_count hG (IsExact.isNull_of_lakePotential (c := 0) hG.exact hG.spherical
    hG.regular hG.separateCaps P.isCocycle_count
    (fun d hd => by rw [P.count_eq_zero_of_cap d hd, Nat.cast_zero]) (fun _ _ => rfl)
    fun d hd => ?_)
  have : P.count d = 0 := Nat.eq_zero_of_not_pos fun hpos => hno ⟨⟨d, ⟨0, hpos⟩⟩, hd⟩
  simp [this]

/-- **A least surface that is a disc crosses the pattern at least four times.** -/
theorem four_le_crossings_of_isDisc (hP : P.IsDisc) : 4 ≤ P.crossings := by
  by_contra hlt
  obtain ⟨col, hcol⟩ := hG.useful P hP (by omega)
  exact h.not_isNull_count hG
    (hcol.isColouring.isNull_count hG.exact hG.spherical hG.regular hG.separateCaps)

end IsLeastSurface

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
