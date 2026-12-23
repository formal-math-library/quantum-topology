/-
The self-writhe of a knot diagram with other kinds of crossings.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Switch

/-!
# The writhe of the changed diagram

At a crossing of strands with opposite directions a crossing of the kind `pos` has the sign
`-1`, one of the other kind `1`, with all strands read as in the picture.  So for a knot diagram
with only such crossings the self-writhe with other kinds of crossings is that of the diagram
plus twice the sum of the exponents of the twists that switch them.

## Main definitions

* `SkeinStructure.LoopExpansion.switchExponent`: the exponent of the twist of a level.

## Main results

* `SkeinStructure.LoopExpansion.selfWrithe_withPos`: the self-writhes.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich Kontsevich.ParenthesizedDiagram

open StrandChord

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The exponent of the twist of the pair at the level `j` when its crossing is made of the kind
`b`. -/
def switchExponent (b : Bool) (j : ℕ) : ℤ :=
  match D.levels[j]? with
  | some (.crossing pos _ _) => if b = pos then 0 else if pos then 1 else -1
  | _ => 0

/-- The left point of the crossing of a level, if it has one. -/
def crossingPlace (j : ℕ) : ℕ :=
  match D.levels[j]? with
  | some (.crossing _ _ i) => i
  | _ => 0

/-- The two points of a crossing are points of the cut above it. -/
theorem mem_cutPoints_crossing {j : ℕ} {pos : Bool} {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hj : j < D.levels.length)
    (hl : D.levels[j] = .crossing pos t i (hi := hi)) :
    (j, i) ∈ Level.cutPoints D.dirs D.levels.length ∧
      (j, i + 1) ∈ Level.cutPoints D.dirs D.levels.length := by
  have hw := Level.Shape.cutWidth_eq hj
  rw [hl] at hw
  have hc := (Level.Shape.width_crossing pos t i hi).1
  refine ⟨D.mem_cutPoints_iff.2 ⟨hj, ?_⟩, D.mem_cutPoints_iff.2 ⟨hj, ?_⟩⟩ <;>
    rw [hw] <;> omega

/-- **The self-writhe with other kinds of crossings** of a knot diagram whose crossings join
opposite directions. -/
theorem selfWrithe_withPos (D : ParenthesizedDiagram 1) (b : ℕ → Bool)
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1)) :
    (withPos D b).selfWrithe 0 =
      D.selfWrithe 0 + 2 * ∑ j ∈ Finset.range D.levels.length, switchExponent D (b j) j := by
  have hlen : (withPos D b).levels.length = D.levels.length := by
    rw [levels_withPos, List.length_mapIdx]
  have hwalk : ∀ x ∈ Level.cutPoints D.dirs D.levels.length, x ∈ D.walk 0 := fun x hx => by
    have h := D.covers.mem_iff.2 hx
    simpa [List.ofFn_succ] using h
  rw [selfWrithe, selfWrithe, List.sum_ofFn, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range (fun j => switchExponent D (b j) j), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Equiv.sum_comp (finCongr hlen.symm) _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hj : (withPos D b).levels[(finCongr hlen.symm j : ℕ)] =
      shapeWithPos (b j) D.levels[(j : ℕ)] := by
    simp [levels_withPos]
  have hget : D.levels[(j : ℕ)]? = some D.levels[(j : ℕ)] := List.getElem?_eq_getElem j.2
  rw [Fin.getElem_fin, Fin.getElem_fin, hj]
  simp only [finCongr_apply, Fin.val_cast, switchExponent, hget]
  cases hl : D.levels[(j : ℕ)] with
  | crossing pos t i =>
    rename_i hi
    have hne := hopp j pos t i hi (hget.trans (congrArg some hl))
    obtain ⟨h1, h2⟩ := mem_cutPoints_crossing D j.2 hl
    have hb : (withPos D b).selfSign 0 j (.crossing (b j) t i (hi := hi)) =
        if b j then -1 else 1 := by
      cases b j <;> simp [selfSign, hwalk _ h1, hwalk _ h2, hne]
    have hD : D.selfSign 0 j (.crossing pos t i (hi := hi)) = if pos then -1 else 1 := by
      cases pos <;> simp [selfSign, hwalk _ h1, hwalk _ h2, hne]
    refine hb.trans (hD.symm ▸ ?_)
    cases pos <;> cases b j <;> simp
  | cap t i => simp [selfSign, shapeWithPos]
  | cup t i => simp [selfSign, shapeWithPos]
  | move rev t i A B C => simp [selfSign, shapeWithPos]

end SkeinStructure.LoopExpansion

end
