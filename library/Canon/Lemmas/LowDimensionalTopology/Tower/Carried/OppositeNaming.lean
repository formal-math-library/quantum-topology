/-
The naming with the two summands exchanged.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LeastNaming

/-!
# The opposite naming

Naming every piece, arc and point for the other summand gives a naming with the same crossings,
which names the rest of the coordinates.

## Main definitions

* `LowDimensionalTopology.Tower.oppositeNaming`: the names exchanged.

## Main results

* `LowDimensionalTopology.Tower.isSummand_oppositeNaming`: it names the rest.
* `LowDimensionalTopology.Tower.defect_oppositeNaming`: it has the same crossings.
-/

open NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The sheets of a stack not named are the others. -/
theorem count_add_count_not (u : ℕ → Bool) (n : ℕ) :
    Nat.count (fun i => u i = true) n + Nat.count (fun i => (!u i) = true) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    cases u n <;> simp at ih ⊢ <;> omega

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- The counts of the opposite names along a corner. -/
theorem count_cornerStack_not (m : CellFlag x → Bool) (t : τ) {a b e : Fin 4} (hab : a ≠ b)
    (hae : a ≠ e) (hbe : b ≠ e) :
    Nat.count (fun i => cornerStack (fun φ => !m φ) t hab hae hbe i = true) (arcSum x (t, a) b) +
      Nat.count (fun i => cornerStack m t hab hae hbe i = true) (arcSum x (t, a) b) =
        arcSum x (t, a) b := by
  rw [add_comm, count_congr (u := cornerStack (fun φ => !m φ) t hab hae hbe)
    (v := fun i => !cornerStack m t hab hae hbe i) fun i hi => by
      rw [cornerStack_eq _ _ _ _ hi, cornerStack_eq _ _ _ _ hi]]
  exact count_add_count_not _ _

/-- The counts of the opposite names along an edge. -/
theorem count_edgeStack_not (m : CellFlag x → Bool) (o : OrientedEdge τ) (c : Fin 4)
    (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) {n : ℕ} (hn : n ≤ edgeCount x o) :
    Nat.count (fun i => edgeStack (fun φ => !m φ) o c hca hcb i = true) n +
      Nat.count (fun i => edgeStack m o c hca hcb i = true) n = n := by
  rw [add_comm, count_congr (u := edgeStack (fun φ => !m φ) o c hca hcb)
    (v := fun i => !edgeStack m o c hca hcb i) fun i hi => by
      rw [edgeStack, edgeStack, dif_pos (hi.trans_le hn), dif_pos (hi.trans_le hn)]]
  exact count_add_count_not _ _

/-- **The naming with the two summands exchanged.** -/
def oppositeNaming (N : Naming g hx) : Naming g hx where
  piece φ := !N.piece φ
  arc φ := !N.arc φ
  point φ := !N.point φ
  piece_endFlip φ := by rw [N.piece_endFlip]
  piece_sideFlip φ := by rw [N.piece_sideFlip]
  arc_endFlip φ := by rw [N.arc_endFlip]
  arc_sheetFlip φ := by rw [N.arc_sheetFlip]
  point_sideFlip φ := by rw [N.point_sideFlip]
  point_sheetFlip φ := by rw [N.point_sheetFlip]
  balance_corner t a b e hab hae hbe := by
    have h₁ := count_cornerStack_not N.piece t hab hae hbe
    have h₂ := count_cornerStack_not N.arc t hab hae hbe
    have h₃ := N.balance_corner t a b e hab hae hbe
    omega
  balance_edge o c hca hcb := by
    have h₁ := count_edgeStack_not N.arc o c hca hcb le_rfl
    have h₂ := count_edgeStack_not N.point o c hca hcb le_rfl
    have h₃ := N.balance_edge o c hca hcb
    omega

/-- **The opposite naming names the rest of the coordinates.** -/
theorem isSummand_oppositeNaming {N : Naming g hx} {z : τ × Fin 10 → ℕ} (hz : N.IsSummand z)
    (hzx : z ≤ x) : (oppositeNaming N).IsSummand (x - z) := fun t a b e hab hae hbe => by
  have h₁ := count_cornerStack_not N.piece t hab hae hbe
  rw [hz t a b e hab hae hbe] at h₁
  have h₂ : arcSum (x - z) (t, a) b + arcSum z (t, a) b = arcSum x (t, a) b := by
    rw [← arcSum_add]
    exact congrArg (fun y => arcSum y (t, a) b) (funext fun i => Nat.sub_add_cancel (hzx i))
  show Nat.count (fun i => cornerStack (fun φ => !N.piece φ) t hab hae hbe i = true) _ = _
  omega

/-- **The opposite naming has the same crossings.** -/
theorem defect_oppositeNaming (N : Naming g hx) : (oppositeNaming N).defect = N.defect := by
  refine finsum_congr fun C => ?_
  have h : ∀ s t : Fin 3, stackDefect ((oppositeNaming N).columnNames C s)
      ((oppositeNaming N).columnNames C t) (edgeCount x C.edge) =
      stackDefect (N.columnNames C s) (N.columnNames C t) (edgeCount x C.edge) := by
    have hc : ∀ (s : Fin 3) (i : ℕ), i ≤ edgeCount x C.edge →
        Nat.count (fun j => (oppositeNaming N).columnNames C s j = true) i +
          Nat.count (fun j => N.columnNames C s j = true) i = i := fun s i hi => by
      fin_cases s <;> exact count_edgeStack_not _ C.edge C.face C.face_ne_fst C.face_ne_snd hi
    intro s t
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h₁ := hc s i hi'
    have h₂ := hc t i hi'
    simp only [Nat.dist]
    omega
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0 1) (h 0 2)) (h 1 2)

end LowDimensionalTopology.Tower
