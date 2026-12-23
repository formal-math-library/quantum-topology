/-
Twins across the changes of the tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces

/-!
# Twins and sides

The twin of a trace crosses the sides that the trace crosses.  For every flag and number, also
without a trace there, the twin commutes with the change of the tetrahedron.

## Main results

* `NormalSurfaces.Haken.Naming.crossesSide_twin`: twins cross the same sides.
* `NormalSurfaces.Haken.Naming.twin_sheetFlip`: twins in the other tetrahedron.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- **The twin crosses the sides that the trace crosses.** -/
theorem crossesSide_twin {p : CellFlag x × ℕ} {s t : Fin 3}
    (hc : CrossesSide p.1 (N.names s) (N.names t) p.2) :
    CrossesSide (N.twin p).1 (N.names s) (N.names t) (N.twin p).2 := by
  obtain ⟨φ, h⟩ := p
  have ht := isTrace_of_crossesSide hc
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · dsimp only at hc ht ⊢
    have hlt := N.index_add_one_lt ht
    have hT : c < N.total φ := by
      have := ht.isRegion.2.le_total N
      omega
    have hv : ∀ r, stackHeight
        (edgeStack (N.names r) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1) ≤
          2 * N.total φ := fun r => by
      have h₁ := Nat.count_monotone
        (fun i => edgeStack (N.names r) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
        (show φ.index + 1 + 1 ≤ edgeCount x φ.edge by omega)
      have h₂ := Nat.count_monotone
        (fun i => edgeStack (N.names r) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
        hlt.le
      rw [N.count_names] at h₁ h₂
      unfold stackHeight
      omega
    have key : ∀ r, 2 * c < flagHeight (N.names r) φ ↔ 2 * c + 1 < stackHeight
        (edgeStack (N.names r) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1) :=
      fun r => two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
    rw [N.twin_even ht]
    simp only [CrossesSide, key] at hc
    simp only [CrossesSide, upperTwin, N.flagHeight_upperFlag _ φ hlt _ rfl]
    have hs := hv s
    have ht := hv t
    split_ifs <;> omega
  · dsimp only at hc ht ⊢
    have hpos := N.index_pos ht
    have key : ∀ r, 2 * c + 1 < flagHeight (N.names r) φ ↔
        2 * c < flagHeight (N.names r) (lowerFlag φ) := fun r => by
      refine two_mul_succ_lt_stackHeight_iff.trans (Iff.trans ?_ two_mul_lt_stackHeight_iff.symm)
      rw [show (lowerFlag φ).index + 1 = φ.index from Nat.succ_pred_eq_of_pos hpos]
      rfl
    rw [N.twin_odd]
    simpa only [CrossesSide, key] using hc

/-- **Twins in the other tetrahedron.** -/
theorem twin_sheetFlip (φ : CellFlag x) (h : ℕ) :
    N.twin (g.sheetFlip hx φ, h) = (g.sheetFlip hx (N.twin (φ, h)).1, (N.twin (φ, h)).2) := by
  have hedge : edgeCount x (g.sheetFlip hx φ).edge = edgeCount x φ.edge :=
    edgeCount_sheet hx (flagColumn φ)
  unfold Naming.twin
  dsimp only
  by_cases hm : h % 2 = 0
  · simp only [if_pos hm]
    by_cases hi : φ.index + 1 < edgeCount x φ.edge
    · have hi' : (g.sheetFlip hx φ).index + 1 < edgeCount x (g.sheetFlip hx φ).edge :=
        hedge.symm ▸ hi
      rw [dif_pos hi, dif_pos hi']
      refine Prod.ext (sheetFlip_flagAt hx (flagColumn φ) hi hi').symm ?_
      show (if φ.index + 1 < arcSum x (g.partner (φ.tetrahedron, φ.face))
          (g.vertexMap (φ.tetrahedron, φ.face) φ.corner) then _ else _) = _
      rw [← hx (φ.tetrahedron, φ.face) φ.corner,
        show N.total (g.sheetFlip hx φ) = N.total φ from N.columnTotal_sheet (flagColumn φ)]
      rfl
    · rw [dif_neg hi, dif_neg (show ¬ (g.sheetFlip hx φ).index + 1 <
        edgeCount x (g.sheetFlip hx φ).edge from hedge.symm ▸ hi)]
  · simp only [if_neg hm]
    rfl

end NormalSurfaces.Haken.Naming
