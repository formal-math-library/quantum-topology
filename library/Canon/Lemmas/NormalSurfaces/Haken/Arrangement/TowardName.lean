/-
The sides of twins towards a name.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces

/-!
# Sides towards a name

Of the two regions beside a trace one is on the side of the height of a given name in the flag.
At the twin the region on that side belongs to the other summand: two sheets that cross turn to
one side together.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsToward`: a side of a trace is towards a name.

## Main results

* `NormalSurfaces.Haken.Naming.isToward_not`: one side of the two is towards a name.
* `NormalSurfaces.Haken.Naming.isToward_twin`: at the twin it is of the other summand.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The side `j` of a trace is towards the height of the name `s`. -/
def IsToward (s : Fin 3) (p : CellFlag x × ℕ) (j : Bool) : Prop :=
  p.2 < flagHeight (N.names s) p.1 ↔ p.2 < (traceSide p j).2

/-- One side of the two is towards a name. -/
theorem isToward_not (s : Fin 3) (p : CellFlag x × ℕ) (j : Bool) :
    N.IsToward s p (!j) ↔ ¬N.IsToward s p j := by
  unfold IsToward traceSide
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> cases j <;> simp [h]

/-- **At the twin the side towards a name is of the other summand.** -/
theorem isToward_twin (s : Fin 3) {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.IsToward s (N.twin p) (!j) ↔ N.IsToward s p j := by
  obtain ⟨φ, h⟩ := p
  obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
  · dsimp only at hp
    have hlt := N.index_add_one_lt hp
    have hv := N.stackHeight_le (flagColumn φ) s (k := φ.index + 1) hlt
    have hT : 2 * c + 1 ≤ 2 * N.total φ := hp.isRegion.2.le_total N
    have key : 2 * c < flagHeight (N.names s) φ ↔ 2 * c + 1 < stackHeight
        (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far) (φ.index + 1) :=
      two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
    have hv' : stackHeight (edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far)
        (φ.index + 1) ≤ 2 * N.total φ := hv
    rw [N.twin_even hp]
    unfold IsToward
    simp only [upperTwin, N.flagHeight_upperFlag s φ hlt _ rfl, traceSide, key]
    by_cases h₁ : φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner <;> cases j <;>
      simp [h₁, Nat.add_mod] <;> omega
  · dsimp only at hp
    have hpos := N.index_pos hp
    have key : 2 * c + 1 < flagHeight (N.names s) φ ↔
        2 * c < flagHeight (N.names s) (lowerFlag φ) := by
      refine two_mul_succ_lt_stackHeight_iff.trans (Iff.trans ?_ two_mul_lt_stackHeight_iff.symm)
      rw [show (lowerFlag φ).index + 1 = φ.index from Nat.succ_pred_eq_of_pos hpos]
      rfl
    rw [N.twin_odd]
    unfold IsToward
    rw [key]
    unfold traceSide
    cases j <;> simp [Nat.add_mod]

end NormalSurfaces.Haken.Naming
