import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.PieceDiscs

/-!
# The upper circles do not meet

The circles of different pieces, of different components and of pieces and components are
disjoint, and the circle of a piece, lying in the plane, misses every circle above it.

## Main results

* `Canon.SurgeryDiagram.disjoint_pieceCurve`, `Canon.SurgeryDiagram.disjoint_componentCurves`,
  `Canon.SurgeryDiagram.disjoint_componentCurve_pieceCurve`;
* `Canon.SurgeryDiagram.disjoint_pieceCurve_of_pos`.
-/

noncomputable section

open Set
open scoped ContDiff Manifold

namespace Canon.SurgeryDiagram

open BraidSurgery (flow Role)

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

/-- Circles of different pieces are disjoint. -/
theorem disjoint_pieceCurve {t t' : Fin (codeWord w).length} (h : t ≠ t') :
    Disjoint (pieceCurve w t).range (pieceCurve w t').range :=
  disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ =>
    h (stripPoint_pieceLoop_eq w (congrArg RegularFunction.incl (ha.trans hb.symm))).1

variable {x y : BraidSurgery.Place (codeWord w)} (hx : x ∈ (flow (codeWord w)).support)

/-- Circles of different components are disjoint. -/
theorem disjoint_componentCurves (hy : y ∈ (flow (codeWord w)).support)
    (h : ¬(flow (codeWord w)).SameCycle x y) :
    Disjoint (componentCurve w x hx).range (componentCurve w y hy).range :=
  disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ =>
    h (stripPoint_trackLoop_eq w hx hy (congrArg RegularFunction.incl (ha.trans hb.symm))).1

/-- The circle of a component misses the circles of the pieces. -/
theorem disjoint_componentCurve_pieceCurve (t : Fin (codeWord w).length) :
    Disjoint (componentCurve w x hx).range (pieceCurve w t).range := by
  refine disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => ?_
  obtain ⟨S, m, hS, hp, hs⟩ := exists_isTrackSpot w x hx (trackPeriod w x * a)
  obtain ⟨S', m', hS', hp', hs'⟩ := exists_isPieceSpot w t (piecePeriod w t * b + 1)
  obtain rfl := Spot.point_injOn hS hS'
    (hp.trans ((congrArg RegularFunction.incl (ha.trans hb.symm) :).trans hp'.symm))
  cases S with
  | lane t' q r u =>
    obtain ⟨rfl, -⟩ := hs
    obtain ⟨j, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hs' <;> simp at h
  | handle t' r p =>
    obtain ⟨i, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hs <;>
      obtain ⟨h, -⟩ | ⟨h, -⟩ | ⟨j, r', h, -, -, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := hs' <;>
      simp_all

/-- The circle of a piece misses the circles above the plane. -/
theorem disjoint_pieceCurve_of_pos (t : Fin (codeWord w).length)
    {γ : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet}
    (hγ : ∀ s, 0 < RegularFunction.incl (γ s) 2) : Disjoint (pieceCurve w t).range γ.range :=
  disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => (hγ b).ne' <| by
    rw [hb, ← ha]
    exact pieceCurve_height w t a

/-- The rim of the hole of a handle is above the plane. -/
theorem handlePoint_rimDisc_pos (t : Fin (codeWord w).length) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < handlePoint w t (rimDisc z) 2 := by
  have h := (abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).1
  have : handlePoint w t (rimDisc z) 2 = handleScale * (1 + z.im / 2) := by
    rw [handlePoint_eq]
    rfl
  rw [this]
  exact mul_pos handleScale_pos (by linarith)

end Canon.SurgeryDiagram
