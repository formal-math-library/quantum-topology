/-
The value of a drawing does not depend on the lifts of the angles.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftCube
import Canon.Lemmas.Skein.SLnCounit.AngleShiftSteps
import Canon.Lemmas.Skein.SLnCounit.AngleShiftSwept

/-!
# Changing the lifts of the angles

When the least angle at a vertex is raised by one turn, both resolved drawings deform to pictures
that differ by sweeping the first leg over the top of the coupon, so they have the same value.
Hence the value of a drawing depends on the angles only up to whole turns.

## Main results

* `Skein.SLnCounit.drawingVal_eq_of_angle_step`: one step.
* `Skein.SLnCounit.drawingVal_eq_of_angle_shift`: the angles matter up to whole turns.
-/

open Real Set Filter
open scoped Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **Raising the least angle at one vertex by a turn keeps the value.** -/
theorem drawingVal_eq_of_angle_step {m : ℕ} {N : Net (m + 1)} {D : Drawing N} {C C' : Choice N}
    (hD : D.IsGood) {c : Fin N.vertices} (hC : C.IsAdapted D) (hC' : C'.IsAdapted D)
    (hup : C'.up = C.up)
    (hfirst : C'.angle (C.legOrder c 0).1 = C.angle (C.legOrder c 0).1 + 2 * π)
    (hother : ∀ x, x ≠ (C.legOrder c 0).1 → C'.angle x = C.angle x) :
    drawingVal v D C = drawingVal v D C' := by
  obtain ⟨δ, r, h⟩ := drawingVal_eq v hD hC
  obtain ⟨δ', r', h'⟩ := drawingVal_eq v hD hC'
  obtain ⟨η, ⟨hη, hη'⟩, ⟨-, e⟩, ⟨-, e'⟩⟩ :=
    (((eventually_bentFits (h.mono fun _ he => he.1) c).and
      (eventually_bentFits (h'.mono fun _ he => he.1) c)).and (h.and h')).exists
  have hy := isRow_rowPlace (m + 1)
  have hy' := isSweptRow_rowPlace m
  rw [← e, ← e', ← bentVal_straightPicture v hη hy, ← bentVal_sweptPicture v hη' hy']
  exact bentVal_straight_eq_swept v hη hη' hup hfirst hother

/-- **The value of a drawing depends on the angles only up to whole turns.** -/
theorem drawingVal_eq_of_angle_shift {n : ℕ} [NeZero n] {N : Net n} {D : Drawing N}
    {C C' : Choice N} (hD : D.IsGood) (hC : C.IsAdapted D) (hC' : C'.IsAdapted D)
    (hup : C'.up = C.up)
    (hk : ∀ x w, N.attach x = .inr w → ∃ k : ℤ, C'.angle x = C.angle x + 2 * π * k) :
    drawingVal v D C = drawingVal v D C' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact drawingVal_eq_of_angle_shift_of_step v
    (fun _ _ _ h h' e1 e2 e3 => drawingVal_eq_of_angle_step v hD h h' e1 e2 e3) hC hC' hup hk

end Skein.SLnCounit

end
