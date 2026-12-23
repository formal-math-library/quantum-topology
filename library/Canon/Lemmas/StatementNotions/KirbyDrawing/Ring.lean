/-
The planar diagram of a dotted unknot around vertical strands.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.TiltedDisk
import Canon.StatementNotions.DrawnTangle

/-!
# A dotted unknot around vertical strands

## Main results

* `StatementNotions.KirbyTangle.hasRegularProjection_of_disk`: vertical strands and a dotted unknot
  around them have a planar diagram if the disk is tilted.
* `StatementNotions.KirbyDrawing.hasRegularProjection_ring`.
-/

open Set TangleB

namespace StatementNotions

/-- Vertical strands and a tilted dotted unknot around them have a planar diagram. -/
theorem KirbyTangle.hasRegularProjection_of_disk {a c : ℕ} {K : KirbyTangle a c 1} {v : List Bool}
    {b k : ℝ} (hk : k ≠ 0) (hK : K.orientedCarrier = (strands v).orientedCarrier)
    (hd : ∀ w, K.disk 0 w = (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re,
      b * w.im, 1 / 2 + k * w.im)) : K.HasRegularProjection :=
  ⟨hasGenericProjection_eraseDots_of_disk hk hK fun w _ => hd w, fun i j w _ w' _ e =>
    ⟨Subsingleton.elim _ _, eq_of_proj_disk_eq (s := univ) hk (fun w _ => hd w) trivial trivial
      (by rwa [Subsingleton.elim i 0, Subsingleton.elim j 0] at e)⟩⟩

theorem KirbyTangle.disk_ring (v : List Bool) (s : Bool) (i : Fin 1) (w : ℂ) : (ring v s).disk i w =
    (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * w.re,
      cond s w.im (-w.im) / 2, 1 / 2 + cond s w.im (-w.im) / 4) := by
  cases s <;> rfl

/-- The dotted unknot around vertical strands has a planar diagram. -/
theorem KirbyDrawing.hasRegularProjection_ring (v : List Bool) (s : Bool) :
    (KirbyTangle.ring v s).HasRegularProjection := by
  refine KirbyTangle.hasRegularProjection_of_disk (b := cond s (1 / 2) (-1 / 2))
    (k := cond s (1 / 4) (-1 / 4)) (by cases s <;> norm_num) rfl fun w => ?_
  rw [KirbyTangle.disk_ring]
  cases s <;> simp <;> constructor <;> ring

end StatementNotions
