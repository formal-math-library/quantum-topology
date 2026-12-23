import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Canon.Lemmas.Port.Knot.CurveFamily.PushOff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linking numbers are invariants of isotopy
-/

noncomputable section

open scoped ContDiff

namespace Port

/-- A composite with a change of parameter that preserves the circle is periodic. -/
lemma periodic_comp_circleReparam {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    (h : CircleReparam) : Function.Periodic (fun t => f (h.toFun t)) 1 := fun t => by
  simp [h.map_add_one, hf _]

/-- The path of reparametrisations from the identity to `h`. -/
def CircleReparam.path (h : CircleReparam) (u : ℝ) : CircleReparam where
  toFun t := (1 - Real.smoothTransition u) * t + Real.smoothTransition u * h.toFun t
  smooth := (contDiff_const.mul contDiff_id).add (contDiff_const.mul h.smooth)
  deriv_pos t := by
    have hd : deriv (fun t => (1 - Real.smoothTransition u) * t +
        Real.smoothTransition u * h.toFun t) t =
        1 - Real.smoothTransition u + Real.smoothTransition u * deriv h.toFun t := by
      simpa [Pi.add_def] using (((hasDerivAt_id t).const_mul (1 - Real.smoothTransition u)).add
        ((h.differentiable t).hasDerivAt.const_mul _)).deriv
    rw [hd]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases eq_or_lt_of_le h1 with e | e
    · rw [e]; linarith [h.deriv_pos t]
    · nlinarith [h.deriv_pos t]
  map_add_one t := by rw [h.map_add_one]; ring

lemma CircleReparam.contDiff_path (h : CircleReparam) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (h.path p.1).toFun p.2 :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (h.smooth.comp contDiff_snd))

end Port
