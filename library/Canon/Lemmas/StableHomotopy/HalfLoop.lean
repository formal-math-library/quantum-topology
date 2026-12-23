import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.SmashSpace

/-!
# A loop in a suspension that is not symmetric in the time

For a point `x` of the `n`-th space of a spectrum `Y`, the loop `halfLoop Y n x` in `Y_n ∧ S¹`
runs once around `t ↦ [x, t]` in the first half of the time and then rests at the base point.
It is used to tell apart two actions of `ℤ/2` on loops: the one that reflects the time of a loop
and the one that reflects the circle coordinate of its points.
-/

universe u

namespace SequentialSpectrum

open scoped unitInterval

variable (Y : SequentialSpectrum.{u}) (n : ℕ) (x : Y.space n)

/-- The loop in `Y_n ∧ S¹` that runs once around `t ↦ [x, t]` in the first half of the time and
then rests at the base point. -/
noncomputable def halfLoop : Path (Y.suspension.base n) (Y.suspension.base n) :=
  (show Path (Y.suspension.base n) (Y.suspension.base n) from Hom.app Y.loopUnit n x).trans
    (Path.refl _)

/-- In the first half of the time the loop passes through `[x, 2t]`. -/
theorem halfLoop_apply_of_le (t s : I) (ht : (t : ℝ) ≤ 1 / 2) (hs : (s : ℝ) = 2 * t) :
    halfLoop Y n x t = Y.suspensionMk n (x, s) := by
  rw [halfLoop, Path.trans_apply, dif_pos ht]
  exact congrArg (fun u : I => Y.suspensionMk n (x, u)) (Subtype.ext hs.symm)

/-- In the second half of the time the loop rests at the base point. -/
theorem halfLoop_apply_of_lt (t : I) (ht : 1 / 2 < (t : ℝ)) :
    halfLoop Y n x t = Y.suspension.base n := by
  rw [halfLoop, Path.trans_apply, dif_neg (not_le.2 ht)]
  rfl

variable {Y n x} in
/-- The class `[x, t]` in `Y_n ∧ S¹` of a point `x` other than the base point and a time `t` other
than the two end points is not the base point. -/
theorem suspensionMk_ne_base (hx : x ≠ Y.base n) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Y.suspensionMk n (x, t) ≠ Y.suspension.base n := fun h =>
  hx (congrArg Prod.fst (smashSpace_mk_injective_of_not_isCollapsed Y I {0, 1} n
    (p := (x, t)) (q := (Y.base n, 0))
    (fun hc => hc.elim hx fun hc' => hc'.elim h0 fun hc'' => h1 (Set.mem_singleton_iff.1 hc''))
    h))

end SequentialSpectrum
