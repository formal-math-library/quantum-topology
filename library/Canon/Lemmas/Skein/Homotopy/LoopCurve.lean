/-
The closed curve of period one traced by a loop.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Homotopy.CoreClass
import Canon.Skein.Cores

/-!
# The periodic curve of a loop

A loop `κ : C(Circle, M)` traces the closed curve `s ↦ κ (exp (2πis))` of period one.  Core
systems (`Skein.Fibred.IsCoreSystem`) are systems of such curves, and the core curves of a framed
link (`Skein.FramedLink.HasCores`) are loops; this file passes between the two.

* `Skein.Homotopy.loopCurve κ`: the curve `s ↦ κ (exp (2πis))`.
* `Skein.Homotopy.isFraming_of_hasCores`: a framed link with core loops `c i` is a framing of the
  curves `loopCurve (c i)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The closed curve of period one traced by the loop `κ`: the curve `s ↦ κ (exp (2πis))`. -/
def loopCurve (κ : C(Circle, M)) (s : ℝ) : M :=
  κ (Circle.exp (2 * Real.pi * s))

omit [ChartedSpace H M] in
/-- The curve of a loop has period one. -/
theorem loopCurve_add_one (κ : C(Circle, M)) (s : ℝ) : loopCurve κ (s + 1) = loopCurve κ s := by
  unfold loopCurve
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

omit [ChartedSpace H M] in
/-- The curve of a loop is continuous. -/
theorem continuous_loopCurve (κ : C(Circle, M)) : Continuous (loopCurve κ) := by
  unfold loopCurve
  fun_prop

omit [ChartedSpace H M] in
/-- The curve of a loop runs through all points of the loop. -/
theorem range_loopCurve (κ : C(Circle, M)) : Set.range (loopCurve κ) = Set.range κ := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨s, rfl⟩

/-- A framed link with the core loops `c i` is a framing of the closed curves traced by these
loops. -/
theorem isFraming_of_hasCores {n : ℕ} {L : FramedLink I M} {c : Fin n → C(Circle, M)}
    (h : L.HasCores c) : IsFraming I L fun i => loopCurve (c i) := by
  obtain ⟨b, hb, hL, hbc⟩ := h
  exact ⟨b, hb, hL, fun i s => (hbc i s).symm⟩

end Skein.Homotopy
