/-
Families of injective self-maps of the real line keep the order of two points.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Families of injective self-maps of the line

A family of injective self-maps of the real line, continuous in time and point together, cannot
exchange two points: the difference of their images is a continuous function of the time that
never vanishes.  So an isotopy of the line never joins an increasing homeomorphism to a
decreasing one.

## Main statements

* `Manifold.LineFamily.lt_of_continuous_injective`: the order of the images of two points is
  the same at all times.
* `Manifold.LineFamily.neg_ne_of_continuous_injective`: such a family that starts at `x ↦ -x`
  never reaches a map fixing two different points.
-/

namespace Manifold.LineFamily

/-- Along a family `F t` of injective self-maps of the line, continuous in time and point
together, the order of the images of two points does not change. -/
theorem lt_of_continuous_injective {F : ℝ → ℝ → ℝ}
    (hc : Continuous fun p : ℝ × ℝ => F p.1 p.2) (hinj : ∀ t, Function.Injective (F t))
    {a b : ℝ} (h0 : F 0 a < F 0 b) (t : ℝ) : F t a < F t b := by
  have hab : a ≠ b := fun h => by
    rw [h] at h0
    exact lt_irrefl _ h0
  have hg : Continuous fun r : ℝ => F r b - F r a :=
    (hc.comp (continuous_id.prodMk continuous_const)).sub
      (hc.comp (continuous_id.prodMk continuous_const))
  by_contra hcon
  have h1 : F t b - F t a ≤ 0 := by linarith [not_lt.1 hcon]
  have h2 : 0 < F 0 b - F 0 a := by linarith
  have h3 : (0 : ℝ) ∈ Set.uIcc (F 0 b - F 0 a) (F t b - F t a) :=
    Set.mem_uIcc.2 (Or.inr ⟨h1, h2.le⟩)
  obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hg.continuousOn h3
  have hr' : F r b - F r a = 0 := hr
  exact hab (hinj r (sub_eq_zero.1 hr').symm)

/-- A family of injective self-maps of the line, continuous in time and point together, that
starts at the reflection `x ↦ -x` never reaches a map that fixes two different points. -/
theorem neg_ne_of_continuous_injective {F : ℝ → ℝ → ℝ}
    (hc : Continuous fun p : ℝ × ℝ => F p.1 p.2) (hinj : ∀ t, Function.Injective (F t))
    (h0 : ∀ x, F 0 x = -x) {a b : ℝ} (hab : a ≠ b) (t : ℝ) (ha : F t a = a) (hb : F t b = b) :
    False := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h1 := lt_of_continuous_injective hc hinj (a := b) (b := a) (by rw [h0, h0]; linarith) t
    rw [ha, hb] at h1
    exact lt_asymm h h1
  · have h1 := lt_of_continuous_injective hc hinj (a := a) (b := b) (by rw [h0, h0]; linarith) t
    rw [ha, hb] at h1
    exact lt_asymm h h1

end Manifold.LineFamily
