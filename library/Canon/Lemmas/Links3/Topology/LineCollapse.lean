/-
A point of the real line with a bicollar, and maps of the line to the circle.
-/
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A point of the real line

The origin of the real line has the whole line as a bicollar.  One map of the line to the circle
runs once round the circle between `-1` and `1` and is constant elsewhere, the other never stops.

* `Published3.Links.lineBicollar`, `Published3.Links.lineTurn`, `Published3.Links.lineSpiral`
-/

noncomputable section

namespace Published3.Links

/-- The origin of the real line, as a map of a point. -/
def lineOrigin : C(Unit, ℝ) := ContinuousMap.const Unit 0

/-- The real line as a bicollar of the origin. -/
def lineBicollar : lineOrigin.Bicollar where
  toFun := ⟨Prod.snd, continuous_snd⟩
  isOpenEmbedding := (Homeomorph.punitProd ℝ).isOpenEmbedding
  zero _ := rfl

/-- The map that runs once round the circle between `-1` and `1`. -/
def lineTurn : C(ℝ, Circle) :=
  ⟨fun t => Circle.exp (Real.pi * (max (-1) (min t 1) + 1)), by fun_prop⟩

/-- The map that runs round the circle at the same speed everywhere. -/
def lineSpiral : C(ℝ, Circle) := ⟨fun t => Circle.exp (Real.pi * (t + 1)), by fun_prop⟩

/-- Between `-1` and `1` the first map has the speed of the second. -/
theorem lineTurn_apply {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) : lineTurn t = lineSpiral t := by
  show Circle.exp _ = Circle.exp _
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- Elsewhere the first map has the value one. -/
theorem lineTurn_apply_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (-1) 1) : lineTurn t = 1 := by
  show Circle.exp _ = 1
  rcases lt_or_ge t (-1) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h.le]
    simp
  · have h1 : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
    rw [min_eq_right h1.le, max_eq_right (by norm_num), one_add_one_eq_two, mul_comm,
      Circle.exp_two_pi]

/-- The points outside the collar of the origin. -/
theorem notMem_image_lineBicollar {t : ℝ} :
    t ∉ lineBicollar.toFun '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) ↔ t ∉ Set.Icc (-1) 1 :=
  not_congr ⟨fun ⟨_, hp, h⟩ => h ▸ hp.2, fun h => ⟨((), t), ⟨trivial, h⟩, rfl⟩⟩

/-- The second map goes on turning outside the collar. -/
theorem lineSpiral_two : lineSpiral 2 ≠ 1 := by
  intro h
  have h1 : (lineSpiral 2 : ℂ) = 1 := congrArg Subtype.val h
  rw [show lineSpiral 2 = Circle.exp (Real.pi * (2 + 1)) from rfl, Circle.coe_exp] at h1
  push_cast at h1
  rw [show (Real.pi * (2 + 1) * Complex.I : ℂ) = Real.pi * Complex.I + 2 * Real.pi * Complex.I by
    ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I] at h1
  norm_num at h1

end Published3.Links

end
