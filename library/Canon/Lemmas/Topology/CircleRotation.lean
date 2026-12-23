/-
Rotations of the circle are isotopic to the identity.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Rotations of the circle

* `Homeomorph.exists_rotation_family`: the rotations by the angles `t θ`, for `t` between `0` and
  `1`, are an isotopy from the identity to the rotation by `θ`.
* `Homeomorph.isotopic_rotation_refl`: so the rotation by `θ` is isotopic to the identity.
-/

open scoped unitInterval

namespace Homeomorph

/-- The stages `z ↦ exp (i t θ) z` of the isotopy from the identity to the rotation by `θ`. -/
theorem exists_rotation_family (θ : ℝ) : ∃ F : C(I × Circle, Circle),
    (∀ t z, (F (t, z) : ℂ) = Complex.exp (Complex.I * t * θ) * z) ∧ (∀ z, F (0, z) = z) ∧
      (∀ z, F (1, z) = Circle.exp θ * z) ∧ ∀ t : I, IsHomeomorph fun z => F (t, z) := by
  refine ⟨⟨fun p => Circle.exp (p.1 * θ) * p.2, by fun_prop⟩, fun t z => ?_, fun z => by simp,
    fun z => by simp, fun t => (Homeomorph.mulLeft (Circle.exp (t * θ))).isHomeomorph⟩
  simp only [ContinuousMap.coe_mk, Circle.coe_mul, Circle.coe_exp]
  push_cast
  ring_nf

/-- **The rotation of the circle by the angle `θ` is isotopic to the identity.** -/
theorem isotopic_rotation_refl (θ : ℝ) :
    (Homeomorph.mulLeft (Circle.exp θ)).IsotopicB (Homeomorph.refl Circle) := by
  obtain ⟨F, -, h0, h1, hF⟩ := exists_rotation_family θ
  exact (isotopic_iff.2 ⟨F, h0, h1, hF⟩).symm

end Homeomorph
