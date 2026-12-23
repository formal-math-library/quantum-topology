/-
Handles whose lines leave a part of the ray faster.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle

/-!
# Raised handles

The lines of a handle can be made to leave a part of its ray as fast as one likes, such that nothing
changes elsewhere. This is a barrier for the fields along the surfaces that arrive on the ray.

## Main definition

* `SeibergWitten.HeegaardPlug.Handle.IsRaised`: handles that differ by a barrier.
-/

open Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- Where the lines of a handle leave the ray, the field has the direction of the ray on the ray
only. -/
theorem Handle.eq_zero_of_field (H : Handle w d) {p : ℂ × ℝ}
    (hp : p ∈ rayDomain H.tubeLength H.tubeWidth) (hm : 0 < H.rate p.1.re)
    (h₁ : H.field (spacePoint p) 1 = 0) (h₂ : H.field (spacePoint p) 2 = 0) :
    p.1.im = 0 ∧ p.2 = 0 := by
  have h3 := (H.isRayProfile.deriv_mem_Icc p.1.re).2
  rw [H.isFlatRay.field_apply p hp] at h₁ h₂
  have h4 : (H.rate p.1.re - deriv H.speed p.1.re) * p.1.im = 0 := by simpa using h₁
  have h5 : H.rate p.1.re = 0 ∨ p.2 = 0 := by simpa using h₂
  exact ⟨(mul_eq_zero.1 h4).resolve_left fun h => by linarith, h5.resolve_left hm.ne'⟩

/-- The handle `H'` is equal to `H` off the part from `a` to `b` of the ray, and there its lines
leave the ray faster. Near the ray its field has the direction of the ray on the ray only. -/
structure Handle.IsRaised (H H' : Handle w d) (a b : ℝ) : Prop where
  frame_eq : H'.frame = H.frame
  core_eq : H'.core = H.core
  radius_eq : H'.radius = H.radius
  stretch_eq : H'.stretch = H.stretch
  tubeLength_eq : H'.tubeLength = H.tubeLength
  speed_eq : H'.speed = H.speed
  rate_le (t : ℝ) : H.rate t ≤ H'.rate t
  rate_eq (t : ℝ) (ht : t ∉ Icc a b) : H'.rate t = H.rate t
  form_eq (p : EuclideanSpace ℝ (Fin 3)) (hp : p 0 ∉ Icc a b) : H'.form p = H.form p
  eq_zero_of_field (p : ℂ × ℝ) (hp : p ∈ rayDomain H.tubeLength H.tubeWidth)
    (hm : 0 < H.rate p.1.re) (h₁ : H'.field (spacePoint p) 1 = 0)
    (h₂ : H'.field (spacePoint p) 2 = 0) : p.1.im = 0 ∧ p.2 = 0

/-- A handle without a new barrier. -/
theorem Handle.IsRaised.refl (H : Handle w d) (a b : ℝ) : H.IsRaised H a b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => H.eq_zero_of_field⟩

end SeibergWitten.HeegaardPlug
