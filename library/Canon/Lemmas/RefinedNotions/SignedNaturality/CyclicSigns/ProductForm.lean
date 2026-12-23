/-
The signs of the half turn of the strip and of the rotations of the triangle are products.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.FlipRight
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.TriangleSign

/-!
# Signs of half turns and rotations

A normalised system of signs on the strip and the same system read on the half turned strip differ
by signs of the two ends and a sign of their parities.  A system on the triangle over it and the
same system read on the rotated triangle differ by one sign, these signs of the ends that change
places with the first one, and a sign of the parities.

## Main definitions

* `RefinedNotions.SignedNaturality.IsHalfTurnSign`: the signs of the ends.

## Main results

* `RefinedNotions.SignedNaturality.exists_isHalfTurnSign`: they exist.
* `RefinedNotions.SignedNaturality.IsHalfTurnSign.exists_rotatedTriangleSign_eq`: the rotations of
  the triangle.
-/

open Set SingularInstanton FloerAnalysis.Orientation FarFloer.Signs FloerTheory.RectangleSigns

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {μ : (Fin d → ℝ) → ℤˣ}

/-- The signs `μ` of the ends are those by which the system `s` changes under the half turn of the
strip, next to a sign of the parities, and whole turns keep them. -/
def IsHalfTurnSign (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d) (μ : (Fin d → ℝ) → ℤˣ) : Prop :=
  (∀ (k : ℤ) (a), IsGeneric a → μ (shiftEnd k a) = μ a) ∧
    ∀ a b, IsGeneric a → IsGeneric b → ∀ S f, IsPotential a b S → IsModelFraming f S →
      flipSign (s (-b) (-a)) S f =
        μ a * μ b * (-1) ^ ((endParity b).val * (endParity a + endParity b).val) * s a b S f

/-- The parity of half a right angle everywhere. -/
private theorem endParity_halfPi : endParity (fun _ : Fin d => Real.pi / 2) = 0 := by
  have : ⌊Real.pi / 2 / Real.pi⌋ = 0 := by
    rw [Int.floor_eq_iff]
    have := Real.pi_pos
    constructor <;> field_simp <;> norm_num
  simp [endParity, this]

/-- **The half turn of the strip** changes a normalised system by signs of the ends. -/
theorem exists_isHalfTurnSign (hs : IsSignSystem s) (hn : IsNormalised s)
    (ht : IsTriangleSignSystem s t) : ∃ μ, IsHalfTurnSign s μ := by
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  have ho' := isGeneric_neg ho
  have hex : ∀ a, IsGeneric a → ∃ ρ : ℤˣ, IsRotatedTriangleSign t a o (-o) ρ := fun a ha => by
    obtain ⟨ρ, hρ, h⟩ := exists_isRotatedTriangleSign ht.isModelSign ha ho ho'
    obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hρ
    exact ⟨u, h⟩
  choose! μ hμ using hex
  refine ⟨μ, fun k a ha => Units.ext ?_, fun a b ha hb S f hS hf => ?_⟩
  · exact (hμ a ha).shift k 0 0 (by simpa only [shiftEnd_zero] using hμ _ (ha.shiftEnd k)) hs hn ht
      ha ho ho'
  · obtain ⟨c, hc⟩ := exists_flip_eq_mul hs ha hb
    have e := (hμ b hb).first_mul_eq_pow (hμ a ha) hs ht hb ha ho ho' hc
    rw [endParity_neg ho, endParity_halfPi, zero_add, add_zero, add_assoc,
      CharTwo.add_self_eq_zero, add_zero, add_comm (endParity b)] at e
    exact (hc S f hS hf).trans (by rw [← e])

namespace IsHalfTurnSign

variable (hμ : IsHalfTurnSign s μ) (hs : IsSignSystem s) (ht : IsTriangleSignSystem s t)
include hμ hs ht

/-- **Two rotations of the triangle** change a system by one sign, signs of the first and the last
end, and a sign of the parities. -/
theorem exists_rotatedTriangleSign_eq : ∃ κ : ℤˣ, ∀ a b c, IsGeneric a → IsGeneric b →
    IsGeneric c → IsRotatedTriangleSign t a b c (κ * μ a * μ (-c) *
      (-1) ^ ((endParity a).val * (endParity b + endParity c + d).val)) := by
  set o : Fin d → ℝ := fun _ => Real.pi / 2
  have ho : IsGeneric o := isGeneric_halfPi
  have hM : IsTriangleModelSigns t := ht.isModelSign
  have hex : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
      ∃ ρ : ℤˣ, IsRotatedTriangleSign t a b c ρ := fun a b c ha hb hc => by
    obtain ⟨ρ, hρ, h⟩ := exists_isRotatedTriangleSign hM ha hb hc
    obtain ⟨u, rfl⟩ := Int.isUnit_iff.2 hρ
    exact ⟨u, h⟩
  obtain ⟨ρ₀, h₀⟩ := hex o o o ho ho ho
  refine ⟨ρ₀ * μ o * μ (-o), fun a b c ha hb hc => ?_⟩
  obtain ⟨ρ₁, h₁⟩ := hex o o c ho ho hc
  obtain ⟨ρ₂, h₂⟩ := hex o b c ho hb hc
  obtain ⟨ρ₃, h₃⟩ := hex a b c ha hb hc
  have e₁ := h₀.last_mul_eq_pow h₁ hs ht ho ho ho hc fun S g hS hg => by
    have := hμ.2 (-c) (-o) (isGeneric_neg hc) (isGeneric_neg ho) S g hS hg
    rwa [neg_neg, neg_neg] at this
  have e₂ := h₁.middle_mul_eq h₂ hs ht ho ho hb hc
  have e₃ := h₂.first_mul_eq_pow h₃ hs ht ho ha hb hc (hμ.2 a o ha ho)
  simp only [endParity_neg ho, endParity_neg hc, o, endParity_halfPi, zero_add, ZMod.val_zero,
    zero_mul, pow_zero, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero] at e₁ e₂ e₃
  replace e₁ := mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) e₁
  convert h₃ using 1
  rw [mul_comm (endParity b + _).val] at e₃
  rw [add_assoc]
  set P : ℤ := (-1) ^ ((endParity a).val * (endParity b + (endParity c + d)).val) with hP
  have hPP : P * P = 1 := by rw [hP, ← mul_pow]; simp
  have e : ((ρ₀ * μ o * μ (-o) : ℤˣ) : ℤ) * μ a * μ (-c) * P =
      ρ₀ * (μ a * μ o) * (μ (-c) * μ (-o)) * P := by
    push_cast
    ring
  rw [e, ← e₃, ← e₁]
  linear_combination ρ₃ * (ρ₂ * ρ₁) * (P * P) * Int.units_coe_mul_self ρ₀ + ρ₃ * (P * P) * e₂ +
    ρ₃ * hPP

end IsHalfTurnSign

end RefinedNotions.SignedNaturality

end
