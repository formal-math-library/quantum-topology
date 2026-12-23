/-
Group identities for the commutator of two reflection equation families.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-!
# The commutator of two reflection equation families

In a group let `r`, `s` stand for `R₁₂`, `R₂₁` on two tensor factors, and let `a₁, b₁` and
`a₂, b₂` be elements on the first and second factor with the reflection equations
`s a₁ r a₂ = a₂ s a₁ r`, `s b₁ r b₂ = b₂ s b₁ r`, the cross relation
`s b₁ r a₂ = a₂ s b₁ s⁻¹`, and the same cross relation with the factors exchanged,
`r b₂ s a₁ = a₁ r b₂ r⁻¹`. Write `μ = b a⁻¹ b⁻¹ a`.

* `QuantumDModule.commute_moment_fst`, `QuantumDModule.commute_moment_snd`: `s μ₁ r` commutes
  with `a₂` and with `b₂`.
* `QuantumDModule.moment_fusion`: if `s r` commutes with the fused elements `r⁻¹ a₁ r a₂` and
  `r⁻¹ b₁ r b₂`, the commutator of these is `(s r)² r⁻¹ μ₁ r μ₂`.
-/

namespace QuantumDModule

variable {G : Type*} [Group G] {r s a₁ a₂ b₁ b₂ : G}

/-- The cross relation moves `a₂` past the conjugate of `b₁`. -/
private theorem mul_cross (hx : s * b₁ * r * a₂ = a₂ * s * b₁ * s⁻¹) :
    a₂ * (s * b₁ * r) = s * b₁ * r * a₂ * (s * r) := by
  rw [hx]; group

/-- The other cross relation moves `b₂` past the conjugate of `a₁`. -/
private theorem cross_mul (hx' : r * b₂ * s * a₁ = a₁ * r * b₂ * r⁻¹) :
    s * a₁ * r * b₂ = s * r * (b₂ * (s * a₁ * r)) := by
  calc s * a₁ * r * b₂ = s * (a₁ * r * b₂ * r⁻¹) * r := by group
    _ = s * r * (b₂ * (s * a₁ * r)) := by rw [← hx']; group

/-- The conjugated commutator is a commutator of conjugates up to `s r`. -/
private theorem moment_conj : s * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r =
    s * b₁ * r * (s * a₁ * r)⁻¹ * (s * r) * (s * b₁ * r)⁻¹ * (s * a₁ * r) := by
  group

/-- `s μ₁ r` commutes with `a₂`. -/
theorem commute_moment_fst (hA : s * a₁ * r * a₂ = a₂ * s * a₁ * r)
    (hx : s * b₁ * r * a₂ = a₂ * s * b₁ * s⁻¹) (hQ : Commute (s * r) (s * a₁ * r * a₂)) :
    Commute (s * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r) a₂ := by
  rw [moment_conj]
  have h1 := mul_cross hx
  have h2 : Commute a₂ (s * a₁ * r) := by
    show a₂ * (s * a₁ * r) = s * a₁ * r * a₂
    rw [hA]; group
  generalize s * r = q at *
  generalize s * b₁ * r = y' at *
  generalize s * a₁ * r = x' at *
  have h3 : y'⁻¹ * a₂ = a₂ * q * y'⁻¹ := by
    calc y'⁻¹ * a₂ = y'⁻¹ * (a₂ * y') * y'⁻¹ := by group
      _ = a₂ * q * y'⁻¹ := by rw [h1]; group
  have h4 : a₂ * q * x'⁻¹ = x'⁻¹ * q * a₂ := by
    calc a₂ * q * x'⁻¹ = x'⁻¹ * (x' * a₂ * q) * x'⁻¹ := by group
      _ = x'⁻¹ * q * (x' * a₂) * x'⁻¹ := by rw [← hQ.eq]; group
      _ = x'⁻¹ * q * a₂ := by rw [← h2.eq]; group
  show y' * x'⁻¹ * q * y'⁻¹ * x' * a₂ = a₂ * (y' * x'⁻¹ * q * y'⁻¹ * x')
  calc y' * x'⁻¹ * q * y'⁻¹ * x' * a₂ = y' * x'⁻¹ * q * y'⁻¹ * (x' * a₂) := by group
    _ = y' * x'⁻¹ * q * (y'⁻¹ * a₂) * x' := by rw [← h2.eq]; group
    _ = y' * (x'⁻¹ * q * a₂) * q * y'⁻¹ * x' := by rw [h3]; group
    _ = (y' * a₂ * q) * x'⁻¹ * q * y'⁻¹ * x' := by rw [← h4]; group
    _ = a₂ * (y' * x'⁻¹ * q * y'⁻¹ * x') := by rw [← h1]; group

/-- `s μ₁ r` commutes with `b₂`. -/
theorem commute_moment_snd (hB : s * b₁ * r * b₂ = b₂ * s * b₁ * r)
    (hx' : r * b₂ * s * a₁ = a₁ * r * b₂ * r⁻¹) (hQ : Commute (s * r) (s * b₁ * r * b₂)) :
    Commute (s * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r) b₂ := by
  rw [moment_conj]
  have h1 := cross_mul hx'
  have h2 : Commute b₂ (s * b₁ * r) := by
    show b₂ * (s * b₁ * r) = s * b₁ * r * b₂
    rw [hB]; group
  generalize s * r = q at *
  generalize s * b₁ * r = y' at *
  generalize s * a₁ * r = x' at *
  have h4 : b₂ * q * y'⁻¹ = y'⁻¹ * q * b₂ := by
    calc b₂ * q * y'⁻¹ = y'⁻¹ * (y' * b₂ * q) * y'⁻¹ := by group
      _ = y'⁻¹ * q * (y' * b₂) * y'⁻¹ := by rw [← hQ.eq]; group
      _ = y'⁻¹ * q * b₂ := by rw [← h2.eq]; group
  have h5 : b₂ * x'⁻¹ = x'⁻¹ * q * b₂ := by
    calc b₂ * x'⁻¹ = x'⁻¹ * (x' * b₂) * x'⁻¹ := by group
      _ = x'⁻¹ * q * b₂ := by rw [h1]; group
  show y' * x'⁻¹ * q * y'⁻¹ * x' * b₂ = b₂ * (y' * x'⁻¹ * q * y'⁻¹ * x')
  calc y' * x'⁻¹ * q * y'⁻¹ * x' * b₂ = y' * x'⁻¹ * q * y'⁻¹ * (x' * b₂) := by group
    _ = y' * x'⁻¹ * q * (y'⁻¹ * q * b₂) * x' := by rw [h1]; group
    _ = y' * (x'⁻¹ * q * b₂) * q * y'⁻¹ * x' := by rw [← h4]; group
    _ = y' * (b₂ * x'⁻¹) * q * y'⁻¹ * x' := by rw [h5]
    _ = (y' * b₂) * x'⁻¹ * q * y'⁻¹ * x' := by group
    _ = b₂ * (y' * x'⁻¹ * q * y'⁻¹ * x') := by rw [← h2.eq]; group

/-- The commutator of the fused elements is `(s r)² r⁻¹ μ₁ r μ₂`. -/
theorem moment_fusion (hA : s * a₁ * r * a₂ = a₂ * s * a₁ * r)
    (hB : s * b₁ * r * b₂ = b₂ * s * b₁ * r)
    (hx : s * b₁ * r * a₂ = a₂ * s * b₁ * s⁻¹) (hx' : r * b₂ * s * a₁ = a₁ * r * b₂ * r⁻¹)
    (hQA : Commute (s * r) (s * a₁ * r * a₂)) (hQB : Commute (s * r) (s * b₁ * r * b₂)) :
    r⁻¹ * b₁ * r * b₂ * (r⁻¹ * a₁ * r * a₂)⁻¹ * (r⁻¹ * b₁ * r * b₂)⁻¹ *
        (r⁻¹ * a₁ * r * a₂) =
      (s * r) ^ 2 * (r⁻¹ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r) * (b₂ * a₂⁻¹ * b₂⁻¹ * a₂) := by
  have hWa := commute_moment_fst hA hx hQA
  have hWb := commute_moment_snd hB hx' hQB
  have h1 := mul_cross hx
  have h6 := cross_mul hx'
  have h2 : Commute b₂ (s * b₁ * r) := by
    show b₂ * (s * b₁ * r) = s * b₁ * r * b₂
    rw [hB]; group
  have hm : Commute (s * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r) (b₂ * a₂⁻¹ * b₂⁻¹) :=
    ((hWb.mul_right hWa.inv_right).mul_right hWb.inv_right)
  rw [moment_conj] at hm
  have e1 : r⁻¹ * b₁ * r * b₂ = (s * r)⁻¹ * (s * b₁ * r * b₂) := by group
  have e2 : r⁻¹ * a₁ * r * a₂ = (s * r)⁻¹ * (s * a₁ * r * a₂) := by group
  have e3 : r⁻¹ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r =
      (s * r)⁻¹ * (s * b₁ * r * (s * a₁ * r)⁻¹ * (s * r) * (s * b₁ * r)⁻¹ * (s * a₁ * r)) := by
    group
  rw [e1, e2, e3]
  generalize s * r = q at *
  generalize s * b₁ * r = y' at *
  generalize s * a₁ * r = x' at *
  set m := b₂ * a₂⁻¹ * b₂⁻¹ with hm'
  have hqy : Commute q⁻¹ (y' * b₂) := hQB.inv_left
  have hqx : Commute q⁻¹ (x' * a₂) := hQA.inv_left
  have h7 : m * y' = q⁻¹ * y' * m := by
    have h8 : a₂⁻¹ * y' = y' * q⁻¹ * a₂⁻¹ := by
      calc a₂⁻¹ * y' = a₂⁻¹ * (y' * a₂ * q) * q⁻¹ * a₂⁻¹ := by group
        _ = y' * q⁻¹ * a₂⁻¹ := by rw [← h1]; group
    calc m * y' = b₂ * a₂⁻¹ * (b₂⁻¹ * y') := by rw [hm']; group
      _ = b₂ * (a₂⁻¹ * y') * b₂⁻¹ := by rw [h2.inv_left.eq]; group
      _ = b₂ * y' * q⁻¹ * a₂⁻¹ * b₂⁻¹ := by rw [h8]; group
      _ = (y' * b₂) * q⁻¹ * a₂⁻¹ * b₂⁻¹ := by rw [h2.eq]
      _ = q⁻¹ * y' * m := by rw [← hqy.eq, hm']; group
  have h9 : x'⁻¹ * b₂⁻¹ = b₂⁻¹ * x'⁻¹ * q := by
    calc x'⁻¹ * b₂⁻¹ = (b₂ * x')⁻¹ := by group
      _ = b₂⁻¹ * x'⁻¹ * q := by
        rw [show b₂ * x' = q⁻¹ * (x' * b₂) by rw [h6]; group]
        group
  calc q⁻¹ * (y' * b₂) * (q⁻¹ * (x' * a₂))⁻¹ * (q⁻¹ * (y' * b₂))⁻¹ * (q⁻¹ * (x' * a₂))
      = (q⁻¹ * (y' * b₂)) * (x' * a₂)⁻¹ * q * ((y' * b₂)⁻¹ * (x' * a₂)) := by group
    _ = (y' * b₂) * (q⁻¹ * (x' * a₂)⁻¹) * q * ((y' * b₂)⁻¹ * (x' * a₂)) := by
        rw [hqy.eq]; group
    _ = y' * b₂ * a₂⁻¹ * (x'⁻¹ * b₂⁻¹) * y'⁻¹ * x' * a₂ := by
        rw [hqx.inv_right.eq]; group
    _ = y' * m * x'⁻¹ * q * y'⁻¹ * x' * a₂ := by rw [h9, hm']; group
    _ = q * (q⁻¹ * y' * m) * x'⁻¹ * q * y'⁻¹ * x' * a₂ := by group
    _ = q * (m * (y' * x'⁻¹ * q * y'⁻¹ * x')) * a₂ := by rw [← h7]; group
    _ = _ := by rw [← hm.eq, hm', pow_two]; group

end QuantumDModule
