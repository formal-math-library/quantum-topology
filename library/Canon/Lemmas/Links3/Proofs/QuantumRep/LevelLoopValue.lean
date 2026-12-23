import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Category
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LevelVertices
import Canon.QuantumRep.Colour

/-!
# The value of a loop at a level

`Canon.Sl2Level.δ k` is the value of a loop in the Temperley–Lieb category at level `k`, where the
parameter of quantum `sl₂` is `ζ = exp (π i / (k + 2))`. It is the official value
`QuantumRep.peripheralValue A 0 = -(A ^ 2 + A ^ (-2))` of a trivial loop in the Kauffman bracket,
for both parameters `A` with `A ^ 2 = ζ`.
-/

namespace Published3.Links.LevelLoopValue

/-- **The value of a loop at level `k`** is the official value at colour `0`, for a parameter `A` of
the Kauffman bracket with `A ^ 2 = exp (π i / (k + 2))`. -/
theorem δ_eq {k : ℕ} {A : ℂ} (hA : A ^ 2 = Complex.exp (Real.pi * Complex.I / (k + 2))) :
    Canon.Sl2Level.δ k = QuantumRep.peripheralValue A 0 := by
  rw [Canon.Sl2Level.δ, Canon.NaturalPowers.loop_eq, Units.val_inv_eq_inv_val,
    Canon.Sl2Level.val_param, QuantumRep.peripheralValue, ← hA, mul_zero, zero_add, inv_pow]

end Published3.Links.LevelLoopValue
