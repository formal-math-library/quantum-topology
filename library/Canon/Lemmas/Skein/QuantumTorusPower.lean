/-
Generators of a quantum torus with exponents multiplied by a natural number.
-/
import Canon.Lemmas.Skein.QuantumTorus

/-!
# Multiples of the exponents in a quantum torus

In the quantum torus with parameter `q` the generators `e (N • a)` multiply like the generators
of the quantum torus with parameter `q ^ N ^ 2`. This is what makes `e a ↦ e (N • a)` an algebra
map from the torus with parameter `q ^ N ^ 2`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The generators with exponents multiplied by `N` multiply like the generators of the quantum
torus with parameter `q ^ N ^ 2`. -/
theorem e_nsmul_mul_e_nsmul (N : ℕ) (a b : Λ) :
    e q ω (N • a) * e q ω (N • b) = (((q ^ N ^ 2) ^ ω a b : Rˣ) : R) • e q ω (N • (a + b)) := by
  have h : ω (N • a) (N • b) = ((N ^ 2 : ℕ) : ℤ) * ω a b := by
    rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, smul_smul]
    simp [sq]
  rw [e_mul_e, h, smul_add, ← zpow_natCast q (N ^ 2), ← zpow_mul]

end QuantumTorus

end Skein
