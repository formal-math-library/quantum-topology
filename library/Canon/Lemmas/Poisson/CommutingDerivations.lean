import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.Derivation.Basic

/-!
# The Poisson bracket of two commuting derivations

For two commuting derivations `D₁`, `D₂` of a commutative algebra `A` and an element `h` of `A`,
the bracket `{a, b} = h (D₁ a · D₂ b - D₂ a · D₁ b)` is a Poisson bracket on `A`: in two variables
every multiple of a Poisson bivector is again one.
-/

namespace PoissonAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The Poisson bracket `{a, b} = h (D₁ a · D₂ b - D₂ a · D₁ b)` of two commuting derivations
`D₁`, `D₂` of a commutative algebra, with a coefficient `h`. -/
def ofCommutingDerivations (D₁ D₂ : Derivation R A A) (hc : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (h : A) :
    PoissonAlgebra R A where
  bracket := LinearMap.mk₂ R (fun a b => h * (D₁ a * D₂ b - D₂ a * D₁ b))
    (fun a a' b => by rw [map_add, map_add]; ring)
    (fun r a b => by
      rw [D₁.map_smul, D₂.map_smul, smul_mul_assoc, smul_mul_assoc, ← smul_sub, mul_smul_comm])
    (fun a b b' => by rw [map_add, map_add]; ring)
    (fun r a b => by
      rw [D₁.map_smul, D₂.map_smul, mul_smul_comm, mul_smul_comm, ← smul_sub, mul_smul_comm])
  bracket_self a := by
    rw [LinearMap.mk₂_apply, mul_comm (D₁ a), sub_self, mul_zero]
  jacobi a b c := by
    simp only [LinearMap.mk₂_apply, Derivation.leibniz, map_sub, smul_eq_mul, hc]
    ring
  leibniz a b c := by
    simp only [LinearMap.mk₂_apply, Derivation.leibniz, smul_eq_mul]
    ring

/-- The bracket of `ofCommutingDerivations D₁ D₂ hc h` is `{a, b} = h * (D₁ a * D₂ b - D₂ a * D₁
b)`. -/
@[simp]
theorem ofCommutingDerivations_bracket (D₁ D₂ : Derivation R A A)
    (hc : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (h a b : A) :
    (ofCommutingDerivations D₁ D₂ hc h).bracket a b = h * (D₁ a * D₂ b - D₂ a * D₁ b) :=
  rfl

end PoissonAlgebra
