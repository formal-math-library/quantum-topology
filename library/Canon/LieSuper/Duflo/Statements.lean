/-
The multiplicative property of the Duflo–Kirillov map.
-/
import Canon.LieSuper.Duflo
import Canon.LieSuper.Metrized

/-!
# The Duflo isomorphism: multiplicativity

For a finite-dimensional metrized Lie superalgebra over a field of characteristic zero the
Duflo–Kirillov map is multiplicative on the invariants of the symmetric algebra.
-/

namespace LieSuper

/-- **Duflo isomorphism, multiplicativity.** Let `g` be a finite-dimensional metrized Lie
superalgebra over a field of characteristic zero.  The Duflo–Kirillov map
`χ ∘ ∂_{j^(1/2)} : S(g) → U(g)` restricts to a homomorphism of algebras on the invariants
`S(g)^g` of the symmetric algebra: it sends `1` to `1`, and the product of two invariants to the
product of their images in `U(g)`.

Catalogue: qt-thm-duflo-isomorphism-2
First proved or stated (we believe): Duflo (1977), Opérateurs différentiels bi-invariants sur un groupe de Lie; Kontsevich (1997), Deformation quantization of Poisson manifolds (super case). -/
theorem dufloKirillov_mul {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L]
    [Module k L] [FiniteDimensional k L] (g : LieSuperalgebraB k L) (B : LinearMap.BilinForm k L)
    (hB : g.IsMetrized B) :
    dufloKirillov g 1 = 1 ∧ ∀ a ∈ symmetricInvariants g, ∀ b ∈ symmetricInvariants g,
      dufloKirillov g (a * b) = dufloKirillov g a * dufloKirillov g b :=
  sorry

end LieSuper
