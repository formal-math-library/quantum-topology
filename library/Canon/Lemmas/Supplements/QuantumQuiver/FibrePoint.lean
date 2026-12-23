/-
The point of `GL_N` at which a scalar character of the reflection equation algebra is evaluation.
-/
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentCoefficient
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentSquare

/-!
# Scalar characters and quantum Frobenius

A character `ξ_q` of the reflection equation algebra `O_q(GL_N)` with a scalar matrix of values is,
on the functions on `GL_N` embedded by quantum Frobenius, the evaluation at a scalar matrix.

## Main result

* `Supplements.QuantumQuiver.map_comp_reflectionFrobenius`
-/

namespace Supplements.QuantumQuiver

open QuantumGroup QuantumGroup.QuiverFrobenius Module.GeneralLinearBasis
  ShortProofs.QuiverMoment

/-- **The point `g_ξ`.**  Let `ξ_q` be the character of the reflection equation algebra
`O_q(GL_N)` that takes the generating matrix to the scalar matrix `s`.  On the subalgebra `O(GL_N)`
that quantum Frobenius embeds, `ξ_q` is the evaluation at the scalar matrix `s ^ ℓ` of `GL_N`. -/
theorem map_comp_reflectionFrobenius {q : ℂˣ} {ℓ N : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (s : ℂ) (χ : ReflectionAlgebra q N →ₐ[ℂ] ℂ)
    (hχ : (reflGen q N).map χ = s • 1) :
    (glGen N).map (χ.comp (reflectionFrobenius hℓ hℓ1 hq N)) = s ^ ℓ • 1 := by
  rw [← map_reflectionCoeff_scalar hq hℓ hℓ1 s χ hχ,
    ← (isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq N).eq_reflectionCoeff hℓ1]
  rfl

end Supplements.QuantumQuiver
