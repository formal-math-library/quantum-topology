/-
The functor of points of the space of framed representations of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.Framed

/-!
# Points of the space of framed representations of a quiver

The coordinate ring of the framed representations of a quiver represents the families of matrices,
one for each arrow of the doubled quiver.

## Main results

* `QuantumGroup.QuiverCoordinateRing.existsUnique_algHom`.
-/

universe u v w w'

namespace QuantumGroup.QuiverCoordinateRing

variable {k : Type w} [CommRing k] {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The points with values in a commutative algebra `R` are the framed representations over `R`:
every family of matrices with entries in `R` is the value of the coordinate functions at exactly
one homomorphism. -/
theorem existsUnique_algHom {R : Type w'} [CommRing R] [Algebra k R] (X : Q.MatrixFamily d R) :
    ∃! φ : QuiverCoordinateRing k Q d →ₐ[k] R, ∀ x, (gen k Q d x).map φ = X x := by
  set f : Q.Entry d → R := fun e => X e.1 e.2.1 e.2.2
  refine ⟨MvPolynomial.aeval f, fun x => ?_, fun φ h => ?_⟩
  · ext i j
    exact MvPolynomial.aeval_X f (⟨x, (i, j)⟩ : Q.Entry d)
  · exact MvPolynomial.algHom_ext fun e =>
      (congrFun (congrFun (h e.1) e.2.1) e.2.2).trans (MvPolynomial.aeval_X f e).symm

end QuantumGroup.QuiverCoordinateRing
