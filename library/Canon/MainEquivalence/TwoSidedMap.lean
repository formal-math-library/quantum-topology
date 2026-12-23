import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineAction

/-!
# Maps to a group that are equivariant from two sides

Let `G × G` act on an affine scheme.  A map `α` to `G` with `α (g₁ g₂ x) = g₁ (α x) g₂⁻¹` identifies
the two torsors of a point of the quotient.  A point that the diagonal fixes is a point of the
quotient for each torsor of `G`.

## Main definitions

* `MainEquivalence.IsTwoSidedMap c α`: the equivariant maps to `G`.
* `MainEquivalence.IsDiagonalPoint c p`: the points that the diagonal fixes.
-/

universe u

open CategoryTheory DerivedGeometry FDComod HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- A map `α` of `Spec R` to a group `G = Spec H` with `α (g₁ g₂ x) = g₁ (α x) g₂⁻¹`, for an action
of `G × G` on `Spec R`. -/
def IsTwoSidedMap (c : AffineCoaction k (H ⊗[k] H) R) (α : H →ₐ[k] R) : Prop :=
  ∀ (T : CommAlgCat.{u} k) (g : Points k (H ⊗[k] H) T) (x : R →ₐ[k] T),
    Points.ofAlgHom k H ((translate c.coact (algHom g) x).comp α) =
      pointsPrecomp (includeLeftBialgHom k H H) T g * Points.ofAlgHom k H (x.comp α) *
        (pointsPrecomp (includeRightBialgHom k H H) T g)⁻¹

/-- A point of `Spec R` that the diagonal of `G × G` fixes. -/
def IsDiagonalPoint (c : AffineCoaction k (H ⊗[k] H) R) (p : R →ₐ[k] k) : Prop :=
  translate c.coact (Algebra.TensorProduct.lmul' k) ((Algebra.ofId k H).comp p) =
    (Algebra.ofId k H).comp p

end MainEquivalence
