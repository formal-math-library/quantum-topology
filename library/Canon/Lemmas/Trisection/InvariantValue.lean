/-
Existence of the trisection invariant.
-/
import Canon.Lemmas.FurtherTheory.TrisectionCode
import Canon.Trisection.Invariant

/-!
# Existence of the trisection invariant

Every trisection diagram has a datum, so a Hopf triplet and a cube root of the bracket of the
standard stabilising datum give every diagram a trisection invariant.

## Main results

* `Supplements.exists_isInvariantValueAt`: every diagram has a trisection invariant.
-/

open Trisection

namespace Supplements

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}

/-- Every trisection diagram has a trisection invariant. -/
theorem exists_isInvariantValueAt (h : Hopf.IsTriplet P Q R) {ξ : kˣ}
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket P Q R) (T : Diagram) :
    ∃ z, IsInvariantValueAt P Q R ξ T z :=
  let ⟨D, hD⟩ := FurtherTheory.exists_isCode T
  ⟨_, h, hξ, D, hD, rfl⟩

end Supplements
