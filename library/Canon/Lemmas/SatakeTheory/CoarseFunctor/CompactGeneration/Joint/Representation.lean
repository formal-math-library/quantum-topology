/-
The representations of a reductive group that carry the lattice bundles of its torsors.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral

/-!
# The representations of a connected reductive group

In characteristic zero a connected reductive group has a self-paired faithful representation of
determinant one, its adjoint representation has determinant one, and its functions have a
normalised integral.

## Main result

* `HopfAlgebra.IsReductive.exists_representation`
-/

noncomputable section

open TensorProduct

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The representations of a connected reductive group.** A faithful one and the adjoint one
have determinant one, the first in a basis dual to itself, and the functions have a normalised
integral. -/
theorem IsReductive.exists_representation [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) :
    (∃ (n : ℕ) (c : Fin n → Fin n → H) (σ : Equiv.Perm (Fin n)),
      FDComod.IsComatrix (k := k) c ∧ IsSelfPairing c σ ∧ (Matrix.of c).det = 1 ∧
        Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) ∧
    (∃ (r : ℕ) (b : Module.Basis (Fin r) k (PointDerivation k H)) (d : Fin r → Fin r → H),
      (∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) ∧ (Matrix.of d).det = 1) ∧
    (∃ μ : H →ₗ[k] k, RightComodule.IsNormalizedIntegral μ) ∧ Algebra.Smooth k H :=
  let b := Module.finBasis k (adjointComodule k H)
  ⟨exists_isSelfPairing_det_eq_one k H,
    ⟨_, b, FDComod.coeff (adjointComodule k H) b, FDComod.coact_basis (adjointComodule k H) b,
      hG.det_coeff_adjointComodule b⟩,
    hG.exists_isNormalizedIntegral, hG.1⟩

end HopfAlgebra
