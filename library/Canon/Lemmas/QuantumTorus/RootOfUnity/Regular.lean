/-
Fractions of a quantum torus regular at an irreducible representation.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.Irrep
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.RingTheory.CentralFractionEval

/-!
# Fractions regular at an irreducible representation

Let `T` be a quantum torus over an algebraically closed field whose central exponents have finite
index, as at a root of unity.  An irreducible representation of `T` has enough central
denominators: a Laurent polynomial with invertible image divides a central one with non-zero
scalar image, the determinant over the centre of its multiplication.  So the fractions `P Q⁻¹`
with invertible image of `Q` form a subalgebra of the skew field of fractions, closed under the
inverses of elements with invertible value, on which the representation has one extension.

## Main results

* `Skein.QuantumTorus.hasCentralDenominators_of_isIrreducible`: for a matrix representation.
* `CentralFractionEval.HasCentralDenominators.comp_algEquiv`: transfer along an isomorphism of
  the target, as from matrices to endomorphisms of a space with a basis.
-/

namespace CentralFractionEval

variable {k A B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring B']
  [Algebra k B']

/-- Enough central denominators is preserved by an isomorphism of the target algebra. -/
theorem HasCentralDenominators.comp_algEquiv {ρ : A →ₐ[k] B} (h : HasCentralDenominators ρ)
    (f : B ≃ₐ[k] B') : HasCentralDenominators (f.toAlgHom.comp ρ) := by
  intro t ht
  have h1 : IsUnit (ρ t) := by simpa using ht.map f.symm.toAlgHom.toRingHom
  obtain ⟨t', z, hz, hzu, h2, h3⟩ := h t h1
  exact ⟨t', z, hz, hzu.map f.toAlgHom.toRingHom, h2, h3⟩

end CentralFractionEval

namespace Skein

namespace QuantumTorus

variable {k : Type*} [Field k] [IsAlgClosed k] {q : kˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- An irreducible representation of a quantum torus with central exponents of finite index has
enough central denominators: every element with invertible image divides, on both sides, a
central element with invertible image. -/
theorem hasCentralDenominators_of_isIrreducible [Finite (Λ ⧸ centralExponents q ω)] {n : ℕ}
    (ρ : QuantumTorus k q ω →ₐ[k] Matrix (Fin n) (Fin n) k) (hρ : MatrixRep.IsIrreducible ρ) :
    CentralFractionEval.HasCentralDenominators ρ := by
  have : Nonempty (Fin n) := ⟨⟨0, hρ.1⟩⟩
  have := Fintype.ofFinite (Λ ⧸ centralExponents q ω)
  refine CentralFractionEval.HasCentralDenominators.of_basis (centerBasis q ω) ?_ fun z hz => ?_
  · simpa [centerBasis] using linearIndependent_map_centerFamily_of_isIrreducible ρ hρ
  · obtain ⟨μ, hμ⟩ := hρ.exists_eq_smul_one_of_mem_center ⟨z, hz⟩
    exact ⟨μ, by rw [Algebra.algebraMap_eq_smul_one]; exact hμ⟩

end QuantumTorus

end Skein
