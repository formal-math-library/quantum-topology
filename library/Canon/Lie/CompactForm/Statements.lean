/-
The expansion of Adams operations in the representation ring of a semisimple Lie algebra.
-/
import Canon.Lie.CompactForm
import Canon.Lie.CompactForm.Differential
import Canon.Lie.FormalCharacter
import Canon.RootSystem.AdamsOperation
import Mathlib.RepresentationTheory.Irreducible

/-!
# Adams operations in the representation ring: statement

* `LieAlgebra.IsKilling.adamsOperation_highestWeightCharacter`: the image of an irreducible
  character under an Adams operation is a unique integer combination of irreducible characters, on
  formal characters and on the simply connected compact group.
-/

open LieModule Module
open scoped Matrix.Norms.L2Operator

namespace LieAlgebra.IsKilling

/-- **Adams operations expand in the representation ring.**  Let `g` be a complex semisimple Lie
algebra with a Cartan subalgebra and positive roots, `m ≥ 0`, and `μ₀` a dominant integral
weight.  There is exactly one finitely supported family of integers `c` on the dominant integral
weights with `ψ_m (ch V_μ₀) = ∑ μ, c μ ch V_μ`.  There is a simply connected compact group `G` with
complexified Lie algebra `g`; for each such group every dominant weight is the highest weight of
an irreducible representation of `G`, and, the representations `π μ` being such, a family `c` on
dominant weights satisfies that identity if and only if `χ_μ₀ (x ^ m) = ∑ μ, c μ χ_μ (x)` for all `x`
in `G`, with `χ` the trace.  A representation `π` of `G` has highest weight `μ` when its
differential, a representation of `g`, is a highest weight representation with highest weight
`μ`.

Catalogue: qt-thm-w-adams-operations-expand-in-the-representation-ri
Convention: semisimple means that the Killing form is nondegenerate; a compact Lie group is a compact group of invertible matrices.
First proved or stated (we believe): Adams (1962), Vector fields on spheres [the operations]; Weyl (1925–1926), Theorie der Darstellung kontinuierlicher halb-einfacher Gruppen durch lineare Transformationen [basis for the expansion in irreducible characters]. -/
theorem adamsOperation_highestWeightCharacter {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [IsKilling ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    [IsTriangularizable ℂ H L] (b : (rootSystem H).Base) (m : ℕ)
    (μ₀ : Dual ℂ H) (hμ₀ : IsDominantWeight H b μ₀) :
    (∃! c : Dual ℂ H →₀ ℤ, (∀ μ ∈ c.support, IsDominantWeight H b μ) ∧
        AddMonoidAlgebra.adamsOperation m (highestWeightCharacter H b μ₀) =
          c.sum fun μ a => a • highestWeightCharacter H b μ) ∧
      (∃ (N : ℕ) (G : Submonoid (Matrix (Fin N) (Fin N) ℂ))
        (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ), IsSimplyConnectedCompactForm G φ) ∧
      ∀ (N : ℕ) (G : Submonoid (Matrix (Fin N) (Fin N) ℂ))
        (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ), IsSimplyConnectedCompactForm G φ →
        (∀ μ : Dual ℂ H, IsDominantWeight H b μ →
          ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ)
            (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
            FurtherTheory.IsDifferentialRepresentation G φ π ρ ∧
              Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp π) ∧
              IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) ∧
        ∀ (k : Dual ℂ H → ℕ) (π : ∀ μ, G →* Matrix (Fin (k μ)) (Fin (k μ)) ℂ),
          (∀ μ, IsDominantWeight H b μ → ∃ ρ : L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ,
            FurtherTheory.IsDifferentialRepresentation G φ (π μ) ρ ∧
              Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (π μ)) ∧
              IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) →
          ∀ c : Dual ℂ H →₀ ℤ, (∀ μ ∈ c.support, IsDominantWeight H b μ) →
            (AddMonoidAlgebra.adamsOperation m (highestWeightCharacter H b μ₀) =
                (c.sum fun μ a => a • highestWeightCharacter H b μ) ↔
              ∀ x : G, (π μ₀ (x ^ m)).trace = c.sum fun μ a => (a : ℂ) * (π μ x).trace) := sorry

end LieAlgebra.IsKilling
