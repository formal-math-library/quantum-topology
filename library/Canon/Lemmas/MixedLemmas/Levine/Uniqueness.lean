/-
Existence, uniqueness and kernel of Levine's homomorphism.
-/
import Canon.Knot.Solvable.Statements.LevineHomomorphism
import Canon.Lemmas.MixedLemmas.Levine.Homomorphism

/-!
# Levine's homomorphism exists and is unique

## Main results

* `MixedLemmas.existsUnique_isLevineHomomorphism`: a knot concordance group has exactly one Levine
  homomorphism, and its kernel consists of the classes of the algebraically slice knots.
-/

open Knot Metric
open scoped Manifold

namespace MixedLemmas

/-- **Levine's homomorphism exists and is unique**: the class of the Seifert form of a knot depends
neither on the Seifert surface nor on the knot in its concordance class, and it is additive. The
kernel consists of the classes of the algebraically slice knots. -/
theorem existsUnique_isLevineHomomorphism {G : Type*} [AddCommGroup G]
    {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G} (hc : IsConcordanceGroup G c) :
    ∃ φ : G →+ AlgebraicConcordanceGroup, (∀ ψ, IsLevineHomomorphism c ψ ↔ ψ = φ) ∧
      (φ.ker : Set G) = c '' {K | IsAlgebraicallySlice K} :=
  have ⟨φ, hφ, huniq⟩ := Levine.existsUnique_hom hc
  ⟨φ, fun ψ => ⟨fun h => huniq ψ h.2, fun h => h ▸ ⟨hc, hφ⟩⟩, Levine.coe_ker_eq hc hφ⟩

end MixedLemmas
