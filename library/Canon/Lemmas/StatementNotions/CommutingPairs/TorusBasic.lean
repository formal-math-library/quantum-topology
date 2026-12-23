/-
Maximal tori that two points of a group fix.
-/
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.CartanTorus
import Canon.Lemmas.StatementNotions.CommutingPairs.Points
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fixed tori

A maximal torus that two points fix has a Cartan subalgebra of the fixed tangent vectors as its Lie
algebra, and its points commute with the two points.

## Main results

* `StatementNotions.CommutingPairs.IsFixedTorus.isCartanSubalgebra`
* `StatementNotions.CommutingPairs.IsFixedTorus.commute`
-/

noncomputable section

open AffineGroup
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {X : Type}
  [AddCommGroup X] {s t : Points ℂ H ℂ} {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}
  (hφ : IsFixedTorus s t φ)
include hφ

/-- The Lie algebra of a maximal fixed torus is a Cartan subalgebra of the fixed tangent vectors. -/
theorem IsFixedTorus.isCartanSubalgebra :
    ((PointDerivation.map φ).range.comap (fixedLie s t).incl).IsCartanSubalgebra := by
  have hab : IsLieAbelian ((PointDerivation.map φ).range.comap (fixedLie s t).incl) :=
    ⟨fun ξ η ↦ Subtype.ext (Subtype.ext (by
      obtain ⟨x, hx⟩ := ξ.2
      obtain ⟨y, hy⟩ := η.2
      exact (congrArg₂ Bracket.bracket hx.symm hy.symm).trans (lie_map_map φ x y)))⟩
  refine ⟨inferInstance, le_antisymm (fun ξ hξ ↦ hφ.mem_range _ ξ.2 fun x ↦ ?_)
    (LieSubalgebra.le_normalizer _)⟩
  exact lie_map_eq_zero_of_mem_range
    ((LieSubalgebra.mem_normalizer_iff' _ ξ).1 hξ ⟨_, hφ.map_mem x⟩ ⟨x, rfl⟩)

omit [Algebra.FiniteType ℂ H] in
/-- The points of a maximal fixed torus commute with the two points that fix it. -/
theorem IsFixedTorus.commute [Module.Free ℤ X] [Module.Finite ℤ X]
    (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    Commute (torusPoints φ τ) s ∧ Commute (torusPoints φ τ) t := by
  obtain ⟨_, _⟩ := finiteType_connectedSpace_addMonoidAlgebra ℂ X
  have key : ∀ g : Points ℂ H ℂ,
      (∀ x, PointDerivation.adjoint g.hom (PointDerivation.map φ x) = PointDerivation.map φ x) →
      Commute (torusPoints φ τ) g := fun g hg ↦ by
    have h1 : φ.comp (pointConjugationHom g.hom) = φ := eq_of_map_eq fun x ↦
      (PointDerivation.ext fun f ↦ rfl : _ = PointDerivation.adjoint g.hom _).trans (hg x)
    have h2 : g * torusPoints φ τ * g⁻¹ = torusPoints φ τ := Points.ext fun f ↦
      (apply_conj g _ f).trans (congrArg τ.hom (DFunLike.congr_fun h1 f))
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  exact ⟨key s fun x ↦ (hφ.map_mem x).1, key t fun x ↦ (hφ.map_mem x).2⟩

end StatementNotions.CommutingPairs

end
