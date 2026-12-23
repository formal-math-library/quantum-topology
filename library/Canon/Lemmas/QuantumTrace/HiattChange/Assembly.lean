import Canon.QuantumTrace.HiattChange
import Canon.QuantumTrace.Trace

/-!
# Isomorphisms that intertwine the quantum traces

The naturality of the quantum trace of Bonahon and Wong says that the coordinate changes of
Hiatt, isomorphisms between the square root fraction algebras of two ideal triangulations, send
the quantum trace of the second triangulation to that of the first one.  This file states this
property of an isomorphism and shows that it passes to composites, so that it can be followed
along a sequence of ideal triangulations.

## Main definitions

* `Skein.IsTraceIntertwiner Tr o lam lam' h h' θ`: the isomorphism `θ` of square root fraction
  algebras sends the quantum trace of `lam'` to that of `lam`.

## Main statements

* `Skein.IsTraceIntertwiner.trans`: isomorphisms that intertwine the quantum traces compose.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation

/-- The isomorphism `θ`, from the square root fraction algebra of the smooth ideal triangulation
`lam'` onto that of `lam`, *intertwines the quantum traces* of the family `Tr`: for every
element `x` of the skein algebra, the image of `x` under the quantum trace of `lam'`, a Laurent
polynomial read as a fraction, is an element of the square root fraction algebra of `lam'`,
and `θ` sends it to the image of `x` under the quantum trace of `lam`. -/
def IsTraceIntertwiner {w : ℂˣ}
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side)))
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {F : Type v} {E : Type t}
    [Fintype F] (lam lam' : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
      ↥(ChekhovFock.balancedFraction w lam.side)) : Prop :=
  ∀ x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ,
    ∃ y : ↥(ChekhovFock.balancedFraction w lam'.side),
      (y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
          OreLocalization.numeratorRingHom
            (R := QuantumTorus ℂ w (Surface.edgeForm lam'.side))
            (Tr S o F E lam' h' x : ChekhovFock ℂ w lam'.side) ∧
        (θ y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
          OreLocalization.numeratorRingHom
            (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
            (Tr S o F E lam h x : ChekhovFock ℂ w lam.side)

section

variable {w : ℂˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F]

/-- Isomorphisms that intertwine the quantum traces compose. -/
theorem IsTraceIntertwiner.trans {lam lam' lam'' : Surface.IdealTriangulation S F E}
    {h : lam.IsSmooth (𝓡∂ 2) o} {h' : lam'.IsSmooth (𝓡∂ 2) o} {h'' : lam''.IsSmooth (𝓡∂ 2) o}
    {θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
      ↥(ChekhovFock.balancedFraction w lam.side)}
    {θ' : ↥(ChekhovFock.balancedFraction w lam''.side) ≃ₐ[ℂ]
      ↥(ChekhovFock.balancedFraction w lam'.side)}
    (hθ : IsTraceIntertwiner Tr o lam lam' h h' θ)
    (hθ' : IsTraceIntertwiner Tr o lam' lam'' h' h'' θ') :
    IsTraceIntertwiner Tr o lam lam'' h h'' (θ'.trans θ) := by
  intro x
  obtain ⟨y, hy, hy'⟩ := hθ' x
  obtain ⟨z, hz, hz'⟩ := hθ x
  have hyz : θ' y = z := Subtype.ext (hy'.trans hz.symm)
  refine ⟨y, hy, ?_⟩
  rw [AlgEquiv.trans_apply, hyz]
  exact hz'

end

end Skein
