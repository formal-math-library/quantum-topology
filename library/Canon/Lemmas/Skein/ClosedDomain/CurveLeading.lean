/-
The leading term of the quantum trace of a normal curve.
-/
import Canon.Lemmas.QuantumTrace.Lead.LeadingTerm
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Surface.NormalCurveDisc

/-!
# The leading term of a normal curve

## Main results

* `Skein.IsFaceTrace.repr_curveClass_of_isNormalCurve`: the greatest monomial of the trace of a
  normal curve.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F : Type v} {E : Type t} [Fintype F]

/-- **The greatest monomial of the trace of a normal curve.**  Let `T` be a face trace of a
smooth ideal triangulation `lam` of a surface without boundary, `B` a bridge map from the
Kauffman bracket skein algebra of the thickened surface to the skein algebra of stated tangles,
and `C` a curve system in normal position which meets the edge `e` in `k e` points.  Then the
image of the class of `C` in the Chekhov–Fock algebra has an invertible coefficient at the
monomial with the exponents `k`, and its other monomials have exponents below `k`. -/
theorem IsFaceTrace.repr_curveClass_of_isNormalCurve [T2Space S] {R : Type*} [CommRing R] {w : Rˣ}
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}
    (hT : IsFaceTrace w o lam T) (h : lam.IsSmooth (𝓡∂ 2) o)
    (B : SkeinModule (thickenedOrientation o) R (w⁻¹ ^ 2) →ₐ[R] CoarseStatedSkein o R (w⁻¹ ^ 2))
    (hB : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      K.1.1 = (L : Set (S × ℝ)) →
        B (SkeinModule.mk (thickenedOrientation o) R (w⁻¹ ^ 2) L) =
          CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)
    {C : Set S} {k : E → ℤ} (hC : lam.IsNormalCurve C k) :
    IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (B (curveClass o R (w⁻¹ ^ 2) C))) : ChekhovFock R w lam.side) k) ∧
      ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (B (curveClass o R (w⁻¹ ^ 2) C))) : ChekhovFock R w lam.side) l ≠ 0 → l ≤ k := by
  have := lam.t2Space
  obtain ⟨n, γ, hγ, hCγ, -⟩ := id hC
  obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc
    (fun i => hγ.toIsCurveSystem.isSmoothSimpleClosedCurve i)
    hγ.toIsCurveSystem.pairwise_disjoint_range
  rw [← hCγ] at hL
  obtain ⟨K, hK⟩ := L.exists_statedSurfaceTangle
  rw [curveClass_eq_mk_of_coe_eq o R _ hL, hB L K hK]
  exact hT.repr_apply_mk_of_isNormalCurve h hC (hK.trans hL)

end Skein
