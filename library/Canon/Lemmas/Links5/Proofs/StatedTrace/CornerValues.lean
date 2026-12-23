/-
The quantum trace of an ideal triangle on the corner arcs of a triangle with marked points.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.MarkedSkein
import Canon.Lemmas.Links5.Proofs.StatedTangle.SkeinMap
import Canon.Lemmas.Links5.Proofs.StatedTrace.VerticalArc
import Canon.Lemmas.Skein.VerticalArcEmbedding
import Canon.QuantumTrace.ReducedTrace

/-!
# The quantum trace of a triangle with marked points on corner arcs

The quantum trace of an ideal triangle, defined by its values on the corner arcs given by bands, has
the values of the quantum trace on the corner arcs given by framed curves.

## Main results

* `Links5.hasCornerValues`: the values on corner arcs.
-/

open Set Canon Skein MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {D : Type} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : Surface.IdealTriangulation D Unit (Fin 3)} {P : MarkedSurface} {U : IdealTriangulation P}
  {φ : P.punctured → D} {R : Type*} [CommRing R] {w : Rˣ}

/-- **Corner values.**  Read on a triangle with marked points, the quantum trace of an ideal
triangle has the values of the quantum trace on corner arcs. -/
theorem hasCornerValues (hU : ∀ f k (x : P.punctured),
      (x : P.carrier) ∈ (U.edge (U.side f k)).inner ↔ φ x ∈ τ.edgeSet (τ.side () k))
    (hφ : IsMarkedEmbedding (puncturedOrientation P) o' ((𝓡∂ 2).boundary P.punctured)
      ((𝓡∂ 2).boundary D) φ)
    {B : Skein.StatedSkein (puncturedOrientation P) R w⁻¹ →ₐ[R] Skein.StatedSkein o' R w⁻¹}
    (hB : ∀ K, B (.mk _ R w⁻¹ K) = .mk o' R w⁻¹ (K.mapEmbedding hφ))
    {t : Skein.StatedSkein o' R w⁻¹ → Skein.ChekhovFock R w τ.side}
    (ht : IsStatedQuantumTrace.TriangleValues w τ fun K => t (.mk o' R w⁻¹ K))
    {eU : Fin U.numEdges ≃ Fin 3} (heU : ∀ f k, eU (U.side f k) = τ.side () k)
    {Ψ : U.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w τ.side}
    (hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w U.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w τ.side (a ∘ eU.symm))
    {g : Canon.Skein.StatedSkeinAlgebra P.puncturedOrientation w⁻¹ →ₐ[R]
      (U.gluing.ChekhovFockAlgebra w)ᵐᵒᵖ}
    (hg : ∀ y, Ψ (unop (g (markedSkeinEquiv P w⁻¹ y))) = t (B y)) :
    U.HasCornerValues w fun α =>
      unop (g (Canon.Skein.StatedSkeinAlgebra.mk P.puncturedOrientation w⁻¹ α)) := by
  intro α p q hα hpq f n hp hq
  obtain ⟨K, hK, hv⟩ := exists_isVerticalArc hα hpq
  have hk := ht _ _ _ _ _ n (hv.mapEmbedding hφ) ((hU f (n + 1) _).1 hp) ((hU f n _).1 hq)
  refine Ψ.injective (((congrArg (fun x => Ψ (unop (g x))) (markedSkeinEquiv_mk hK).symm).trans
    ((hg _).trans ((congrArg t (hB K)).trans hk))).trans ?_)
  rw [IsQuantumTrace.cornerValue]
  split_ifs with h
  · exact (map_zero Ψ).symm
  · refine Eq.trans ?_ (hΨ _).symm
    congr 1
    funext e
    obtain ⟨i, rfl⟩ := eU.surjective e
    simp only [Pi.single_apply, ← heU f, Pi.add_apply, Function.comp_apply, eU.symm_apply_apply,
      eU.apply_eq_iff_eq]
    rfl

end Links5
