import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FilledStructure
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationInterior
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Hyperbolic fillings of the figure-eight core

A hyperbolic structure on the orbit space of the figure-eight group that is developed near the
cusp by the end model, with coprime coefficients `(p, q)`, completes to a hyperbolic structure on
the filling of the compact core along the slope `(p, q)`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.isHyperbolicThreeManifold_of_isDevelopedEnds`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt

/-- A filling of the core is hyperbolic when a developed end has the coefficient of its slope. -/
theorem isHyperbolicThreeManifold_of_isDevelopedEnds {p q : ℤ} (h : IsCoprime p q) {N : Type*}
    [TopologicalSpace N]
    (hN : IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime p q h) N)
    {D : HyperbolicDevelopingPair figureEightGroup} {H₀ : Unit → ℝ} {k : Unit → SL(2, ℂ)}
    {T u : Unit → ℂ}
    (hE : DeformedEnd.IsDevelopedEnds isHoroballTruncationBy_truncatedCore.meridianFrame
      (fun _ => toComplex longitude) H₀ D k T u)
    (heq : u () * ((p : ℂ) + q * T ()) = 2 * Real.pi * Complex.I) :
    IsHyperbolicThreeManifold N := by
  set H := isHoroballTruncationBy_truncatedCore
  set d : Unit → PrimitiveSurgeryCoefficient := fun _ => some ⟨(p, q), h⟩
  have hd : IsDehnFillingWithPrimitiveCoefficients (fun _ : Unit => cuspTorus) d N := by
    obtain ⟨j, f, hf⟩ := hN
    exact ⟨j, fun _ => f (),
      { isEmbedding := fun _ => hf.isEmbedding ()
        isClosedEmbedding := hf.isClosedEmbedding
        isClosedEmbedding_solidTorus := fun _ => hf.isClosedEmbedding_solidTorus ()
        disjoint := fun i i' hne => absurd (Subsingleton.elim i i') hne
        union_eq_univ := by
          refine eq_univ_of_forall fun x => ?_
          rcases hf.union_eq_univ.symm.subset (mem_univ x) with hx | hx
          · exact .inl hx
          · obtain ⟨⟨⟩, hx⟩ := mem_iUnion.1 hx
            exact .inr (mem_iUnion.2 ⟨⟨(), rfl⟩, hx⟩)
        inter_eq := fun _ => hf.inter_eq ()
        image_torus := fun _ => hf.image_torus ()
        meridian_slope := fun _ => hf.meridian_slope () }⟩
  obtain ⟨φ, hφ⟩ := H.exists_interior_homeomorph
  have hE' : DeformedEnd.IsDevelopedEnds H.meridianFrame
      (fun _ : Unit => toComplex longitude / (1 : ℂ)) H₀ D k T u := by
    simpa only [div_one] using hE
  have hU := hE'.isUniformizingGroup_filling H φ hφ (d := d) (fun _ hi => by cases hi)
    (fun _ _ => heq) hd
  -- the one cusp is filled, so the filling is its own interior
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : T2Space truncatedCore := H.isEmbedding.t2Space
  have : Nonempty truncatedCore := ⟨cuspTorus (1, 1)⟩
  obtain ⟨η, E, hη⟩ := H.exists_cuspEnds
  obtain ⟨_, _, _, _, _, _, hm, -⟩ :=
    hη.exists_isFilledModel H.isEmbedding H.linearIndependent (fun _ => continuous_cuspTorus) hd
  refine ⟨_, hU.congr ((Homeomorph.setCongr ((hm.manifoldInterior_eq H).trans ?_)).trans
    (Homeomorph.Set.univ N))⟩
  simp [d]

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
