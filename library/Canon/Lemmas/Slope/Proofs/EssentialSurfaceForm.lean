/-
Essential surfaces of a given slope, as they are described for the strong slope conjecture.
-/
import Canon.Bridge.Proofs.Knot.ExteriorIrreducible
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Knot.ExteriorOrientable
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.NormalEfficiency.Proofs.TwoSidedOrientable
import Canon.Lemmas.Slope.Proofs.HomologyClass
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio

/-!
# Essential surfaces of slope `a/b`

Let `T` be a tube of a knot in the 3-sphere.  An essential surface of slope `a/b` in the exterior of
`T` is an essential surface `S` with non-empty boundary, no component of which bounds a ball, such
that each component of `∂S` is a simple closed curve of class `±(a µ + b λ)` in the first homology
of the boundary torus.  A component that bounds a ball is a 2-sphere, and every 2-sphere in the
exterior bounds a ball there.

## Main results

* `Knot.Tube.boundsBall_iff`: the surfaces that bound a ball in the exterior are the 2-spheres.
* `isEssentialSurfaceOfSlope_iff`: the description of the essential surfaces of slope `a/b`.
-/

open Set Topology TopManifold FirstHomology
open scoped Manifold

noncomputable section

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

namespace Knot.Tube

/-- The surfaces that bound a ball in the exterior of a knot are the 2-spheres. -/
theorem boundsBall_iff (T : Tube K) {F : Set ↥T.exterior} (hF : IsProperSubmanifold 3 2 F) :
    Manifold3.BoundsBall F ↔
      Nonempty (↥F ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  refine ⟨Manifold3.Slice.nonempty_homeomorph_sphere_of_boundsBall, fun ⟨e⟩ => ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hb : Disjoint F (boundary 3 ↥T.exterior) := disjoint_left.2 fun x hx hxb => by
    have h := (mem_boundary_iff_of_isLocalHomeomorph e.isLocalHomeomorph ⟨x, hx⟩).2
      ((hF.mem_boundary_subtype_iff ⟨x, hx⟩).2 hxb)
    rw [boundary_eq_empty_of_chartedSpace] at h
    exact h
  have : Nonempty F := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.map e.symm
  obtain ⟨o⟩ := T.nonempty_orientation_exterior
  have hF2 := (Bridge.isOrientableManifold_of_isOrientableB
    ⟨Manifold.sphereOrientation 2⟩).of_isOpenEmbedding e.isOpenEmbedding
  obtain ⟨oF⟩ := Export.nonempty_orientation_of_isOrientableManifold hF2
  exact T.isIrreducible_exterior_other.toManifold3.boundsBall_of_isTwoSided
    (ComparisonTheorems.NormalEfficiency.isTwoSided_of_orientation T.isTopologicalManifold_exterior o
      (isCompact_iff_compactSpace.2 e.symm.compactSpace) hF hb oF) e

end Knot.Tube

/-- **Essential surfaces of slope `a/b`.**  A subset `S` of the exterior of a knot in the 3-sphere
is an essential surface of slope `a/b` if and only if it is an essential surface with non-empty
boundary, no component of which bounds a ball, and each component of `∂S` is a simple closed curve
of class `±(a µ + b λ)` in the first homology of the boundary of the exterior.  The sign is that of
the direction in which the curve is run through. -/
theorem isEssentialSurfaceOfSlope_iff (T : Knot.Tube K) (S : Set ↥T.exterior) (a b : ℤ) :
    IsEssentialSurfaceOfSlope T S a b ↔ 0 < b ∧ Int.gcd a b = 1 ∧ T.IsZeroFramed ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ Manifold3.IsEssentialSurface S ∧
      (∀ x ∈ S, ¬Manifold3.BoundsBall (connectedComponentIn S x)) ∧
      (S ∩ boundary 3 ↥T.exterior).Nonempty ∧
      ∀ x ∈ S ∩ boundary 3 ↥T.exterior, ∃ γ : C(Circle, ↥(boundary 3 ↥T.exterior)),
        Function.Injective γ ∧
          Subtype.val '' range γ = connectedComponentIn (S ∩ boundary 3 ↥T.exterior) x ∧
          H1map ℤ γ = a • H1map ℤ T.boundaryMeridian + b • H1map ℤ T.boundaryParallel := by
  have hsph : Manifold3.IsEssentialSurface S →
      ((∀ y : ↥S, IsEmpty (↥(connectedComponent y) ≃ₜ
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ↔
      ∀ x ∈ S, ¬Manifold3.BoundsBall (connectedComponentIn S x)) := fun hS => by
    rw [Subtype.forall]
    refine forall₂_congr fun x hx => ?_
    rw [T.boundsBall_iff (hS.1.connectedComponentIn x), not_nonempty_iff,
      connectedComponentIn_eq_image hx]
    let e := IsEmbedding.subtypeVal.homeomorphImage (connectedComponent (⟨x, hx⟩ : ↥S))
    exact ⟨fun h => ⟨fun f => h.false (e.trans f)⟩, fun h => ⟨fun f => h.false (e.symm.trans f)⟩⟩
  constructor
  · rintro ⟨hb, hab, hS, hs, h0, ho, -, h⟩
    obtain ⟨-, hne, h⟩ := (T.hasSlopeCurves_iff_homology S).1 h
    exact ⟨hb, hab, h0, ho, hS, (hsph hS).1 hs, hne, h⟩
  · rintro ⟨hb, hab, h0, ho, hS, hs, hne, h⟩
    exact ⟨hb, hab, hS, (hsph hS).2 hs, h0, ho, hS.1, (T.hasSlopeCurves_iff_homology S).2
      ⟨Int.isCoprime_iff_gcd_eq_one.2 hab, hne, h⟩⟩
