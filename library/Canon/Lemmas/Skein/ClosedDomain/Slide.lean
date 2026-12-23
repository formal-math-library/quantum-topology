/-
A slide of a normal curve across a vertex does not change its class in the closed surface.
-/
import Canon.Lemmas.Surface.VertexSlide.Track
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass

/-!
# Slides across a vertex and the skein algebra of the closed surface

Let `T` be a triangulation of an oriented surface `S` by closed triangles and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation
(`Surface.IsSmoothClosedTriangulation`).  A subset of `U` in normal position is given, up to
isotopy in `U`, by its numbers of points on the edges.  Sliding the innermost run of a strand
around a vertex across this vertex changes these numbers (`Surface.slideShift`,
`Surface.IsSlideRun`) and the isotopy class in `U`, but the curves of the two normal systems
correspond and are freely homotopic in `S`
(`Surface.IdealTriangulation.IsNormalSystem.exists_equiv_loopHomotopic_of_slide`).  Hence the
two subsets have the same class in the skein algebra of `S`, for every ring and parameter.

## Main results

* `Skein.curveClass_image_val_eq_of_slide`: two normal curves whose edge numbers differ by a
  slide across a vertex have the same class in the skein algebra of the closed surface.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace Skein

open Surface Surface.IdealRealization

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A slide across a vertex does not change the class in the closed surface.**  Let `T` be a
triangulation of the oriented surface `S` by closed triangles and `lam` its restriction to the
complement `U` of the vertices, a smooth ideal triangulation.  Let `C` and `C'` be subsets of
`U` in normal position, `C` with the corner numbers `x`, such that the numbers of points of
`C'` on the edges are those of `C` changed by the slide of the run `c, σ c, …, σ^(m-1) c` of
corners across their vertex: one point less on each of the `m + 1` edge ends which the run
crosses, one point more on the other edge ends at the vertex.  Then `C` and `C'` have the same
class in the skein algebra of `S`. -/
theorem curveClass_image_val_eq_of_slide (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {V : Set S} {T : PuncturedIdealTriangulation S V F E} {U : Opens S}
    {lam : IdealTriangulation U F E} (hT : IsSmoothClosedTriangulation o T lam)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C C' : Set U} {k k' : E → ℤ}
    {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k')
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) {c : F × Fin 3} {m : ℕ}
    (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
    (hk' : ∀ f j, k' (lam.side f j) = k (lam.side f j) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m (f, j) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side f j)) :
    curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  obtain ⟨n', γ', hγ', rfl, hkk'⟩ := hC'
  have h1 : ∀ g j, ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g j)).ncard =
      x g j + x g (j + 1) := fun g j => by
    have := (hk (lam.side g j)).symm.trans (hx g j)
    exact_mod_cast this
  have h2 : ∀ g j, (((⋃ i, range (γ' i)) ∩ lam.edgeSet (lam.side g j)).ncard : ℤ) =
      (x g j + x g (j + 1) : ℕ) + slideShift (cornerPerm lam.sideLeTwo hb) c m (g, j) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side g j) := fun g j => by
    rw [← hkk' (lam.side g j), hk' g j, hx g j]
    push_cast
    rfl
  obtain ⟨τ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic_of_slide hT.side_eq hT.faceMap_eq
    hT.isSmooth hb hγ' h1 hrun h2
  rw [image_val_iUnion_range, image_val_iUnion_range]
  exact curveClass_iUnion_range_eq_of_equiv_loopHomotopic o R A hγ.toIsCurveSystem.coe_opens
    hγ'.toIsCurveSystem.coe_opens τ hε hH

end Skein
