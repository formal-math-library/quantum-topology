/-
Slides across a vertex and free homotopies of the curves preserve smooth multicurves.
-/
import Canon.Lemmas.Surface.VertexSlide.Track
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Lemmas.Surface.NormalCurve.Unique
import Canon.Lemmas.Surface.NormalCurveNull

/-!
# Curve systems that sweep out smooth multicurves, up to free homotopy

A curve system of an oriented surface sweeps out a smooth multicurve exactly when none of its
curves is freely homotopic to a constant curve.  Hence the property passes between two curve
systems whose curves correspond bijectively, each curve of the first being freely homotopic to
its partner run forwards or backwards.  For the subsets in normal position for a smooth ideal
triangulation of the complement of the vertices of a triangulation of a closed surface, seen in
the closed surface, this applies to two subsets with the same numbers of points on the edges,
and to two subsets whose numbers differ by a slide across a vertex.

## Main statements

* `Surface.IsCurveSystem.isSmoothMulticurve_iff_of_equiv_loopHomotopic`: two curve systems
  which are freely homotopic curve by curve, up to a bijection of the curves and the directions,
  sweep out smooth multicurves together.
* `Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_iff`: two subsets in
  normal position with the same edge numbers are smooth multicurves of the closed surface
  together.
* `Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_iff_of_slide`: two
  subsets in normal position whose edge numbers differ by a slide across a vertex are smooth
  multicurves of the closed surface together.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}

/-- **Freely homotopic curve systems are multicurves together.**  Let the curves of two curve
systems of an oriented surface correspond bijectively, each curve of the first being freely
homotopic to its partner run forwards or backwards.  Then the first system sweeps out a smooth
multicurve exactly when the second does: a curve of a curve system bounds a disc exactly when
it is freely homotopic to a constant curve. -/
theorem IsCurveSystem.isSmoothMulticurve_iff_of_equiv_loopHomotopic
    (o : Manifold.Orientation (𝓡∂ 2) S) {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}
    (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ') (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (γ i) fun s => γ' (σ i) (ε i * s)) :
    IsSmoothMulticurve (⋃ i, range (γ i)) ↔ IsSmoothMulticurve (⋃ i, range (γ' i)) := by
  obtain ⟨hsys, hU⟩ := hγ'.comp_equiv_mul σ hε
  rw [← hU]
  exact ⟨fun hC => hsys.isSmoothMulticurve_of_forall_not_loopHomotopic fun i x hx =>
      hγ.not_nullHomotopic o hC i x ((hH i).trans hx),
    fun hC => hγ.isSmoothMulticurve_of_forall_not_loopHomotopic fun i x hx =>
      hsys.not_nullHomotopic o hC i x ((hH i).symm.trans hx)⟩

namespace IdealTriangulation

/-- **Normal curves with the same edge numbers are multicurves of the filled surface
together.**  Let `U` be an open subset of an oriented surface `S` and `lam` a smooth ideal
triangulation of `U`.  Of two subsets of `U` in normal position with the same numbers of points
on the edges, one is a smooth multicurve of `S` exactly when the other is. -/
theorem IsNormalCurve.isSmoothMulticurve_image_val_iff {o : Manifold.Orientation (𝓡∂ 2) S}
    {U : Opens S} {lam : IdealTriangulation U F E}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {C C' : Set U} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k) :
    IsSmoothMulticurve (Subtype.val '' C : Set S) ↔
      IsSmoothMulticurve (Subtype.val '' C' : Set S) := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  obtain ⟨n', γ', hγ', rfl, hk'⟩ := hC'
  have hkk : ∀ e, ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard =
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard := fun e => by
    exact_mod_cast (hk e).symm.trans (hk' e)
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic h hγ' hkk
  rw [image_val_iUnion_range, image_val_iUnion_range]
  exact hγ.toIsCurveSystem.coe_opens.isSmoothMulticurve_iff_of_equiv_loopHomotopic o
    hγ'.toIsCurveSystem.coe_opens σ hε fun i => (hH i).comp continuous_subtype_val

open IdealRealization in
/-- **A slide across a vertex preserves the multicurves of the closed surface.**  Let `T` be a
triangulation of the oriented surface `S` by closed triangles and `lam` its restriction to the
complement `U` of the vertices, a smooth ideal triangulation.  Let `C` and `C'` be subsets of
`U` in normal position, `C` with the corner numbers `x`, such that the numbers of points of
`C'` on the edges are those of `C` changed by the slide of the run `c, σ c, …, σ^(m-1) c` of
corners across their vertex.  Then `C` is a smooth multicurve of `S` exactly when `C'` is. -/
theorem IsNormalCurve.isSmoothMulticurve_image_val_iff_of_slide
    {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}
    {U : Opens S} {lam : IdealTriangulation U F E} (hT : IsSmoothClosedTriangulation o T lam)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C C' : Set U} {k k' : E → ℤ}
    {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k')
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) {c : F × Fin 3} {m : ℕ}
    (hrun : IsSlideRun (cornerPerm lam.sideLeTwo hb) x c m)
    (hk' : ∀ f j, k' (lam.side f j) = k (lam.side f j) +
      slideShift (cornerPerm lam.sideLeTwo hb) c m (f, j) +
        slideShift (cornerPerm lam.sideLeTwo hb) c m (partner lam.side f j)) :
    IsSmoothMulticurve (Subtype.val '' C : Set S) ↔
      IsSmoothMulticurve (Subtype.val '' C' : Set S) := by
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
  exact hγ.toIsCurveSystem.coe_opens.isSmoothMulticurve_iff_of_equiv_loopHomotopic o
    hγ'.toIsCurveSystem.coe_opens τ hε hH

end IdealTriangulation

end Surface
