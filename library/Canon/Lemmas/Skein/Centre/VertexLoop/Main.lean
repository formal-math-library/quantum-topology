/-
The peripheral loop in normal position around an ideal vertex of a smooth ideal triangulation.
-/
import Canon.Lemmas.Skein.Centre.VertexLoop.CornerArcs
import Canon.Lemmas.Skein.Centre.VertexLoop.CuspCircle
import Canon.Lemmas.Skein.Centre.VertexLoop.VertexArcs
import Canon.Lemmas.Surface.IdealRealization.FaceIsotopy
import Canon.Lemmas.Surface.PeripheralLoop

/-!
# The loop around an ideal vertex

Let `lam` be a smooth ideal triangulation of an oriented surface without boundary and `v` one of
its ideal vertices.  The normal curve around `v`
(`Surface.IdealTriangulation.exists_isNormalCurve_vertexArcs`) is a peripheral loop: it bounds a
closed disc without its centre around the puncture `v`.

In every face the arcs of the curve lie in the corners at `v`, and a homeomorphism of the ideal
triangle which fixes the points of the sides carries them onto arcs of circles around the
vertices (`Surface.exists_homeomorph_idealTriangle_cornerArcs`).  These homeomorphisms agree on
glued sides, so they act on the surface, and the image of the curve is the circle around the
cusp `v` of the glued space of triangles, which is a peripheral loop
(`Surface.IdealRealization.isPeripheralLoop_cuspCircle`).

## Main statements

* `Surface.IdealTriangulation.exists_isNormalCurve_isPeripheralLoop`: for edge numbers `k` which
  count the ends of the edges at `v`, a peripheral loop in normal position with the edge numbers
  `k`.
* `Surface.IdealTriangulation.exists_isNormalCurve_isPeripheralLoop_cornerNumbers`: the same loop
  with its corner numbers, `1` at the corners of `v` and `0` elsewhere.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {lam : IdealTriangulation S F E} [IsManifold (𝓡∂ 2) ∞ S]

open Classical in
/-- **The peripheral loop around an ideal vertex.**  Let `lam` be a smooth ideal triangulation of
an oriented surface without boundary, `v` an ideal vertex, and `k` the function of the edges
which counts the ends of an edge at `v`.  Then some peripheral loop is in normal position with
the edge numbers `k`: it meets every edge once for each of its ends at `v`. -/
theorem exists_isNormalCurve_isPeripheralLoop [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (v : lam.Vertex)
    {k : E → ℤ} (hk : ∀ f j, k (lam.side f j) =
      (if lam.vertex f j = v then 1 else 0) + (if lam.vertex f (j + 1) = v then 1 else 0)) :
    ∃ C, lam.IsNormalCurve C k ∧ IsPeripheralLoop C := by
  obtain ⟨C, y, hC, hCmem, hy⟩ := exists_isNormalCurve_vertexArcs h v hk
  refine ⟨C, hC, ?_⟩
  have hs : SideLeTwo lam.side := lam.sideLeTwo
  have hb : ∀ f k, ¬ IdealRealization.IsBoundarySide lam.side f k := fun f k hbs =>
    not_isBoundaryEdge_of_boundaryless (lam := lam) (lam.side f k)
      ⟨(f, k), rfl, fun p hp => hbs p hp⟩
  have := lam.finite_faces
  -- the homeomorphisms of the faces which carry the arcs to arcs of circles
  have key : ∀ f : F, ∃ ψ : idealTriangle ≃ₜ idealTriangle,
      (∀ x : idealTriangle, (∃ j, (x : Fin 3 → ℝ) j = 0) → ψ x = x) ∧
      ∀ i ∈ {i | lam.vertex f i = v}, ∀ x : idealTriangle,
        (x : Fin 3 → ℝ) ∈ y (f, i) '' Icc 0 1 ↔
          ‖cornerCoord i ((ψ x : idealTriangle) : Fin 3 → ℝ)‖ = 1 / 8 := fun f =>
    exists_homeomorph_idealTriangle_cornerArcs (by norm_num) le_rfl {i | lam.vertex f i = v}
      (fun i => y (f, i)) (fun i hi => (hy (f, i) hi).1) (fun i hi => (hy (f, i) hi).2.1)
      (fun i hi => (hy (f, i) hi).2.2.1) (fun i hi => (hy (f, i) hi).2.2.2.1)
      (fun i hi => (hy (f, i) hi).2.2.2.2.1) (fun i hi => (hy (f, i) hi).2.2.2.2.2.1)
      (fun i hi => (hy (f, i) hi).2.2.2.2.2.2)
  choose ψ hψside hψarc using key
  have hψside' : ∀ (f : F) (x : idealTriangle), (∃ j, (x : Fin 3 → ℝ) j = 0) →
      (ψ f).symm x = x := fun f x hx => by
    rw [Homeomorph.symm_apply_eq, hψside f x hx]
  -- they fix the points of the sides, so they act on the glued space
  have he : ∀ p q : (_ : F) × idealTriangle, SideGlued lam.side p q →
      SideGlued lam.side ⟨p.1, ψ p.1 p.2⟩ ⟨q.1, ψ q.1 q.2⟩ := by
    rintro p q ⟨k, l, hne, hside, hp, hq, h1, h2⟩
    rw [hψside p.1 p.2 ⟨k + 2, hp⟩, hψside q.1 q.2 ⟨l + 2, hq⟩]
    exact ⟨k, l, hne, hside, hp, hq, h1, h2⟩
  have he' : ∀ p q : (_ : F) × idealTriangle, SideGlued lam.side p q →
      SideGlued lam.side ⟨p.1, (ψ p.1).symm p.2⟩ ⟨q.1, (ψ q.1).symm q.2⟩ := by
    rintro p q ⟨k, l, hne, hside, hp, hq, h1, h2⟩
    rw [hψside' p.1 p.2 ⟨k + 2, hp⟩, hψside' q.1 q.2 ⟨l + 2, hq⟩]
    exact ⟨k, l, hne, hside, hp, hq, h1, h2⟩
  set G : S ≃ₜ IdealRealization lam.side :=
    lam.toHomeomorph.symm.trans (IdealRealization.faceHomeomorph ψ he he') with hG
  have hGface : ∀ (f : F) (x : idealTriangle),
      G (lam.faceMap f x) = IdealRealization.mk lam.side f (ψ f x) := fun f x => by
    change IdealRealization.faceHomeomorph ψ he he'
      (lam.toHomeomorph.symm (lam.toHomeomorph (IdealRealization.mk lam.side f x))) = _
    rw [Homeomorph.symm_apply_apply, IdealRealization.faceHomeomorph_mk]
  -- the image of the curve is the circle around the vertex
  have himg : G '' C = {z : IdealRealization lam.side |
      ∃ (f : F) (i : Fin 3) (x : idealTriangle), Quot.mk (CornerGlued lam.side) (f, i) = v ∧
        ‖cornerCoord i (x : Fin 3 → ℝ)‖ = 1 / 8 ∧ IdealRealization.mk lam.side f x = z} := by
    ext z
    constructor
    · rintro ⟨s, hsC, rfl⟩
      obtain ⟨q, hq, x, hx, rfl⟩ := (hCmem s).1 hsC
      exact ⟨q.1, q.2, ψ q.1 x, hq, (hψarc q.1 q.2 hq x).1 hx, (hGface q.1 x).symm⟩
    · rintro ⟨f, i, x, hfi, hx, rfl⟩
      refine ⟨lam.faceMap f ((ψ f).symm x),
        (hCmem _).2 ⟨(f, i), hfi, (ψ f).symm x, ?_, rfl⟩, ?_⟩
      · exact (hψarc f i hfi _).2 (by rw [Homeomorph.apply_symm_apply]; exact hx)
      · rw [hGface, Homeomorph.apply_symm_apply]
  have hper := IdealRealization.isPeripheralLoop_cuspCircle hs hb v (ρ := 1 / 8) (by norm_num)
    (by norm_num)
  rw [← himg] at hper
  have h2 := hper.image_homeomorph G.symm
  rwa [← Set.image_comp, G.symm_comp_self, Set.image_id] at h2

open Classical in
/-- **The loop around an ideal vertex, with its corner numbers.**  Every ideal vertex `v` of a
smooth ideal triangulation of an oriented surface without boundary is surrounded by a peripheral
loop in normal position whose edge numbers come from the corner numbers `1` at the corners of
the class `v` and `0` at the other corners. -/
theorem exists_isNormalCurve_isPeripheralLoop_cornerNumbers [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (v : lam.Vertex) :
    ∃ (C : Set S) (k : E → ℤ) (x : F → Fin 3 → ℕ), lam.IsNormalCurve C k ∧ IsPeripheralLoop C ∧
      (∀ f j, k (lam.side f j) = x f j + x f (j + 1)) ∧
      (∀ f j, lam.vertex f j = v → x f j = 1) ∧ ∀ f j, lam.vertex f j ≠ v → x f j = 0 := by
  obtain ⟨k, hk⟩ := lam.exists_vertexNumbers v
  obtain ⟨C, hC, hper⟩ := exists_isNormalCurve_isPeripheralLoop h v hk
  refine ⟨C, k, fun f j => if lam.vertex f j = v then 1 else 0, hC, hper, fun f j => ?_,
    fun f j hv => if_pos hv, fun f j hv => if_neg hv⟩
  rw [hk]
  push_cast
  rfl

end IdealTriangulation

end Surface
