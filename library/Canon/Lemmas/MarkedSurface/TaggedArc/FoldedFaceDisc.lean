/-
The disc of a self-folded face of a triangulation on the Farey set.
-/
import Canon.Lemmas.FareySet.CuspPoint
import Canon.Lemmas.MarkedSurface.ArcCurve.FoldedFace

/-!
# The disc of a self-folded face

A face of a triangulation on the Farey set two sides of which carry one label closes up to an
embedded disc in the compact surface, bounded by the closed edge of the third side; the point under
the cusp between the two sides is the only added point inside.

## Main results

* `FareySet.IdealTriangulation.exists_isEmbedding_of_foldedCorner`: this disc.
-/

open Set Metric Topology Surface

namespace FareySet.IdealTriangulation

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] {P : Set K}
  [ChartedSpace (EuclideanHalfSpace 2) K] {E : Type*} [TopologicalSpace E] {G C ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : K // x ∉ P}} {cusp : C → Filter E} {n : ℕ}
  {T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

/-- **The disc of a self-folded face.**  A corner at the cusp `b` both sides of which carry the
label `j`, the far side carrying `i`, gives an embedded closed disc in the compact surface whose
circle is the closed edge `i`, which contains the closed edge `j`, and in which the point under
`b` is the only added point off the circle. -/
theorem exists_isEmbedding_of_foldedCorner (T : IdealTriangulation G p cusp ι) (hP : P.Finite)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) {b u v : C}
    (hc : IsCorner T.label b u v) {i j : ι} (hu : T.label s(b, u) = some j)
    (hv : T.label s(b, v) = some j) (hi : T.label s(u, v) = some i) :
    ∃ e : closedBall (0 : ℂ) 1 → K, IsEmbedding e ∧
      e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} = closure (Subtype.val '' T₀.edgeSet i) ∧
      closure (Subtype.val '' T₀.edgeSet j) ⊆ range e ∧
      (range e ∩ P) \ closure (Subtype.val '' T₀.edgeSet i) = {T.cuspPoint hP b} := by
  -- the corner lies over the corner between the glued sides
  obtain ⟨f, k, hq⟩ : ∃ f k, π (b, u, v) = (f, k + 1) :=
    ⟨(π (b, u, v)).1, (π (b, u, v)).2 + 2, Prod.ext rfl (by simp [add_assoc])⟩
  have hq₁ : π (u, v, b) = (f, k + 2) := by
    rw [hπ.rotate b u v hc, hq]
    simp [add_assoc]
  have hq₂ : π (v, b, u) = (f, k) := by
    rw [hπ.rotate u v b hc.rotate, hq₁]
    simp [add_assoc]
  have hj₁ : T₀.side f (k + 1) = j := by
    simpa [hq, hu] using (hπ.label_eq b u v hc).symm
  have hi₁ : T₀.side f (k + 2) = i := by
    simpa [hq₁, hi] using (hπ.label_eq u v b hc.rotate).symm
  have hj₂ : T₀.side f k = j := by
    simpa [hq₂, Sym2.eq_swap, hv] using (hπ.label_eq v b u hc.rotate.rotate).symm
  have hb : MarkedSurface.cornerPoint T₀ f (k + 1) = T.cuspPoint hP b := by
    rw [T.cuspPoint_eq_cornerLimit hP hL hc, MarkedSurface.cornerPoint_eq_cornerLimit T₀ hP, hq]
  obtain ⟨e, he, -, hcirc, hin, hpt⟩ :=
    MarkedSurface.exists_isEmbedding_of_folded T₀ hP f k (hj₂.trans hj₁.symm)
  rw [hi₁] at hcirc hpt
  rw [hj₂] at hin
  exact ⟨e, he, hcirc, hin, hb ▸ hpt⟩

end FareySet.IdealTriangulation
