/-
The class of a stated diagram exists and is unique.
-/
import Canon.Lemmas.Skein.DiagramClass.Exists
import Canon.Lemmas.Skein.DiagramClass.Unique

/-!
# The class of a stated diagram

A stated diagram has at most one class (`Skein.StatedSkein.IsDiagramClass`), by the form of the
definition.  On a surface whose boundary edges are lines, it has one: the class of any
positively ordered tangle in diagram position over it.  Here a boundary edge is a line when any
two of its points are comparable in the direction of the boundary, and the surface carries a
smooth function which increases along the boundary and is injective on every boundary edge.

## Main results

* `Skein.StatedTangle.HasDiagramOf.isInDiagramPosition`: a stated tangle with the stated diagram
  of a stated tangle in diagram position is in diagram position.
* `Skein.StatedSkein.IsDiagramClass.unique`: a stated diagram has at most one class.
* `Skein.StatedSkein.isDiagramClass_mk`: the class of a positively ordered tangle in diagram
  position is the class of its stated diagram.
* `Skein.StatedSkein.existsUnique_isDiagramClass`: a stated diagram has exactly one class.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}
  {D : StatedSurfaceTangle I S}

omit [FiniteDimensional ℝ E] in
/-- A stated tangle `T` with the stated diagram of a stated tangle `D` in diagram position is in
diagram position: the change of heights that carries `D` to `T` carries the bands of `D` to
bands in diagram position, and the heights of the ends of `T` over one boundary edge are
different because `T` is a tangle. -/
theorem StatedTangle.HasDiagramOf.isInDiagramPosition {T : StatedSurfaceTangle I S}
    (h : T.HasDiagramOf D) (hD : D.IsInDiagramPosition) : T.IsInDiagramPosition := by
  obtain ⟨f, hf, hpos, e, s⟩ := h
  obtain ⟨n, m, c, a, σ, hdp, hD1⟩ := hD
  obtain ⟨n', m', c', a', σ', hpar', hB', -⟩ := T.2
  have hinj : Function.Injective fun p : S × ℝ => (p.1, f p) :=
    KRel.injective_heightChange (φ := fun x z => f (x, z)) fun x =>
      strictMono_of_deriv_pos (hpos x)
  have hmem : ∀ p ∈ bandSystemSet c a, ((p.1, f p) : S × ℝ) ∈ bandSystemSet c' a' :=
    fun p hp => by
      rw [← hB', e, hD1]
      exact ⟨p, hp, rfl⟩
  have hend : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ I.boundary S →
      q.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
      f p = f q → p = q := fun p hp q hq hpb hqb hcc hpq =>
    hinj (hpar'.2.2.2 _ (hmem p hp) _ (hmem q hq)
      ((KRel.mem_boundary_prod_line_iff (p := (p.1, f p))).2 hpb)
      ((KRel.mem_boundary_prod_line_iff (p := (q.1, f q))).2 hqb) hcc hpq)
  refine ⟨n, m, _, _, σ, hdp.comp_heightChange hf hpos hend, Prod.ext ?_ (funext fun l => ?_)⟩
  · rw [e, hD1]
    exact (TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f p)) c a).symm
  · rw [s l, hD1]
    exact (TangleStack.bandEnds_comp (fun p : S × ℝ => (p.1, f p)) a σ l).symm

namespace StatedSkein

variable [Fact (Module.finrank ℝ E = 2)]

/-- A stated diagram has at most one class in the stated skein module. -/
theorem IsDiagramClass.unique {x y : StatedSkein o R r} (hx : IsDiagramClass o R r D x)
    (hy : IsDiagramClass o R r D y) : x = y := by
  obtain ⟨T, hT⟩ := hx.2.1
  rw [hx.2.2 T hT, hy.2.2 T hT]

/-- Let any two different points of one boundary edge of the oriented surface `S` be comparable
in the direction of the boundary.  If the stated tangle `T` in diagram position is positively
ordered and has the stated diagram of the stated tangle `D` in diagram position, then the class
of `T` in the stated skein module is the class of the stated diagram of `D`. -/
theorem isDiagramClass_mk
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v)
    (hD : D.IsInDiagramPosition) {T : StatedSurfaceTangle I S} (hT : T.HasDiagramOf D)
    (hTd : T.IsInDiagramPosition) (hTo : T.IsPositivelyOrdered o) :
    IsDiagramClass o R r D (StatedSkein.mk o R r T) :=
  ⟨hD, ⟨T, hTd, hT, hTo⟩, fun _ hT' => hT.mk_eq_mk hT'.2.1 hTo hT'.2.2 hcomp R r⟩

/-- **A stated diagram has exactly one class.**  Let `S` be an oriented surface with a smooth
function `k` which increases along the boundary, in the direction induced by the orientation,
and which is injective on every boundary edge, and let any two different points of one boundary
edge be comparable in the direction of the boundary.  Then the stated diagram of every stated
tangle `D` in diagram position has exactly one class in the stated skein module. -/
theorem existsUnique_isDiagramClass {k : S → ℝ} (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hmono : ∀ v w, BoundaryPrecedes o v w → k v < k w)
    (hinj : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S,
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      k v = k w → v = w)
    (hcomp : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S, v ≠ w →
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      BoundaryPrecedes o v w ∨ BoundaryPrecedes o w v)
    (hD : D.IsInDiagramPosition) : ∃! x : StatedSkein o R r, IsDiagramClass o R r D x := by
  obtain ⟨T, hT, hTd, hTo⟩ := hD.exists_hasDiagramOf hk hmono hinj
  exact ⟨_, isDiagramClass_mk hcomp hD hT hTd hTo, fun y hy =>
    hy.unique (isDiagramClass_mk hcomp hD hT hTd hTo)⟩

end StatedSkein

end Skein
