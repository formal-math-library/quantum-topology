/-
The points of the circles of a bent bordism triangulated with full ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Ends
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.CircleKey
import Canon.Bordism.Bend
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface

/-!
# The circles of a bent bordism with full ends

When a triangulated surface on a bent bordism has the triangulation of a triangulation with full
ends, its vertices on the circles are those of the two ends: the outgoing circles carry the
vertices of the outgoing end and the incoming circles those of the incoming end.

## Main definitions

* `ShortProofs.TuraevViro.endLabel`: zero on the outgoing circles, one on the incoming ones.

## Main results

* `ShortProofs.TuraevViro.mem_range_of_isCirclePoint_incoming`,
  `mem_range_of_isCirclePoint_outgoing`: the vertices on the circles of the ends.
* `ShortProofs.TuraevViro.exists_isCirclePoint_ι₀`, `exists_isCirclePoint_ι₁`: the vertices of
  the ends are on their circles.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Set Function BordismB DefectTQFT
open _root_.TuraevViro SurfaceTriangulation

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {T₀ : TriangulationB M.carrier}
  {T₁ : TriangulationB N.carrier} {reversed : Bool} {ι : Type}
  {p : ι → (N.sum M.reverse).carrier}

/-- The label of a point of the circles of a bent bordism: zero outgoing, one incoming. -/
def endLabel (y : (N.sum M.reverse).carrier) : ℕ :=
  Sum.elim (fun _ : N.carrier => 0) (fun _ : M.reverse.carrier => 1) y

/-- A point of a face, carried by a map of vertices that keeps the face, is in the complex. -/
theorem map_mem_of_image_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : TriangulationB X} {T' : TriangulationB Y}
    {φ : Fin T.numVertices → Fin T'.numVertices} (hφ : Injective φ)
    (h : ∀ s ∈ T.faces, s.image φ ∈ T'.faces) (x : stdSimplex ℝ (Fin T.numVertices))
    (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization) :
    (stdSimplex.map φ x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨_, h s hs, map_mem_closedFace hφ hxs⟩

variable {T : SurfaceTriangulation reversed W.bendIn p} {A : FullEndsTriangulation W T₀ T₁}

/-- A point of the incoming end is a point of the incoming circles. -/
theorem isCirclePoint_incoming (hT : T.triangulation = A.T) (x : T₀.complex.stdRealization)
    (hs : (x : Fin T₀.numVertices → ℝ) ∈ stdSimplex ℝ (Fin T₀.numVertices)) :
    T.IsCirclePoint (stdSimplex.map
      (fun v => Fin.cast (congrArg TriangulationB.numVertices hT).symm (A.ι₀ v)) ⟨_, hs⟩)
      (Sum.inr (T₀.toHomeomorph x)) := by
  obtain ⟨AT, _, ι₀, _, strict, _, mem, _, _, _, apply₀, _⟩ := A
  obtain rfl : T.triangulation = AT := hT
  refine ⟨map_mem_of_image_mem strict.injective (fun s h => (mem s).2 h) ⟨_, hs⟩ x.2, ?_⟩
  refine (apply₀ x ⟨_, _⟩ fun v => map_coordinate strict.injective ⟨_, hs⟩ v).trans ?_
  exact congrArg (fun t => W.inCollar (t, T₀.toHomeomorph x))
    (halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl)

/-- A point of the outgoing end is a point of the outgoing circles. -/
theorem isCirclePoint_outgoing (hT : T.triangulation = A.T) (x : T₁.complex.stdRealization)
    (hs : (x : Fin T₁.numVertices → ℝ) ∈ stdSimplex ℝ (Fin T₁.numVertices)) :
    T.IsCirclePoint (stdSimplex.map
      (fun v => Fin.cast (congrArg TriangulationB.numVertices hT).symm (A.ι₁ v)) ⟨_, hs⟩)
      (Sum.inl (T₁.toHomeomorph x)) := by
  obtain ⟨AT, _, _, ι₁, _, strict, _, mem, _, _, _, apply₁⟩ := A
  obtain rfl : T.triangulation = AT := hT
  refine ⟨map_mem_of_image_mem strict.injective (fun s h => (mem s).2 h) ⟨_, hs⟩ x.2, ?_⟩
  refine (apply₁ x ⟨_, _⟩ fun v => map_coordinate strict.injective ⟨_, hs⟩ v).trans ?_
  exact congrArg (fun t => W.outCollar (t, T₁.toHomeomorph x))
    (halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl)

/-- A vertex at a point of the incoming circles is one of the incoming end. -/
theorem mem_range_of_isCirclePoint_incoming (hT : T.triangulation = A.T)
    {v : Fin T.triangulation.numVertices} {y : M.carrier}
    (h : T.IsCirclePoint (stdSimplex.vertex v) (Sum.inr y)) :
    Fin.cast (congrArg TriangulationB.numVertices hT) v ∈ range A.ι₀ := by
  let x := T₀.toHomeomorph.symm y
  obtain ⟨s, -, hxs⟩ := mem_iUnion₂.1 x.2
  have hx := isCirclePoint_incoming hT x hxs.1
  rw [T₀.toHomeomorph.apply_symm_apply] at hx
  obtain ⟨a, ha, -⟩ := exists_pos_of_map_pos _ ⟨(x : Fin T₀.numVertices → ℝ), hxs.1⟩ (v' := v)
    (by rw [hx.unique h]; simp [stdSimplex.vertex])
  exact ⟨a, by rw [← ha]; rfl⟩

/-- A vertex at a point of the outgoing circles is one of the outgoing end. -/
theorem mem_range_of_isCirclePoint_outgoing (hT : T.triangulation = A.T)
    {v : Fin T.triangulation.numVertices} {y : N.carrier}
    (h : T.IsCirclePoint (stdSimplex.vertex v) (Sum.inl y)) :
    Fin.cast (congrArg TriangulationB.numVertices hT) v ∈ range A.ι₁ := by
  let x := T₁.toHomeomorph.symm y
  obtain ⟨s, -, hxs⟩ := mem_iUnion₂.1 x.2
  have hx := isCirclePoint_outgoing hT x hxs.1
  rw [T₁.toHomeomorph.apply_symm_apply] at hx
  obtain ⟨a, ha, -⟩ := exists_pos_of_map_pos _ ⟨(x : Fin T₁.numVertices → ℝ), hxs.1⟩ (v' := v)
    (by rw [hx.unique h]; simp [stdSimplex.vertex])
  exact ⟨a, by rw [← ha]; rfl⟩

/-- A vertex of the incoming end is at a point of the incoming circles. -/
theorem exists_isCirclePoint_ι₀ (hT : T.triangulation = A.T) (a : Fin T₀.numVertices) :
    ∃ y, T.IsCirclePoint (stdSimplex.vertex
      (Fin.cast (congrArg TriangulationB.numVertices hT).symm (A.ι₀ a))) (Sum.inr y) := by
  have hm : ((stdSimplex.vertex a : stdSimplex ℝ (Fin T₀.numVertices)) :
      Fin T₀.numVertices → ℝ) ∈ T₀.complex.stdRealization :=
    mem_iUnion₂.2 ⟨_, T₀.singleton_mem a, (stdSimplex.vertex a).2, fun w hw => by
      simp [stdSimplex.vertex, Finset.mem_singleton.not.1 hw]⟩
  have h : T.IsCirclePoint (stdSimplex.map (fun v => Fin.cast
      (congrArg TriangulationB.numVertices hT).symm (A.ι₀ v)) (stdSimplex.vertex a))
      (Sum.inr (T₀.toHomeomorph ⟨_, hm⟩)) :=
    isCirclePoint_incoming hT ⟨_, hm⟩ (stdSimplex.vertex a).2
  rw [stdSimplex.map_vertex] at h
  exact ⟨_, h⟩

/-- A vertex of the outgoing end is at a point of the outgoing circles. -/
theorem exists_isCirclePoint_ι₁ (hT : T.triangulation = A.T) (a : Fin T₁.numVertices) :
    ∃ y, T.IsCirclePoint (stdSimplex.vertex
      (Fin.cast (congrArg TriangulationB.numVertices hT).symm (A.ι₁ a))) (Sum.inl y) := by
  have hm : ((stdSimplex.vertex a : stdSimplex ℝ (Fin T₁.numVertices)) :
      Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization :=
    mem_iUnion₂.2 ⟨_, T₁.singleton_mem a, (stdSimplex.vertex a).2, fun w hw => by
      simp [stdSimplex.vertex, Finset.mem_singleton.not.1 hw]⟩
  have h : T.IsCirclePoint (stdSimplex.map (fun v => Fin.cast
      (congrArg TriangulationB.numVertices hT).symm (A.ι₁ v)) (stdSimplex.vertex a))
      (Sum.inl (T₁.toHomeomorph ⟨_, hm⟩)) :=
    isCirclePoint_outgoing hT ⟨_, hm⟩ (stdSimplex.vertex a).2
  rw [stdSimplex.map_vertex] at h
  exact ⟨_, h⟩

end ShortProofs.TuraevViro
