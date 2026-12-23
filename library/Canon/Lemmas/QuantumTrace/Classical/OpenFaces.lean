/-
Open faces of an ideal triangulation: adjacent faces, points in them, and curves between them.
-/
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Lemmas.Surface.NormalCurvePieces.Lift

/-!
# Open faces of an ideal triangulation

The open faces of an ideal triangulation, the images of the open triangle under the
characteristic maps of the faces, are the pieces into which the edges cut the surface.  This
file collects what the short-piece position of a closed curve needs of them.

## Main statements

* `Surface.IdealTriangulation.exists_ne_face`: in a surface without boundary every face has a
  common edge with a different face.
* `Surface.IdealTriangulation.exists_mem_Ioo_mem_edgeSet_of_ne`: a curve from an open face to
  another one crosses an edge.
* `Surface.IdealTriangulation.exists_injective_forall_mem_image`: distinct points in prescribed
  open faces.
-/

open Set
open scoped Manifold

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- **Adjacent faces.**  In a surface without boundary every face of an ideal triangulation has a
common edge with a different face: its three sides cannot be glued in pairs. -/
theorem exists_ne_face [ChartedSpace (EuclideanHalfSpace 2) S]
    [BoundarylessManifold (𝓡∂ 2) S] (T : IdealTriangulation S F E) (f : F) :
    ∃ f' ≠ f, ∃ k k' : Fin 3, T.side f' k' = T.side f k := by
  by_contra hcon
  push Not at hcon
  -- no edge is a boundary edge
  have hnb : ∀ e, ¬ T.IsBoundaryEdge e := fun e he => by
    have h1 : T.edgeSet e ⊆ (𝓡∂ 2).boundary S := by
      rw [T.boundary_eq_iUnion_edgeSet]
      exact subset_biUnion_of_mem (u := fun e => T.edgeSet e) he
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
    exact (T.edgeSet_nonempty e).ne_empty (subset_empty_iff.1 h1)
  -- every side of the face is glued to another of its sides
  have hglue : ∀ k : Fin 3, ∃ k' : Fin 3, k' ≠ k ∧ T.side f k' = T.side f k := fun k => by
    by_contra hk
    push Not at hk
    refine hnb (T.side f k) ⟨(f, k), rfl, fun q hq => ?_⟩
    by_contra hne
    have hq1 : q.1 = f := by
      by_contra h
      exact hcon q.1 h k q.2 hq
    have hq2 : T.side q.1 q.2 = T.side f k := hq
    rw [hq1] at hq2
    exact hk q.2 (fun h2 => hne (Prod.ext hq1 h2)) hq2
  obtain ⟨k0, hk0, e0⟩ := hglue 0
  obtain ⟨k1, hk1, e1⟩ := hglue 1
  obtain ⟨k2, hk2, e2⟩ := hglue 2
  have h01 : T.side f 0 = T.side f 1 := by
    fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> simp_all
  have h12 : T.side f 1 = T.side f 2 := by
    fin_cases k0 <;> fin_cases k1 <;> fin_cases k2 <;> simp_all
  rcases T.side_le_two (f, 0) (f, 1) (f, 2) h01 h12 with h | h | h <;> simp at h

/-- **A curve between two open faces crosses an edge.**  If a curve of a triangulated surface
starts in an open face and ends in a different one, it lies on an edge at some parameter in
between. -/
theorem exists_mem_Ioo_mem_edgeSet_of_ne (T : IdealTriangulation S F E) {γ : ℝ → S} {u v : ℝ}
    (huv : u < v) (hγ : ContinuousOn γ (Icc u v)) {f₀ f₁ : F} (hne : f₀ ≠ f₁)
    (hu : γ u ∈ T.faceMap f₀ '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i})
    (hv : γ v ∈ T.faceMap f₁ '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i}) :
    ∃ s ∈ Ioo u v, ∃ e, γ s ∈ T.edgeSet e := by
  by_contra hcon
  push Not at hcon
  -- otherwise the curve lifts to one face, which is the face of both ends
  obtain ⟨f, y, -, hy, -⟩ := T.exists_continuousOn_lift_of_notMem_edgeSet huv hγ hcon
  obtain ⟨x₀, hx₀, hx₀u⟩ := hu
  obtain ⟨x₁, hx₁, hx₁v⟩ := hv
  obtain ⟨h0, hy0⟩ := hy u (left_mem_Icc.2 huv.le)
  obtain ⟨h1, hy1⟩ := hy v (right_mem_Icc.2 huv.le)
  exact hne ((T.eq_of_faceMap_eq_of_pos hx₀ (hx₀u.trans hy0.symm)).1.trans
    (T.eq_of_faceMap_eq_of_pos hx₁ (hx₁v.trans hy1.symm)).1.symm)

/-- **Distinct points in prescribed open faces.**  For every finite list of faces of an ideal
triangulation there are pairwise different points of the surface, the `k`-th one in the `k`-th
open face of the list. -/
theorem exists_injective_forall_mem_image (T : IdealTriangulation S F E) {n : ℕ}
    (g : Fin n → F) :
    ∃ q : Fin n → S, Function.Injective q ∧
      ∀ k, q k ∈ T.faceMap (g k) '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  -- the point with the barycentric coordinates `1 / (k + 3)`, `1 / (k + 3)`, `1 - 2 / (k + 3)`
  set p : Fin n → Fin 3 → ℝ :=
    fun k => ![1 / ((k : ℝ) + 3), 1 / ((k : ℝ) + 3), 1 - 2 / ((k : ℝ) + 3)] with hp
  have hk3 : ∀ k : Fin n, (3 : ℝ) ≤ (k : ℝ) + 3 := fun k => by
    linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  have h01 : ∀ k : Fin n, 0 < 1 / ((k : ℝ) + 3) ∧ 1 / ((k : ℝ) + 3) < 1 := fun k =>
    ⟨by have := hk3 k; positivity, by
      rw [div_lt_one (by linarith [hk3 k])]
      linarith [hk3 k]⟩
  have h2 : ∀ k : Fin n, 0 < 1 - 2 / ((k : ℝ) + 3) ∧ 1 - 2 / ((k : ℝ) + 3) < 1 := fun k =>
    ⟨by
      have : 2 / ((k : ℝ) + 3) < 1 := by
        rw [div_lt_one (by linarith [hk3 k])]
        linarith [hk3 k]
      linarith, by
      have : 0 < 2 / ((k : ℝ) + 3) := by have := hk3 k; positivity
      linarith⟩
  have hpos : ∀ k i, 0 < p k i := fun k i => by
    fin_cases i
    exacts [(h01 k).1, (h01 k).1, (h2 k).1]
  have hlt : ∀ k i, p k i < 1 := fun k i => by
    fin_cases i
    exacts [(h01 k).2, (h01 k).2, (h2 k).2]
  have hmem : ∀ k, p k ∈ idealTriangle := fun k =>
    mem_idealTriangle_iff.2 ⟨fun i => (hpos k i).le, by
      show 1 / ((k : ℝ) + 3) + 1 / ((k : ℝ) + 3) + (1 - 2 / ((k : ℝ) + 3)) = 1
      ring, fun i => (hlt k i).ne⟩
  refine ⟨fun k => T.faceMap (g k) ⟨p k, hmem k⟩, fun k l hkl => ?_,
    fun k => ⟨⟨p k, hmem k⟩, hpos k, rfl⟩⟩
  have h1 : 1 / ((k : ℝ) + 3) = 1 / ((l : ℝ) + 3) :=
    congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 0)
      (T.eq_of_faceMap_eq_of_pos (x := ⟨p k, hmem k⟩) (hpos k) hkl).2
  rw [one_div, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h1
  exact Fin.ext h1

end IdealTriangulation

end Surface
