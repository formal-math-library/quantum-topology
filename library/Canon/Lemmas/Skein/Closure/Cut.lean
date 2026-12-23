/-
The closure of a glued space of ideal triangles is cut along the sides of the fans into the
surface and the triangles of the fans, which are summands of the cut closure.
-/
import Canon.Lemmas.Skein.Closure.Maps
import Canon.Lemmas.Surface.IdealRealization.Unglue
import Canon.Lemmas.Surface.IdealRealization.Summand
import Canon.Lemmas.Skein.JointTransverse
import Canon.Surface.IdealTriangulation.FaceMapFamily

/-!
# Cutting the closure along the sides of the fans

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`.  The projection `P.proj` of the cut closure onto the closure
`S^` cuts `S^` along the wall `P.wall`, the union of the sides of the triangles of the fans,
in the sense of `Skein.IsWallCut`; and the cut closure is the disjoint union of `S` and of the
triangles of the fans, each of which is a summand (`Skein.IsSummand`).

## Main definitions

* `Surface.ClosurePattern.triangulation`, `Surface.ClosurePattern.cutTriangulation`: the
  closure and the cut closure, triangulated by their triangles.

## Main statements

* `Surface.ClosurePattern.isWallCut`: the projection of the cut closure is a cut along the wall.
* `Surface.ClosurePattern.wall_eq_iUnion`: the wall is the union of the edges of the closure
  which are sides of the triangles of the fans.
* `Surface.ClosurePattern.isWallTransverse_of_isJointlyVerticallyTransverse`: a stated tangle
  of the closure which is vertically transverse to all the edges at once is transverse to the
  wall.
* `Surface.ClosurePattern.exists_isSummand_cutIncl`,
  `Surface.ClosurePattern.exists_isSummand_earMap`: the surface and the triangles of the fans
  are summands of the cut closure; `mem_range_cutIncl_or`, `disjoint_range_cutIncl_earMap`,
  `disjoint_range_earMap`: they cover it and are pairwise disjoint.
* `Surface.ClosurePattern.boundary_eq_empty`: the closure has no boundary.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

open IdealRealization

/-- The triangles of a glued space of ideal triangles, as maps from the model triangle, are the
characteristic maps of the faces of its triangulation by its triangles. -/
theorem IdealTriangulation.isFaceMapFamily_ofSide {F : Type u} {E : Type t} [Finite F]
    {side : F → Fin 3 → E} (hsurj : ∀ e, ∃ f k, side f k = e) (hle : SideLeTwo side) :
    (IdealTriangulation.ofSide side hsurj hle).IsFaceMapFamily ModelTriangle.triangulation.{u}
      fun f => IdealRealization.map (fun _ => f) (fun _ _ _ => Subsingleton.elim _ _) (side f)
        fun _ _ => rfl :=
  fun _ _ => rfl

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

/-- Every label of the cut closure is the label of a side. -/
theorem cutSide_surjective (hsurj : ∀ e, ∃ f k, side₀ f k = e) (e : E ⊕ P.Ear × Fin 3) :
    ∃ f k, P.cutSide f k = e := by
  rcases e with e | ⟨y, k⟩
  · obtain ⟨f, k, rfl⟩ := hsurj e
    exact ⟨Sum.inl f, k, rfl⟩
  · exact ⟨Sum.inr y, k, rfl⟩

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- The closure of a glued space of ideal triangles, triangulated by its triangles. -/
abbrev triangulation (hsurj : ∀ e, ∃ f k, side₀ f k = e) :
    IdealTriangulation (IdealRealization P.side) P.Face P.Label :=
  IdealTriangulation.ofSide P.side (P.side_surjective hsurj) (P.sideLeTwo_side hs₀.out)

/-- The cut closure of a glued space of ideal triangles, triangulated by its triangles. -/
abbrev cutTriangulation (hsurj : ∀ e, ∃ f k, side₀ f k = e) :
    IdealTriangulation (IdealRealization P.cutSide) P.Face (E ⊕ P.Ear × Fin 3) :=
  IdealTriangulation.ofSide P.cutSide (P.cutSide_surjective hsurj) (P.sideLeTwo_cutSide hs₀.out)

omit [Finite F] in
/-- The closure has no boundary. -/
theorem boundary_eq_empty : (𝓡∂ 2).boundary (IdealRealization P.side) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨k, -, hk⟩ := (mk_mem_boundary_iff f x).1 hz
  exact P.not_isBoundarySide_side f k hk

omit [Finite F] hs₀ in
/-- The labels of the sides of the closure which are free in the cut closure are the labels of
the sides of the triangles of the fans. -/
theorem exists_isBoundarySide_cutSide_iff (e : P.Label) :
    (∃ f k, P.side f k = e ∧ IsBoundarySide P.cutSide f k ∧ ¬ IsBoundarySide P.side f k) ↔
      ∃ y k, P.side (Sum.inr y) k = e := by
  constructor
  · rintro ⟨f | y, k, rfl, hb, -⟩
    · have hb' := (P.isBoundarySide_cutSide_inl_iff f k).1 hb
      exact ⟨⟨⟨(f, k), hb'⟩, 0⟩, 2, P.earSide_zero_two ⟨(f, k), hb'⟩⟩
    · exact ⟨y, k, rfl⟩
  · rintro ⟨y, k, rfl⟩
    exact ⟨Sum.inr y, k, rfl, P.isBoundarySide_cutSide_inr y k, P.not_isBoundarySide_side _ k⟩

/-- **The wall is the union of the edges of the closure which are sides of the triangles of the
fans.** -/
theorem wall_eq_iUnion (hsurj : ∀ e, ∃ f k, side₀ f k = e) :
    P.wall = ⋃ e : {e : P.Label // ∃ y k, P.side (Sum.inr y) k = e},
      (P.triangulation hsurj).edgeSet e.1 := by
  ext z
  simp only [wall, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨y, x, k, hx, rfl⟩
    refine ⟨⟨P.side (Sum.inr y) (k + 1), y, k + 1, rfl⟩, Sum.inr y, k + 1, x, rfl, ?_, rfl⟩
    have e : k + 1 + 2 = k := by
      fin_cases k <;> rfl
    rw [e]
    exact hx
  · rintro ⟨⟨e, y, k, rfl⟩, hz⟩
    have hz' : z ∈ (P.triangulation hsurj).faceMap (Sum.inr y) ''
        {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
      (IdealTriangulation.edgeSet_side (P.triangulation hsurj) (Sum.inr y) k) ▸ hz
    obtain ⟨x, hx, rfl⟩ := hz'
    exact ⟨y, x, k + 2, hx, rfl⟩

/-- The wall is the seam of the cut closure in the closure. -/
theorem wall_eq_seam (hsurj : ∀ e, ∃ f k, side₀ f k = e) :
    P.wall = seam P.cutSide P.side := by
  have := P.sideLeTwo_side hs₀.out
  rw [P.wall_eq_iUnion hsurj,
    seam_eq_iUnion (hs := ⟨P.sideLeTwo_side hs₀.out⟩) P.cutSide (P.side_surjective hsurj)]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨e, he⟩, hz⟩
    exact ⟨⟨e, (P.exists_isBoundarySide_cutSide_iff e).2 he⟩, hz⟩
  · rintro ⟨⟨e, he⟩, hz⟩
    exact ⟨⟨e, (P.exists_isBoundarySide_cutSide_iff e).1 he⟩, hz⟩

/-- **The projection of the cut closure cuts the closure along the wall.** -/
theorem isWallCut (hsurj : ∀ e, ∃ f k, side₀ f k = e) :
    Skein.IsWallCut (orientation (side := P.cutSide)) (orientation (side := P.side)) P.proj
      P.wall := by
  rw [P.wall_eq_seam hsurj]
  exact isWallCut_map P.cutLabel P.side_eq_cutLabel (P.cutSide_surjective hsurj)
    (P.side_surjective hsurj)

/-- **A stated tangle of the closure which is vertically transverse to all the edges at once is
transverse to the wall.** -/
theorem isWallTransverse_of_isJointlyVerticallyTransverse (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {U : Skein.StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)}
    (hU : U.IsJointlyVerticallyTransverse
      fun e : {e : P.Label // ¬ (P.triangulation hsurj).IsBoundaryEdge e} =>
        (P.triangulation hsurj).edgeSet e.1) :
    U.IsWallTransverse P.wall := by
  have := (P.triangulation hsurj).finite_edges
  rw [P.wall_eq_iUnion hsurj]
  refine (Skein.StatedTangle.isWallTransverse_iUnion_iff
    (c := fun e : {e : P.Label // ∃ y k, P.side (Sum.inr y) k = e} =>
      (P.triangulation hsurj).edgeSet e.1)
    (fun e => (P.triangulation hsurj).isClosed_edgeSet e.1)
    (fun e e' hee => (P.triangulation hsurj).edgeSet_disjoint fun h => hee (Subtype.ext h))
    (fun e => ((P.triangulation hsurj).isConnected_edgeSet e.1).isPreconnected) U).2 ?_
  refine hU.of_range_subset ?_
  rintro _ ⟨⟨e, y, k, rfl⟩, rfl⟩
  refine ⟨⟨P.side (Sum.inr y) k, ?_⟩, rfl⟩
  rintro ⟨p, -, huniq⟩
  exact P.not_isBoundarySide_side (Sum.inr y) k fun q hq =>
    (huniq q hq).trans (huniq (Sum.inr y, k) rfl).symm

omit [Finite F] in
/-- **The surface is a summand of the cut closure.** -/
theorem exists_isSummand_cutIncl :
    ∃ r₀ : IdealRealization P.cutSide → IdealRealization side₀,
      Skein.IsSummand (orientation (side := side₀)) (orientation (side := P.cutSide))
        P.cutIncl r₀ := by
  refine exists_isSummand_map (fun f k p hp => ?_) ?_
  · obtain ⟨g | y, l⟩ := p
    · exact ⟨g, rfl, Sum.inl_injective hp⟩
    · exact absurd hp (by simp [cutSide])
  · rintro ⟨z⟩
    obtain ⟨f | y, x, -⟩ := exists_rep z
    · exact ⟨IdealRealization.mk side₀ f x⟩
    · exact ⟨IdealRealization.mk side₀ y.1.1.1 x⟩

omit [Finite F] in
/-- **Every triangle of a fan is a summand of the cut closure.** -/
theorem exists_isSummand_earMap (y : P.Ear) :
    ∃ r : IdealRealization P.cutSide → ModelTriangle.{u},
      Skein.IsSummand ModelTriangle.orientation.{u} (orientation (side := P.cutSide))
        (P.earMap y) r := by
  refine exists_isSummand_map (fun f k p hp => ?_) fun _ => ⟨IdealRealization.mk _ PUnit.unit IdealRealization.centre⟩
  obtain ⟨g | y', l⟩ := p
  · exact absurd hp (by simp [cutSide])
  · have e : (y', l) = (y, k) := Sum.inr_injective hp
    simp only [Prod.mk.injEq] at e
    exact ⟨PUnit.unit, by rw [e.1], e.2⟩

omit [Finite F] hs₀ in
/-- The surface and the triangles of the fans cover the cut closure. -/
theorem mem_range_cutIncl_or (z : IdealRealization P.cutSide) :
    z ∈ range P.cutIncl ∨ ∃ y, z ∈ range (P.earMap y) := by
  obtain ⟨f | y, x, rfl⟩ := exists_rep z
  · exact Or.inl ⟨IdealRealization.mk side₀ f x, rfl⟩
  · exact Or.inr ⟨y, IdealRealization.mk _ PUnit.unit x, rfl⟩

omit [Finite F] in
/-- In the cut closure the surface does not meet the triangles of the fans. -/
theorem disjoint_range_cutIncl_earMap (y : P.Ear) :
    Disjoint (range P.cutIncl) (range (P.earMap y)) := by
  rw [Set.disjoint_right]
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, x, rfl⟩ := exists_rep w
  refine mk_notMem_range_map (P.sideLeTwo_cutSide hs₀.out) (fun f k p hp => ?_) (by simp) x
  obtain ⟨g | y, l⟩ := p
  · exact ⟨g, rfl, Sum.inl_injective hp⟩
  · exact absurd hp (by simp [cutSide])

omit [Finite F] in
/-- In the cut closure two different triangles of the fans do not meet. -/
theorem disjoint_range_earMap {y y' : P.Ear} (hy : y ≠ y') :
    Disjoint (range (P.earMap y)) (range (P.earMap y')) := by
  rw [Set.disjoint_right]
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, x, rfl⟩ := exists_rep w
  refine mk_notMem_range_map (P.sideLeTwo_cutSide hs₀.out) (fun f k p hp => ?_)
    (by simpa using hy.symm) x
  obtain ⟨g | y'', l⟩ := p
  · exact absurd hp (by simp [cutSide])
  · have e : (y'', l) = (y, k) := Sum.inr_injective hp
    simp only [Prod.mk.injEq] at e
    exact ⟨PUnit.unit, by rw [e.1], e.2⟩

end ClosurePattern

end Surface
