import Canon.Geometry.Manifold.BoundaryArc
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OrientedBoundaryEdge
import Canon.Manifold.OrientedBoundarySign

/-!
# Tests for positive and negative orientations on a boundary edge

The relation `Manifold.Orientation.HasSignOn o j oW b ε` is tested as follows.

* The boundary orientation is positive on every set and its reverse is negative on every set;
  reversing an orientation exchanges the two signs; a sign on a set is a sign on every smaller
  set; an orientation with a sign is an orientation of the whole boundary, as `j` is then a
  bijection onto the boundary.
* For a manifold `W` modelled on a closed half-space and `M` without boundary, where the
  boundary orientation is determined: the sign is read off at the points over `b` only; an
  orientation does not have both signs on a set that meets the boundary; on a connected part of
  the boundary, and so on a boundary edge (`Manifold.IsBoundaryArc`), it has one of them, and
  there negative means not positive.
* The half-plane `{y | 0 ≤ y 0}` with its standard orientation and the line, by `x ↦ (0, -x)`:
  the standard orientation of the line is positive on every set and is not negative on a set
  that meets the edge; the reversed orientation is negative on every set, and it is positive
  exactly on the sets that miss the edge. By `x ↦ (0, s x)` with `s > 0`, which runs along the
  edge the other way, the standard orientation of the line is negative; and by the map that
  collapses the line to a point no orientation has a sign.
-/

namespace Manifold

open scoped Manifold ContDiff
open Module Set

namespace Orientation

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  {o : Orientation I M} {oW : Orientation J W} {j : M → W} {b : Set W} {ε : ℤˣ}

/-- Example. The boundary orientation is positive on every set. -/
theorem IsBoundary.hasSignOn_one (h : o.IsBoundary j oW) (b : Set W) : o.HasSignOn j oW b 1 :=
  ⟨o, h, fun _ _ => by rw [if_pos rfl]⟩

/-- Example. The reverse of the boundary orientation is negative on every set. -/
theorem IsBoundary.hasSignOn_neg_one (h : o.IsBoundary j oW) (b : Set W) :
    (-o).HasSignOn j oW b (-1) :=
  ⟨o, h, fun _ _ => by rw [if_neg (by decide)]⟩

/-- Property. Reversing the orientation exchanges positive and negative. -/
theorem hasSignOn_neg_iff : (-o).HasSignOn j oW b ε ↔ o.HasSignOn j oW b (-ε) := by
  have key : ∀ (o' : Orientation I M) (x : M),
      ((-o).toFun x = if ε = 1 then o'.toFun x else (-o').toFun x) ↔
        (o.toFun x = if -ε = 1 then o'.toFun x else (-o').toFun x) := by
    intro o' x
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl, if_neg (by decide), neg_toFun, neg_toFun]
      exact neg_eq_iff_eq_neg (a := o.toFun x) (b := o'.toFun x)
    · rw [if_neg (by decide), if_pos (by decide), neg_toFun, neg_toFun]
      exact neg_inj (a := o.toFun x) (b := o'.toFun x)
  constructor
  · rintro ⟨o', ho', h⟩
    exact ⟨o', ho', fun x hx => (key o' x).1 (h x hx)⟩
  · rintro ⟨o', ho', h⟩
    exact ⟨o', ho', fun x hx => (key o' x).2 (h x hx)⟩

/-- Property. A sign on a set is a sign on every smaller set. -/
theorem HasSignOn.mono (h : o.HasSignOn j oW b ε) {b' : Set W} (hb : b' ⊆ b) :
    o.HasSignOn j oW b' ε := by
  obtain ⟨o', ho', h⟩ := h
  exact ⟨o', ho', fun x hx => h x (hb hx)⟩

/-- Property. An orientation with a sign on some set is an orientation of the whole boundary:
the image of `j` is the boundary. -/
theorem HasSignOn.range_eq (h : o.HasSignOn j oW b ε) : range j = J.boundary W := by
  obtain ⟨o', ⟨-, -, hrange, -⟩, -⟩ := h
  exact hrange

/-- Property. An orientation with a sign on some set is an orientation of the boundary itself:
the map `j` is injective. -/
theorem HasSignOn.injective (h : o.HasSignOn j oW b ε) : Function.Injective j := by
  obtain ⟨o', ⟨-, hemb, -⟩, -⟩ := h
  exact hemb.injective

end General

section HalfSpace

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] {o o' : Orientation I M} {oW : Orientation (𝓡∂ m) W} {j : M → W}
  {b : Set W} {ε : ℤˣ}

/-- The definition gives the notion back. When `o'` is the boundary orientation, `o` has sign
`ε` on `b` exactly when it agrees with `o'`, for `ε = 1`, or with its reverse, for `ε = -1`,
at the points over `b`: nothing is asked away from `b`. -/
theorem hasSignOn_iff (h : o'.IsBoundary j oW) :
    o.HasSignOn j oW b ε ↔
      ∀ x, j x ∈ b → o.toFun x = if ε = 1 then o'.toFun x else (-o').toFun x := by
  refine ⟨?_, fun hx => ⟨o', h, hx⟩⟩
  rintro ⟨o'', h'', hx⟩ x hxb
  have he : o'' = o' := Orientation.ext fun y => h''.toFun_eq h y
  rw [hx x hxb, he]

/-- Positive on `b`: equal to the boundary orientation at the points over `b`. -/
theorem hasSignOn_one_iff (h : o'.IsBoundary j oW) :
    o.HasSignOn j oW b 1 ↔ ∀ x, j x ∈ b → o.toFun x = o'.toFun x := by
  rw [hasSignOn_iff h]
  simp only [if_pos]

/-- Negative on `b`: opposite to the boundary orientation at the points over `b`. -/
theorem hasSignOn_neg_one_iff (h : o'.IsBoundary j oW) :
    o.HasSignOn j oW b (-1) ↔ ∀ x, j x ∈ b → o.toFun x = -o'.toFun x := by
  rw [hasSignOn_iff h]
  have h1 : ¬ (-1 : ℤˣ) = 1 := by decide
  simp only [if_neg h1, neg_toFun]

/-- Example. Every orientation has both signs on a set that misses the boundary: there is
nothing to check. -/
theorem hasSignOn_of_disjoint (h : o'.IsBoundary j oW) (hb : Disjoint b (range j)) :
    o.HasSignOn j oW b ε :=
  (hasSignOn_iff h).2 fun x hx => absurd (mem_range_self x) (disjoint_left.1 hb hx)

/-- Property. An orientation is not both positive and negative on a set that meets the
boundary: its sign there is determined. -/
theorem HasSignOn.eq {ε' : ℤˣ} (h₁ : o.HasSignOn j oW b ε) (h₂ : o.HasSignOn j oW b ε') {x : M}
    (hx : j x ∈ b) : ε = ε' := by
  obtain ⟨o₁, ho₁, h₁⟩ := h₁
  have h₂' := (hasSignOn_iff ho₁).1 h₂ x hx
  have h₁' := h₁ x hx
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · rw [if_pos rfl] at h₁'
    rw [if_neg (by decide), neg_toFun, h₁'] at h₂'
    exact absurd h₂' (Module.Ray.ne_neg_self _)
  · rw [if_neg (by decide), neg_toFun] at h₁'
    rw [if_pos rfl, h₁'] at h₂'
    exact absurd h₂'.symm (Module.Ray.ne_neg_self _)
  · rfl

/-- Property. On a connected part of the boundary an orientation of the boundary is positive
or negative: the two cases are the only ones. -/
theorem hasSignOn_one_or_neg_one (h : o'.IsBoundary j oW) (hb : IsPreconnected b)
    (hsub : b ⊆ (𝓡∂ m).boundary W) : o.HasSignOn j oW b 1 ∨ o.HasSignOn j oW b (-1) := by
  obtain ⟨-, hemb, hrange, -⟩ := id h
  have himg : j '' (j ⁻¹' b) = b := image_preimage_eq_of_subset (hrange ▸ hsub)
  have hpre : IsPreconnected (j ⁻¹' b) :=
    (hemb.isInducing.isPreconnected_image).1 (by rw [himg]; exact hb)
  have hdis : Disjoint {x | o.toFun x = o'.toFun x} {x | o.toFun x = -o'.toFun x} := by
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Module.Ray.ne_neg_self _ h2
  rcases hpre.subset_or_subset (isOpen_setOf_eq o o') (isOpen_setOf_eq_neg o o') hdis
    (fun x _ => toFun_eq_or_eq_neg o o' x) with h1 | h1
  · exact Or.inl ((hasSignOn_one_iff h).2 fun x hx => h1 hx)
  · exact Or.inr ((hasSignOn_neg_one_iff h).2 fun x hx => h1 hx)

/-- Link with boundary edges. On a boundary edge, a connected component of the boundary with
the points of `P` removed (`Manifold.IsBoundaryArc`), an orientation of the boundary is positive
or negative. -/
theorem hasSignOn_one_or_neg_one_of_isBoundaryArc (h : o'.IsBoundary j oW) {P : Set W}
    (hb : IsBoundaryArc (𝓡∂ m) P b) : o.HasSignOn j oW b 1 ∨ o.HasSignOn j oW b (-1) := by
  obtain ⟨x, -, rfl⟩ := hb
  exact hasSignOn_one_or_neg_one h isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans sdiff_subset)

/-- Link with boundary edges. On a boundary edge, negative means not positive. -/
theorem hasSignOn_neg_one_iff_not_of_isBoundaryArc (h : o'.IsBoundary j oW) {P : Set W}
    (hb : IsBoundaryArc (𝓡∂ m) P b) : o.HasSignOn j oW b (-1) ↔ ¬ o.HasSignOn j oW b 1 := by
  refine ⟨fun h1 h2 => ?_, fun h1 =>
    (hasSignOn_one_or_neg_one_of_isBoundaryArc h hb).resolve_left h1⟩
  obtain ⟨w, hw, rfl⟩ := hb
  have hwb : w ∈ range j := by
    obtain ⟨-, -, hrange, -⟩ := h
    exact hrange ▸ hw.1
  obtain ⟨x, rfl⟩ := hwb
  exact absurd (h1.eq h2 (mem_connectedComponentIn hw)) (by decide)

end HalfSpace

section Examples

/-- Example. By `x ↦ (0, -x)` the standard orientation of the line is positive on every set of
points of the half-plane with its standard orientation: the outward vector `(-1, 0)` followed
by `(0, -1)` is a positive basis of the plane. -/
theorem hasSignOn_one_line_halfPlane (b : Set (EuclideanHalfSpace 2)) :
    (Orientation.euclidean 1).HasSignOn (HalfPlane.edge (-1)) HalfPlane.orientation b 1 :=
  (isBoundary_edge_of_neg (by norm_num)).hasSignOn_one b

/-- Non-example. By `x ↦ (0, -x)` the standard orientation of the line is not negative on a
set that contains a point of the edge of the half-plane. -/
theorem not_hasSignOn_neg_one_line_halfPlane (b : Set (EuclideanHalfSpace 2))
    (x : EuclideanSpace ℝ (Fin 1)) (hx : HalfPlane.edge (-1) x ∈ b) :
    ¬ (Orientation.euclidean 1).HasSignOn (HalfPlane.edge (-1)) HalfPlane.orientation b (-1) :=
  fun h => absurd ((hasSignOn_one_line_halfPlane b).eq h hx) (by decide)

/-- Example. By `x ↦ (0, -x)` the reversed orientation of the line is negative on every set of
points of the half-plane. -/
theorem hasSignOn_neg_one_neg_line_halfPlane (b : Set (EuclideanHalfSpace 2)) :
    (-Orientation.euclidean 1).HasSignOn (HalfPlane.edge (-1)) HalfPlane.orientation b (-1) :=
  (isBoundary_edge_of_neg (by norm_num)).hasSignOn_neg_one b

/-- The sign is local. By `x ↦ (0, -x)` the reversed orientation of the line is positive on a
set of points of the half-plane exactly when the set misses the edge. -/
theorem hasSignOn_one_neg_line_halfPlane_iff (b : Set (EuclideanHalfSpace 2)) :
    (-Orientation.euclidean 1).HasSignOn (HalfPlane.edge (-1)) HalfPlane.orientation b 1 ↔
      Disjoint b ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  have hbd := isBoundary_edge_of_neg (s := -1) (by norm_num)
  rw [← HalfPlane.range_edge_eq_boundary (s := -1) (by norm_num)]
  refine ⟨fun h => ?_, fun h => hasSignOn_of_disjoint hbd h⟩
  rw [disjoint_left]
  rintro _ hb ⟨x, rfl⟩
  exact absurd (h.eq (hasSignOn_neg_one_neg_line_halfPlane b) hb) (by decide)

/-- The convention. By `x ↦ (0, s x)` with `s > 0`, which runs along the edge in the other
direction, the standard orientation of the line is negative on every set of points of the
half-plane: an outward vector followed by `(0, s)` is a negative basis of the plane. -/
theorem hasSignOn_neg_one_line_halfPlane_of_pos {s : ℝ} (hs : 0 < s)
    (b : Set (EuclideanHalfSpace 2)) :
    (Orientation.euclidean 1).HasSignOn (HalfPlane.edge s) HalfPlane.orientation b (-1) := by
  have h := (isBoundary_neg_edge_of_pos hs).hasSignOn_neg_one b
  rwa [Orientation.neg_neg] at h

/-- Non-example. By the map `x ↦ (0, 0)`, which collapses the line to a point of the edge, no
orientation of the line has a sign on any set: the line is not identified with the boundary. -/
theorem not_hasSignOn_line_halfPlane_zero (o : Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)))
    (b : Set (EuclideanHalfSpace 2)) (ε : ℤˣ) :
    ¬ o.HasSignOn (HalfPlane.edge 0) HalfPlane.orientation b ε := fun h => by
  have h1 : HalfPlane.edge 0 0 = HalfPlane.edge 0 (EuclideanSpace.single 0 1) :=
    Subtype.ext (by rw [HalfPlane.coe_edge, HalfPlane.coe_edge]; ext i; fin_cases i <;>
      simp [HalfPlane.edgeLinear_apply_zero, HalfPlane.edgeLinear_apply_one])
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (h.injective h1)
  simp at h2

end Examples

end Orientation

end Manifold
