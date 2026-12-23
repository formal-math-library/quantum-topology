/-
Regular covering spaces of a glued space of ideal triangles, given by a group and a cocycle.
-/
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.Topology.Covering.Quotient

/-!
# Covers of a glued space of ideal triangles with a group of covering transformations

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles, let `G` be
a group and let `c : F → Fin 3 → G` attach an element of `G` to every side.  Take one copy
`(g, f)` of every triangle `f` for every element `g` of the group, and label the side `k` of the
copy `(g, f)` by `(g * c f k, side f k)`.  So the side `k` of the copy `(g, f)` is glued to the
side `l` of the copy `(g', f')` exactly when the two sides are glued in the base and
`g' = g * c f k * (c f' l)⁻¹`.  The glued space of this labelling projects to the glued space of
`side`, the group acts on it by left multiplication on the copies, and the projection is the
quotient by this action: a covering map, whose covering transformations exchange the points of
every fibre.

For the integers this is the infinite cyclic cover of
`Canon.Lemmas.Surface.IdealRealization.CyclicCover`.

## Main definitions and statements

* `Surface.IdealRealization.groupSide side c`: the labelling of the copies.
* `Surface.IdealRealization.groupProj side c`: the projection.
* `Surface.IdealRealization.groupProj_eq_iff`: two points have the same projection exactly when
  an element of the group carries one to the other.
* `Surface.IdealRealization.isQuotientCoveringMap_groupProj`: the projection is the quotient
  covering map of the action of the group.
-/

open Topology

namespace Surface

namespace IdealRealization

variable {F E G : Type*} [Group G] (side : F → Fin 3 → E) (c : F → Fin 3 → G)

/-- The labelling of the sides of the copies `(g, f)` of the triangles: the side `k` of the copy
`(g, f)` carries the label `(g * c f k, side f k)`. -/
def groupSide : G × F → Fin 3 → G × E := fun p k => (p.1 * c p.2 k, side p.2 k)

variable {side}

/-- In the labelling of the copies no edge is a side three times. -/
theorem sideLeTwo_groupSide (hs : SideLeTwo side) : SideLeTwo (groupSide side c) := by
  rintro ⟨⟨n, f⟩, k⟩ ⟨⟨m, g⟩, l⟩ ⟨⟨r, h⟩, j⟩ h1 h2
  simp only [groupSide, Prod.mk.injEq] at h1 h2
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  rcases hs (f, k) (g, l) (h, j) b1 b2 with e | e | e
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inl (by rw [mul_right_cancel a1])
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inl (by rw [mul_right_cancel a2]))
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inr (by rw [mul_right_cancel (a1.trans a2)]))

variable (side)

/-- The projection of the cover: the point of the copy `(g, f)` with given barycentric
coordinates goes to the point of the triangle `f` with the same coordinates. -/
def groupProj : IdealRealization (groupSide side c) → IdealRealization side :=
  lift (fun p x => mk side p.2 x) (by
    rintro ⟨⟨n, f⟩, x⟩ ⟨⟨m, g⟩, y⟩ ⟨k, l, hne, hl, rest⟩
    simp only [groupSide, Prod.mk.injEq] at hl
    refine Quot.sound ⟨k, l, fun e => hne ?_, hl.2, rest⟩
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨mul_right_cancel hl.1, rfl⟩, rfl⟩)

/-- The projection of the cover on the copy `(g, f)` of a triangle. -/
@[simp] theorem groupProj_mk (p : G × F) (x : idealTriangle) :
    groupProj side c (mk (groupSide side c) p x) = mk side p.2 x :=
  rfl

/-- The projection of the cover is continuous. -/
theorem continuous_groupProj : Continuous (groupProj side c) :=
  continuous_lift _ fun p => continuous_mk side p.2

/-- The left multiplication of the copies by an element of the group is compatible with the
labelling. -/
theorem groupSide_mul (h : G) (p : G × F) (k : Fin 3) :
    groupSide side c (h * p.1, p.2) k =
      (h * (groupSide side c p k).1, (groupSide side c p k).2) :=
  Prod.ext (mul_assoc _ _ _) rfl

/-- The group acts on the cover by left multiplication on the copies of the triangles. -/
instance instMulActionGroupCover : MulAction G (IdealRealization (groupSide side c)) where
  smul h := map (fun p : G × F => (h * p.1, p.2))
    (fun p q e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (mul_left_cancel e.1) e.2)
    (fun e : G × E => (h * e.1, e.2)) (groupSide_mul side c h)
  one_smul a := by
    obtain ⟨p, x, rfl⟩ := exists_rep a
    change mk _ ((1 : G) * p.1, p.2) x = mk _ p x
    rw [one_mul]
  mul_smul n m a := by
    obtain ⟨p, x, rfl⟩ := exists_rep a
    change mk _ (n * m * p.1, p.2) x = mk _ (n * (m * p.1), p.2) x
    rw [mul_assoc]

/-- A covering transformation `h` sends the copy `(g, f)` of a triangle to the copy `(h * g, f)`,
with the same barycentric coordinates. -/
@[simp] theorem smul_mk (h : G) (p : G × F) (x : idealTriangle) :
    h • mk (groupSide side c) p x = mk (groupSide side c) (h * p.1, p.2) x :=
  rfl

/-- The covering transformations are continuous. -/
instance instContinuousConstSMulGroupCover :
    ContinuousConstSMul G (IdealRealization (groupSide side c)) :=
  ⟨fun h => continuous_map _ _ _ (groupSide_mul side c h)⟩

/-- The projection of the cover is invariant under the action of the group. -/
theorem groupProj_smul (h : G) (a : IdealRealization (groupSide side c)) :
    groupProj side c (h • a) = groupProj side c a := by
  obtain ⟨p, x, rfl⟩ := exists_rep a
  rfl

variable {side}

/-- Two points glued in the base are glued in the cover, in the copies whose indices differ by
the quotient of the elements attached to the two sides. -/
theorem mk_group_eq_of_glued {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : side f k = side g l) {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1))
    (h2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k) (n : G) :
    mk (groupSide side c) (n, f) x = mk (groupSide side c) (n * c f k * (c g l)⁻¹, g) y := by
  refine Quot.sound ⟨k, l, fun e => hne ?_, ?_, hx, hy, h1, h2⟩
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1.2, e.2⟩
  · exact Prod.ext (by simp [groupSide]) hs

/-- Two points of the cover have the same projection exactly when an element of the group
carries one to the other. -/
theorem groupProj_eq_iff (hs : SideLeTwo side) {a b : IdealRealization (groupSide side c)} :
    groupProj side c a = groupProj side c b ↔ ∃ h : G, h • b = a := by
  constructor
  · intro h
    obtain ⟨⟨n, f⟩, x, rfl⟩ := exists_rep a
    obtain ⟨⟨m, g⟩, y, rfl⟩ := exists_rep b
    rw [groupProj_mk, groupProj_mk] at h
    rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k, l, hne, hl, hx, hy, h1, h2⟩
    · exact ⟨n * m⁻¹, by rw [smul_mk, inv_mul_cancel_right]⟩
    · refine ⟨n * c f k * (c g l)⁻¹ * m⁻¹, ?_⟩
      rw [smul_mk, inv_mul_cancel_right]
      exact (mk_group_eq_of_glued c hne hl hx hy h1 h2 n).symm
  · rintro ⟨n, rfl⟩
    exact groupProj_smul side c n b

/-- The projection of the cover is the quotient map of the action of the group, which moves a
neighbourhood of every point off itself: it is a covering map. -/
theorem isQuotientCoveringMap_groupProj (hs : SideLeTwo side) :
    IsQuotientCoveringMap (groupProj side c) G where
  toIsQuotientMap := by
    have hι : Continuous fun p : (_ : F) × idealTriangle =>
        mk (groupSide side c) ((1 : G), p.1) p.2 :=
      continuous_sigma fun f => continuous_mk (groupSide side c) ((1 : G), f)
    exact IsQuotientMap.of_comp hι (continuous_groupProj side c) (isQuotientMap_mk (side := side))
  continuous_const_smul := (instContinuousConstSMulGroupCover side c).continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro a b
    rw [groupProj_eq_iff c hs, MulAction.mem_orbit_iff]
  disjoint a := by
    have hs' := sideLeTwo_groupSide c hs
    obtain ⟨p, x, rfl⟩ := exists_rep a
    by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
    · refine ⟨faceNhd (groupSide side c) p, (isOpen_faceNhd hs' p).mem_nhds ⟨x, rfl, hpos⟩, ?_⟩
      rintro n ⟨-, ⟨b, ⟨y, rfl, -⟩, rfl⟩, hb⟩
      have h := eq_of_mk_mem_faceNhd hs' (show mk _ (n * p.1, p.2) y ∈ _ from hb)
      have h1 := congrArg Prod.fst h
      simpa using h1
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
      refine ⟨edgeNhd (groupSide side c) (groupSide side c p k),
        (isOpen_edgeNhd hs' _).mem_nhds ⟨p, x, k, rfl, nearSide_of_side x.2 hk, rfl⟩, ?_⟩
      rintro n ⟨-, ⟨b, ⟨q, y, j, rfl, hj, hq⟩, rfl⟩, hb⟩
      obtain ⟨j', hj', hq'⟩ := (mk_mem_edgeNhd_iff hs').1
        (show mk _ (n * q.1, q.2) y ∈ _ from hb)
      obtain rfl := hj'.unique hj
      have h1 := congrArg Prod.fst (hq'.trans hq.symm)
      simp only [groupSide] at h1
      rw [mul_assoc] at h1
      exact mul_eq_right.1 h1

/-- The projection of the cover is a covering map. -/
theorem isCoveringMap_groupProj (hs : SideLeTwo side) : IsCoveringMap (groupProj side c) :=
  (isQuotientCoveringMap_groupProj c hs).isCoveringMap

end IdealRealization

end Surface
