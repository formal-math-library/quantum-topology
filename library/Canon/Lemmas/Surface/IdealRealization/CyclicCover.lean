/-
Infinite cyclic covering spaces of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.Topology.Covering.Quotient

/-!
# Infinite cyclic covers of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles, and let
`c : F → Fin 3 → ℤ` attach an integer to every side.  Take one copy `(n, f)` of every triangle
`f` for every integer `n`, and label the side `k` of the copy `(n, f)` by `(n + c f k, side f k)`.
The glued space of this labelling projects to the glued space of `side`, the integers act on it
by shifting the copies, and the projection is the quotient by this action: a covering map.

For a surface cut along arcs into the triangles, with `c` the number of times a transverse curve
is crossed, this is the infinite cyclic covering space given by the intersection number with
this curve.

## Main definitions and statements

* `Surface.IdealRealization.cyclicSide side c`: the labelling of the copies.
* `Surface.IdealRealization.cyclicProj side c`: the projection.
* `Surface.IdealRealization.cyclicProj_eq_iff`: two points have the same projection exactly when
  a shift carries one to the other.
* `Surface.IdealRealization.isAddQuotientCoveringMap_cyclicProj`: the projection is the quotient
  covering map of the action of the integers.
-/

open Topology

namespace Surface

namespace IdealRealization

variable {F E : Type*} (side : F → Fin 3 → E) (c : F → Fin 3 → ℤ)

/-- The labelling of the sides of the copies `(n, f)` of the triangles: the side `k` of the copy
`(n, f)` carries the label `(n + c f k, side f k)`. -/
def cyclicSide : ℤ × F → Fin 3 → ℤ × E := fun p k => (p.1 + c p.2 k, side p.2 k)

variable {side}

/-- In the labelling of the copies no edge is a side three times. -/
theorem sideLeTwo_cyclicSide (hs : SideLeTwo side) : SideLeTwo (cyclicSide side c) := by
  rintro ⟨⟨n, f⟩, k⟩ ⟨⟨m, g⟩, l⟩ ⟨⟨r, h⟩, j⟩ h1 h2
  simp only [cyclicSide, Prod.mk.injEq] at h1 h2
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  rcases hs (f, k) (g, l) (h, j) b1 b2 with e | e | e
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inl (by rw [show n = m by omega])
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inl (by rw [show m = r by omega]))
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inr (by rw [show n = r by omega]))

variable (side)

/-- The projection of the cyclic cover: the point of the copy `(n, f)` with given barycentric
coordinates goes to the point of the triangle `f` with the same coordinates. -/
def cyclicProj : IdealRealization (cyclicSide side c) → IdealRealization side :=
  lift (fun p x => mk side p.2 x) (by
    rintro ⟨⟨n, f⟩, x⟩ ⟨⟨m, g⟩, y⟩ ⟨k, l, hne, hl, rest⟩
    simp only [cyclicSide, Prod.mk.injEq] at hl
    refine Quot.sound ⟨k, l, fun e => hne ?_, hl.2, rest⟩
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨by omega, rfl⟩, rfl⟩)

@[simp] theorem cyclicProj_mk (p : ℤ × F) (x : idealTriangle) :
    cyclicProj side c (mk (cyclicSide side c) p x) = mk side p.2 x :=
  rfl

/-- The projection of the cyclic cover on a point given by a vector of the plane of a copy. -/
theorem cyclicProj_mkOfPlane (p : ℤ × F) (x : Fin 3 → ℝ) :
    cyclicProj side c (mkOfPlane (cyclicSide side c) p x) = mkOfPlane side p.2 x := by
  unfold mkOfPlane
  split_ifs <;> rfl

/-- The projection of the cyclic cover is continuous. -/
theorem continuous_cyclicProj : Continuous (cyclicProj side c) :=
  continuous_lift _ fun p => continuous_mk side p.2

/-- The shift of the copies by an integer is compatible with the labelling. -/
theorem cyclicSide_shift (n : ℤ) (p : ℤ × F) (k : Fin 3) :
    cyclicSide side c (n + p.1, p.2) k =
      (n + (cyclicSide side c p k).1, (cyclicSide side c p k).2) :=
  Prod.ext (add_assoc _ _ _) rfl

/-- The integers act on the cyclic cover by shifting the copies of the triangles. -/
instance instAddActionCyclic : AddAction ℤ (IdealRealization (cyclicSide side c)) where
  vadd n := map (fun p : ℤ × F => (n + p.1, p.2))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2)
    (fun e : ℤ × E => (n + e.1, e.2)) (cyclicSide_shift side c n)
  zero_vadd a := by
    obtain ⟨p, x, rfl⟩ := exists_rep a
    change mk _ ((0 : ℤ) + p.1, p.2) x = mk _ p x
    rw [zero_add]
  add_vadd n m a := by
    obtain ⟨p, x, rfl⟩ := exists_rep a
    change mk _ (n + m + p.1, p.2) x = mk _ (n + (m + p.1), p.2) x
    rw [add_assoc]

@[simp] theorem vadd_mk (n : ℤ) (p : ℤ × F) (x : idealTriangle) :
    n +ᵥ mk (cyclicSide side c) p x = mk (cyclicSide side c) (n + p.1, p.2) x :=
  rfl

/-- The shifts of the cyclic cover are continuous. -/
instance instContinuousConstVAddCyclic :
    ContinuousConstVAdd ℤ (IdealRealization (cyclicSide side c)) :=
  ⟨fun n => continuous_map _ _ _ (cyclicSide_shift side c n)⟩

/-- The projection of the cyclic cover is invariant under the shifts. -/
theorem cyclicProj_vadd (n : ℤ) (a : IdealRealization (cyclicSide side c)) :
    cyclicProj side c (n +ᵥ a) = cyclicProj side c a := by
  obtain ⟨p, x, rfl⟩ := exists_rep a
  rfl

variable {side}

/-- Two points glued in the base are glued in the cyclic cover, in the copies whose indices
differ by the difference of the integers attached to the two sides. -/
theorem mk_cyclic_eq_of_glued {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : side f k = side g l) {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1))
    (h2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k) (n : ℤ) :
    mk (cyclicSide side c) (n, f) x = mk (cyclicSide side c) (n + c f k - c g l, g) y := by
  refine Quot.sound ⟨k, l, fun e => hne ?_, ?_, hx, hy, h1, h2⟩
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1.2, e.2⟩
  · exact Prod.ext (by simp [cyclicSide]) hs

/-- Two points of two different sides that are the same point of the base give the same point
of the cyclic cover, in the copies whose indices differ by the difference of the integers
attached to the two sides.  The side opposite to the vertex `j` is the side `j + 1`. -/
theorem mk_cyclic_eq_of_mk_eq (hs : SideLeTwo side) {f g : F} {j j' : Fin 3}
    (hne : (f, j) ≠ (g, j')) {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) j = 0)
    (hy : (y : Fin 3 → ℝ) j' = 0) (h : mk side f x = mk side g y) (n : ℤ) :
    mk (cyclicSide side c) (n, f) x =
      mk (cyclicSide side c) (n + c f (j + 1) - c g (j' + 1), g) y := by
  have hj : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  have hx' : (x : Fin 3 → ℝ) (j + 1 + 2) = 0 := by rw [hj]; exact hx
  have hy' : (y : Fin 3 → ℝ) (j' + 1 + 2) = 0 := by rw [hj]; exact hy
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k, l, hkl, hl, hxk, hyl, h1, h2⟩
  · have e : j + 1 = j' + 1 := side_unique x.2 hx' hy'
    exact absurd (by rw [add_right_cancel e]) hne
  · obtain rfl : k = j + 1 := side_unique x.2 hxk hx'
    obtain rfl : l = j' + 1 := side_unique y.2 hyl hy'
    exact mk_cyclic_eq_of_glued c hkl hl hxk hyl h1 h2 n

/-- Two points of the cyclic cover have the same projection exactly when a shift carries one to
the other. -/
theorem cyclicProj_eq_iff (hs : SideLeTwo side) {a b : IdealRealization (cyclicSide side c)} :
    cyclicProj side c a = cyclicProj side c b ↔ ∃ n : ℤ, n +ᵥ b = a := by
  constructor
  · intro h
    obtain ⟨⟨n, f⟩, x, rfl⟩ := exists_rep a
    obtain ⟨⟨m, g⟩, y, rfl⟩ := exists_rep b
    rw [cyclicProj_mk, cyclicProj_mk] at h
    rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k, l, hne, hl, hx, hy, h1, h2⟩
    · exact ⟨n - m, by rw [vadd_mk, sub_add_cancel]⟩
    · refine ⟨n + c f k - c g l - m, ?_⟩
      rw [vadd_mk, sub_add_cancel]
      exact (mk_cyclic_eq_of_glued c hne hl hx hy h1 h2 n).symm
  · rintro ⟨n, rfl⟩
    exact cyclicProj_vadd side c n b

/-- The projection of the cyclic cover is the quotient map of the action of the integers by
shifts, which moves a neighbourhood of every point off itself: it is a covering map. -/
theorem isAddQuotientCoveringMap_cyclicProj (hs : SideLeTwo side) :
    IsAddQuotientCoveringMap (cyclicProj side c) ℤ where
  toIsQuotientMap := by
    have hι : Continuous fun p : (_ : F) × idealTriangle =>
        mk (cyclicSide side c) ((0 : ℤ), p.1) p.2 :=
      continuous_sigma fun f => continuous_mk (cyclicSide side c) ((0 : ℤ), f)
    exact IsQuotientMap.of_comp hι (continuous_cyclicProj side c) (isQuotientMap_mk (side := side))
  continuous_const_vadd := (instContinuousConstVAddCyclic side c).continuous_const_vadd
  apply_eq_iff_mem_orbit := by
    intro a b
    rw [cyclicProj_eq_iff c hs, AddAction.mem_orbit_iff]
  disjoint a := by
    have hs' := sideLeTwo_cyclicSide c hs
    obtain ⟨p, x, rfl⟩ := exists_rep a
    by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
    · refine ⟨faceNhd (cyclicSide side c) p, (isOpen_faceNhd hs' p).mem_nhds ⟨x, rfl, hpos⟩, ?_⟩
      rintro n ⟨-, ⟨b, ⟨y, rfl, -⟩, rfl⟩, hb⟩
      have h := eq_of_mk_mem_faceNhd hs' (show mk _ (n + p.1, p.2) y ∈ _ from hb)
      have h1 := congrArg Prod.fst h
      simp only at h1
      omega
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
      refine ⟨edgeNhd (cyclicSide side c) (cyclicSide side c p k),
        (isOpen_edgeNhd hs' _).mem_nhds ⟨p, x, k, rfl, nearSide_of_side x.2 hk, rfl⟩, ?_⟩
      rintro n ⟨-, ⟨b, ⟨q, y, j, rfl, hj, hq⟩, rfl⟩, hb⟩
      obtain ⟨j', hj', hq'⟩ := (mk_mem_edgeNhd_iff hs').1
        (show mk _ (n + q.1, q.2) y ∈ _ from hb)
      obtain rfl := hj'.unique hj
      have h1 := congrArg Prod.fst (hq'.trans hq.symm)
      simp only [cyclicSide] at h1
      omega

end IdealRealization

end Surface
