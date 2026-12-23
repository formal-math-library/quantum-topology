/-
Covering spaces of a glued space of ideal triangles glued from the translates of its triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.Topology.Covering.Quotient

/-!
# Coverings of a glued space of ideal triangles by translates of its triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of a family of ideal triangles and let `G`
be a group.  Take one copy `(g, f)` of every triangle `f` for every element `g` of `G`, and let
`side' : G × F → Fin 3 → E'` be a labelling of the sides of the copies.  When `side'` lies over
`side` (`Surface.IdealRealization.IsTranslateCover`), the glued space of `side'` projects to the
glued space of `side`; when moreover the left translations of the copies respect the gluing, the
group acts on the glued space of `side'`, and the projection is the quotient by this action: a
covering map whose group of deck transformations is `G`.

The universal cover of a triangulated surface is of this kind, the copies of a triangle being
its lifts; so are the infinite cyclic covers of
`Canon/Lemmas/Surface/IdealRealization/CyclicCover.lean`.

## Main definitions and statements

* `Surface.IdealRealization.IsTranslateCover side side'`: the labelling of the copies lies over
  the labelling `side`.
* `Surface.IdealRealization.IsTranslateCover.proj`: the projection.
* `Surface.IdealRealization.translateAction`: the action of the group by translation of the
  copies.
* `Surface.IdealRealization.IsTranslateCover.proj_eq_iff`: two points have the same projection
  exactly when a translation carries one to the other.
* `Surface.IdealRealization.IsTranslateCover.isQuotientCoveringMap`: the projection is the
  quotient covering map of the action of the group.
-/

open Topology

namespace Surface

namespace IdealRealization

variable {F E E' G : Type*} [Group G] {side : F → Fin 3 → E} {side' : G × F → Fin 3 → E'}

/-- The labelling `side'` of the sides of the copies `(g, f)` of the triangles `f`, one copy for
every element `g` of the group `G`, *lies over* the labelling `side` of the sides of the
triangles: two sides of copies with the same label are copies of two sides with the same label;
two different copies of one side have different labels; and when two different sides `k` of `f`
and `l` of `f'` have the same label, the side `k` of the copy `(1, f)` has the same label as the
side `l` of some copy of `f'`. -/
structure IsTranslateCover (side : F → Fin 3 → E) (side' : G × F → Fin 3 → E') : Prop where
  /-- Two sides of copies with the same label are copies of two sides with the same label. -/
  side_eq : ∀ (p q : G × F) (k l : Fin 3), side' p k = side' q l → side p.2 k = side q.2 l
  /-- Two different copies of one side have different labels. -/
  eq_of_side_eq : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h
  /-- A gluing of two sides lifts to a gluing of the first side in the copy of index `1`. -/
  exists_side_eq : ∀ (f f' : F) (k l : Fin 3), (f, k) ≠ (f', l) → side f k = side f' l →
    ∃ g : G, side' (1, f) k = side' (g, f') l

/-- The action of the group on the glued space of the copies, by left translation of the copies,
when translations respect the labels: the point of the copy `(h, f)` with given barycentric
coordinates goes to the point of the copy `(g * h, f)` with the same coordinates. -/
@[reducible]
def translateAction
    (hmul : ∀ (g : G) (p q : G × F) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l) :
    MulAction G (IdealRealization side') where
  smul g := lift (fun p x => mk side' (g * p.1, p.2) x) (by
    rintro ⟨⟨a, f⟩, x⟩ ⟨⟨b, f'⟩, y⟩ ⟨k, l, hne, hl, rest⟩
    refine Quot.sound ⟨k, l, fun e => hne ?_, hmul g _ _ k l hl, rest⟩
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨⟨mul_left_cancel e.1.1, e.1.2⟩, e.2⟩)
  one_smul a := by
    obtain ⟨p, x, rfl⟩ := exists_rep a
    change mk side' ((1 : G) * p.1, p.2) x = mk side' p x
    rw [one_mul]
  mul_smul g h a := by
    obtain ⟨p, x, rfl⟩ := exists_rep a
    change mk side' (g * h * p.1, p.2) x = mk side' (g * (h * p.1), p.2) x
    rw [mul_assoc]

namespace IsTranslateCover

/-- Two glued points of two copies lie over two glued points. -/
theorem sideGlued (h : IsTranslateCover side side') {p q : (_ : G × F) × idealTriangle}
    (hpq : SideGlued side' p q) :
    SideGlued side (⟨p.1.2, p.2⟩ : (_ : F) × idealTriangle) ⟨q.1.2, q.2⟩ := by
  obtain ⟨⟨a, f⟩, x⟩ := p
  obtain ⟨⟨b, f'⟩, y⟩ := q
  obtain ⟨k, l, hne, hl, rest⟩ := hpq
  refine ⟨k, l, fun e => hne ?_, h.side_eq _ _ k l hl, rest⟩
  simp only [Prod.mk.injEq] at e ⊢
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨⟨h.eq_of_side_eq a b f k hl, rfl⟩, rfl⟩

/-- In a labelling of the copies which lies over a labelling in which no edge is a side three
times, no edge is a side three times. -/
theorem sideLeTwo (h : IsTranslateCover side side') (hs : SideLeTwo side) : SideLeTwo side' := by
  rintro ⟨⟨a, f⟩, k⟩ ⟨⟨b, f'⟩, l⟩ ⟨⟨c, f''⟩, m⟩ h1 h2
  rcases hs (f, k) (f', l) (f'', m) (h.side_eq _ _ k l h1) (h.side_eq _ _ l m h2) with e | e | e
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inl (by rw [h.eq_of_side_eq a b f k h1])
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inl (by rw [h.eq_of_side_eq b c f' l h2]))
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr (Or.inr (by rw [h.eq_of_side_eq a c f k (h1.trans h2)]))

/-- The projection of the glued space of the copies: the point of the copy `(g, f)` with given
barycentric coordinates goes to the point of the triangle `f` with the same coordinates. -/
def proj (h : IsTranslateCover side side') : IdealRealization side' → IdealRealization side :=
  lift (fun p x => IdealRealization.mk side p.2 x) fun _ _ hpq => Quot.sound (h.sideGlued hpq)

@[simp] theorem proj_mk (h : IsTranslateCover side side') (p : G × F) (x : idealTriangle) :
    h.proj (IdealRealization.mk side' p x) = IdealRealization.mk side p.2 x :=
  rfl

/-- The projection of the glued space of the copies is continuous. -/
theorem continuous_proj (h : IsTranslateCover side side') : Continuous h.proj :=
  continuous_lift _ fun p => continuous_mk side p.2

/-- The projection of the glued space of the copies is onto. -/
theorem surjective_proj (h : IsTranslateCover side side') : Function.Surjective h.proj := by
  intro z
  obtain ⟨f, x, rfl⟩ := exists_rep z
  exact ⟨IdealRealization.mk side' (1, f) x, rfl⟩

variable [MulAction G (IdealRealization side')]

/-- The projection of the glued space of the copies is invariant under the translations. -/
theorem proj_smul (h : IsTranslateCover side side')
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (g : G) (a : IdealRealization side') : h.proj (g • a) = h.proj a := by
  obtain ⟨p, x, rfl⟩ := exists_rep a
  rw [hmk]
  rfl

/-- Two points of the glued space of the copies have the same projection exactly when a
translation carries one to the other. -/
theorem proj_eq_iff (h : IsTranslateCover side side')
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hs : SideLeTwo side) {a b : IdealRealization side'} :
    h.proj a = h.proj b ↔ ∃ g : G, g • b = a := by
  constructor
  · intro hab
    obtain ⟨⟨g, f⟩, x, rfl⟩ := exists_rep a
    obtain ⟨⟨g', f'⟩, y, rfl⟩ := exists_rep b
    rw [proj_mk, proj_mk] at hab
    rcases (mk_eq_mk_iff hs).1 hab with ⟨rfl, rfl⟩ | ⟨k, l, hne, hl, hx, hy, h1, h2⟩
    · exact ⟨g * g'⁻¹, by rw [hmk, inv_mul_cancel_right]⟩
    · obtain ⟨g₀, hg₀⟩ := h.exists_side_eq f f' k l hne hl
      have hglue : IdealRealization.mk side' ((1 : G), f) x =
          IdealRealization.mk side' (g₀, f') y := by
        refine Quot.sound ⟨k, l, fun e => hne ?_, hg₀, hx, hy, h1, h2⟩
        simp only [Prod.mk.injEq] at e ⊢
        exact ⟨e.1.2, e.2⟩
      refine ⟨g * g₀ * g'⁻¹, ?_⟩
      have h3 := congrArg (fun z => g • z) hglue
      simp only [hmk, mul_one] at h3
      rw [hmk, inv_mul_cancel_right]
      exact h3.symm
  · rintro ⟨g, rfl⟩
    exact h.proj_smul hmk g b

/-- The projection of the glued space of the copies is the quotient map of the action of the
group by translation of the copies, which moves a neighbourhood of every point off itself: it is
a covering map, and the group is its group of deck transformations. -/
theorem isQuotientCoveringMap (h : IsTranslateCover side side')
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hs : SideLeTwo side) : IsQuotientCoveringMap h.proj G where
  toIsQuotientMap := by
    have hι : Continuous
        fun p : (_ : F) × idealTriangle => IdealRealization.mk side' ((1 : G), p.1) p.2 :=
      continuous_sigma fun f => continuous_mk side' ((1 : G), f)
    exact IsQuotientMap.of_comp hι h.continuous_proj (isQuotientMap_mk (side := side))
  continuous_const_smul g := by
    have hg : (fun a : IdealRealization side' => g • a) =
        lift (fun p x => IdealRealization.mk side' (g * p.1, p.2) x) (fun p q hpq => by
          have e : g • IdealRealization.mk side' p.1 p.2 = g • IdealRealization.mk side' q.1 q.2 :=
            congrArg (fun z : IdealRealization side' => g • z) (Quot.sound hpq)
          rwa [hmk, hmk] at e) := by
      funext a
      obtain ⟨p, x, rfl⟩ := exists_rep a
      exact hmk g p x
    rw [hg]
    exact continuous_lift _ fun p => continuous_mk side' _
  apply_eq_iff_mem_orbit := by
    intro a b
    rw [h.proj_eq_iff hmk hs, MulAction.mem_orbit_iff]
  disjoint a := by
    have hs' := h.sideLeTwo hs
    obtain ⟨p, x, rfl⟩ := exists_rep a
    by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
    · refine ⟨faceNhd side' p, (isOpen_faceNhd hs' p).mem_nhds ⟨x, rfl, hpos⟩, ?_⟩
      rintro g ⟨-, ⟨b, ⟨y, rfl, -⟩, rfl⟩, hb⟩
      have hb' : IdealRealization.mk side' (g * p.1, p.2) y ∈ faceNhd side' p := by
        rw [← hmk]
        exact hb
      have h1 := congrArg Prod.fst (eq_of_mk_mem_faceNhd hs' hb')
      exact mul_eq_right.1 h1
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
      refine ⟨edgeNhd side' (side' p k),
        (isOpen_edgeNhd hs' _).mem_nhds ⟨p, x, k, rfl, nearSide_of_side x.2 hk, rfl⟩, ?_⟩
      rintro g ⟨-, ⟨b, ⟨q, y, j, rfl, hj, hq⟩, rfl⟩, hb⟩
      have hb' : IdealRealization.mk side' (g * q.1, q.2) y ∈ edgeNhd side' (side' p k) := by
        rw [← hmk]
        exact hb
      obtain ⟨j', hj', hq'⟩ := (mk_mem_edgeNhd_iff hs').1 hb'
      obtain rfl := hj'.unique hj
      exact mul_eq_right.1 (h.eq_of_side_eq (g * q.1) q.1 q.2 j' (hq'.trans hq.symm))

end IsTranslateCover

end IdealRealization

end Surface
