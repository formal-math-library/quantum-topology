/-
The chart of a glued space of ideal triangles around its cusps: definition, injectivity, image.
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.CuspCycle
import Canon.Lemmas.Surface.IdealRealization.CuspModel
import Canon.Surface.IdealTriangulation.Vertex

/-!
# The chart around the cusps of a glued space of ideal triangles

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
every label is carried by exactly two sides, so that the glued space
`Surface.IdealRealization side` has no boundary.  Its corners are permuted by the map that sends
a corner to the next corner around its vertex (`Surface.IdealRealization.cornerPerm`), and the
cycles of this permutation are the cusps of the glued space.  In the flat structure in which
every triangle is equilateral, a cusp with `m` corners is the apex of a cone of angle `m π / 3`.

This file defines a map `Surface.IdealRealization.cuspMapC` from the glued space to the complex
plane which, on the neighbourhood `Surface.IdealRealization.cuspDomain` of the cusps, opens every
such cone up to a disc of radius `1 / 4` around a centre `Surface.cuspCentre n`, one centre for
each cusp.  It is injective on this neighbourhood, and its image is the union of the discs without
their centres.

## Main definitions

* `Surface.IdealRealization.cornerPerm hs hb`: the permutation of the corners.
* `Surface.IdealRealization.cuspRadius side`: the distance to the nearest vertex in the
  equilateral picture, a continuous function on the glued space.
* `Surface.IdealRealization.cuspDomain side`: the points at distance less than `1 / 4` from a
  vertex.
* `Surface.IdealRealization.cuspMapC hs hb`: the chart around the cusps.

## Main statements

* `Surface.IdealRealization.isCompact_le_cuspRadius`: the points at distance at least `ε` from
  the vertices form a compact set.
* `Surface.IdealRealization.exists_norm_cuspMapC_sub`, `norm_cuspMapC_sub_eq`: a point of the
  domain goes to a point at distance `cuspRadius` from one centre, and far from the others.
* `Surface.IdealRealization.injOn_cuspMapC`: the chart is injective on its domain.
* `Surface.IdealRealization.exists_cuspMapC_eq`: every point at distance less than `1 / 4` from a
  centre, other than the centre, is in the image of the domain.
-/

open Complex Function Topology

noncomputable section

namespace Surface

/-! ### The distance to the nearest vertex -/

/-- The smallest of the moduli of the three corner coordinates of a point of the triangle: its
distance to the nearest vertex in the equilateral picture. -/
def cuspRadiusFun (x : Fin 3 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin 3 => ‖cornerCoord i x‖

/-- The distance to the nearest vertex is less than `r` if and only if some corner coordinate has
modulus less than `r`. -/
theorem cuspRadiusFun_lt_iff {x : Fin 3 → ℝ} {r : ℝ} :
    cuspRadiusFun x < r ↔ ∃ i, ‖cornerCoord i x‖ < r := by
  simp [cuspRadiusFun, Finset.inf'_lt_iff]

/-- The distance to the nearest vertex is at least `r` if and only if every corner coordinate has
modulus at least `r`. -/
theorem le_cuspRadiusFun_iff {x : Fin 3 → ℝ} {r : ℝ} :
    r ≤ cuspRadiusFun x ↔ ∀ i, r ≤ ‖cornerCoord i x‖ := by
  simp [cuspRadiusFun, Finset.le_inf'_iff]

/-- The distance to the nearest vertex is at most the modulus of each corner coordinate. -/
theorem cuspRadiusFun_le (x : Fin 3 → ℝ) (i : Fin 3) : cuspRadiusFun x ≤ ‖cornerCoord i x‖ :=
  le_cuspRadiusFun_iff.1 le_rfl i

/-- The distance to the nearest vertex depends continuously on the point. -/
theorem continuous_cuspRadiusFun : Continuous cuspRadiusFun :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => (continuous_cornerCoord i).norm

/-- A point of the ideal triangle whose corner coordinate at `i` is small is nearer to the
vertex `i` than to the two other vertices. -/
theorem cuspRadiusFun_eq {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {i : Fin 3}
    (h : ‖cornerCoord i x‖ < 1 / 4) : cuspRadiusFun x = ‖cornerCoord i x‖ := by
  refine le_antisymm (cuspRadiusFun_le x i) (le_cuspRadiusFun_iff.2 fun j => ?_)
  by_cases hj : j = i
  · rw [hj]
  · have := lt_norm_cornerCoord_of_lt hx i (lt_of_norm_cornerCoord_lt hx i h) hj
    linarith

/-- The distance to the nearest vertex is positive on the ideal triangle. -/
theorem cuspRadiusFun_pos {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : 0 < cuspRadiusFun x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i : Fin 3 => ‖cornerCoord i x‖
  rw [cuspRadiusFun, hi]
  exact norm_pos_iff.2 (cornerCoord_ne_zero hx i)

open Classical in
/-- The vertex of the triangle nearest to the point `x`: the index `i` with `1 / 2 < x i` if
there is one, and `0` otherwise. -/
def cornerOf (x : Fin 3 → ℝ) : Fin 3 :=
  if h : ∃ i, 1 / 2 < x i then h.choose else 0

/-- The vertex nearest to a point `x` of the ideal triangle is the vertex `i` as soon as `1 / 2 < x
i`. -/
theorem cornerOf_eq {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {i : Fin 3} (h : 1 / 2 < x i) :
    cornerOf x = i := by
  have hex : ∃ i, 1 / 2 < x i := ⟨i, h⟩
  unfold cornerOf
  rw [dif_pos hex]
  exact eq_of_half_lt hx _ hex.choose_spec h

/-- The centre of the disc of the plane onto which the neighbourhood of the `n`-th cusp is
mapped. -/
def cuspCentre (n : ℕ) : ℂ := ⟨1, 3 * n⟩

/-- The centre of the disc of the `n`-th cusp has real part `1`. -/
@[simp] theorem cuspCentre_re (n : ℕ) : (cuspCentre n).re = 1 := rfl

/-- The centre of the disc of the `n`-th cusp has imaginary part `3 * n`. -/
@[simp] theorem cuspCentre_im (n : ℕ) : (cuspCentre n).im = 3 * n := rfl

/-- Two different centres are at distance at least `3`. -/
theorem three_le_norm_cuspCentre_sub {n n' : ℕ} (h : n ≠ n') :
    3 ≤ ‖cuspCentre n - cuspCentre n'‖ := by
  have h1 : (3 : ℝ) ≤ |(cuspCentre n - cuspCentre n').im| := by
    rw [sub_im, cuspCentre_im, cuspCentre_im, ← mul_sub, abs_mul]
    have h2 : (1 : ℝ) ≤ |(n : ℝ) - n'| := by
      have h3 : (n : ℤ) - n' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
      have h4 : (1 : ℤ) ≤ |(n : ℤ) - n'| := Int.one_le_abs h3
      have h5 : ((|(n : ℤ) - n'| : ℤ) : ℝ) = |(n : ℝ) - n'| := by push_cast; rfl
      rw [← h5]
      exact_mod_cast h4
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact h1.trans (abs_im_le_norm _)

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The permutation of the corners -/

/-- When no side is a boundary side, the partner of the partner of a side is that side. -/
theorem partner_partner (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k) (f : F)
    (k : Fin 3) : partner side (partner side f k).1 (partner side f k).2 = (f, k) := by
  obtain ⟨h1, h2⟩ := partner_spec (hb f k)
  exact (eq_partner hs (g := f) (j := k) (Ne.symm h1) h2.symm).symm

/-- The permutation of the corners of a family of triangles glued without boundary that sends
the corner at the vertex `i` of the face `f` to the next corner around that vertex: the corner
across the side `i + 2` of `f`, which is the corner at the first vertex of the partner side. -/
def cornerPerm (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k) :
    Equiv.Perm (F × Fin 3) where
  toFun c := partner side c.1 (c.2 + 2)
  invFun c := ((partner side c.1 c.2).1, (partner side c.1 c.2).2 + 1)
  left_inv c := by
    change ((partner side (partner side c.1 (c.2 + 2)).1 (partner side c.1 (c.2 + 2)).2).1,
      (partner side (partner side c.1 (c.2 + 2)).1 (partner side c.1 (c.2 + 2)).2).2 + 1) = c
    rw [partner_partner hs hb]
    exact Prod.ext rfl (add_two_add_one c.2)
  right_inv c := by
    change partner side (partner side c.1 c.2).1 ((partner side c.1 c.2).2 + 1 + 2) = c
    rw [add_one_add_two, partner_partner hs hb]

/-- The next corner around a vertex after the corner `c` is the partner of the side `c.2 + 2` of the
face `c.1`. -/
theorem cornerPerm_apply (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (c : F × Fin 3) : cornerPerm hs hb c = partner side c.1 (c.2 + 2) :=
  rfl

/-- The corner across a side: if the side `k` of `f` and the side `l` of `g` are the two sides of
an edge, the corner at the vertex `l` of `g` follows the corner at the vertex `k + 1` of `f`. -/
theorem cornerPerm_of_side_eq (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    {f g : F} {k l : Fin 3} (hne : (g, l) ≠ (f, k)) (he : side g l = side f k) :
    cornerPerm hs hb (f, k + 1) = (g, l) := by
  rw [cornerPerm_apply]
  change partner side f (k + 1 + 2) = (g, l)
  rw [add_one_add_two]
  exact (eq_partner hs hne he).symm

/-- The relation between corners that defines the vertices of a triangulation is the graph of
the permutation of the corners. -/
theorem cornerGlued_iff (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    (p q : F × Fin 3) : CornerGlued side p q ↔ cornerPerm hs hb q = p := by
  rw [cornerPerm_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact (eq_partner hs (g := p.1) (j := p.2) h1 h2).symm
  · intro h
    obtain ⟨h1, h2⟩ := partner_spec (hb q.1 (q.2 + 2))
    rw [h] at h1 h2
    exact ⟨h1, h2⟩

/-! ### The distance to the nearest vertex on the glued space -/

/-- Two glued points are at the same distance from the nearest vertex. -/
theorem cuspRadiusFun_le_of_sideGlued {p q : (_ : F) × idealTriangle} (h : SideGlued side p q) :
    cuspRadiusFun (q.2 : Fin 3 → ℝ) ≤ cuspRadiusFun (p.2 : Fin 3 → ℝ) := by
  obtain ⟨k, l, -, -, hp, hq, h1, h2⟩ := h
  refine le_cuspRadiusFun_iff.2 fun i => ?_
  have key : ∀ (a b : Fin 3), ‖cornerCoord a (q.2 : Fin 3 → ℝ)‖ ^ 2 =
      ‖cornerCoord b (p.2 : Fin 3 → ℝ)‖ ^ 2 →
      cuspRadiusFun (q.2 : Fin 3 → ℝ) ≤ ‖cornerCoord b (p.2 : Fin 3 → ℝ)‖ := by
    intro a b hab
    rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hab]
    exact cuspRadiusFun_le _ a
  rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
  · refine key (l + 1) i ?_
    rw [sq_norm_cornerCoord, sq_norm_cornerCoord, add_one_add_one, add_one_add_two, hq, hp, h1]
    ring
  · refine key l (k + 1) ?_
    rw [sq_norm_cornerCoord, sq_norm_cornerCoord, add_one_add_one, add_one_add_two, hq, hp, h2]
    ring
  · refine key (l + 2) (k + 2) ?_
    rw [sq_norm_cornerCoord, sq_norm_cornerCoord, add_two_add_one l, add_two_add_two l,
      add_two_add_one k, add_two_add_two k, h1, h2]
    ring

/-- The distance to the nearest vertex in the equilateral picture, as a function on the glued
space. -/
def cuspRadius (side : F → Fin 3 → E) : IdealRealization side → ℝ :=
  lift (fun _ x => cuspRadiusFun (x : Fin 3 → ℝ)) fun _ _ h =>
    le_antisymm (cuspRadiusFun_le_of_sideGlued h.symm) (cuspRadiusFun_le_of_sideGlued h)

/-- On the class of a point `x` of a triangle, the distance to the nearest vertex is that of `x` in
the triangle. -/
@[simp] theorem cuspRadius_mk (f : F) (x : idealTriangle) :
    cuspRadius side (mk side f x) = cuspRadiusFun (x : Fin 3 → ℝ) :=
  rfl

/-- The distance to the nearest vertex is continuous on the glued space. -/
theorem continuous_cuspRadius : Continuous (cuspRadius side) :=
  continuous_lift _ fun _ => continuous_cuspRadiusFun.comp continuous_subtype_val

/-- The distance to the nearest vertex is positive. -/
theorem cuspRadius_pos (z : IdealRealization side) : 0 < cuspRadius side z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  exact cuspRadiusFun_pos x.2

/-- The points of the glued space at distance at least `ε > 0` from the vertices form a compact
set. -/
theorem isCompact_le_cuspRadius [Finite F] {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z : IdealRealization side | ε ≤ cuspRadius side z} := by
  have hK : IsCompact {x : idealTriangle | ε ≤ cuspRadiusFun (x : Fin 3 → ℝ)} := by
    refine (isCompact_truncated hε).of_isClosed_subset
      (isClosed_le continuous_const (continuous_cuspRadiusFun.comp continuous_subtype_val))
      fun x hx i => ?_
    have h1 : ε ≤ ‖cornerCoord i (x : Fin 3 → ℝ)‖ := le_cuspRadiusFun_iff.1 hx i
    have h2 := norm_cornerCoord_le x.2 i
    linarith
  have e : {z : IdealRealization side | ε ≤ cuspRadius side z} =
      ⋃ f : F, mk side f '' {x : idealTriangle | ε ≤ cuspRadiusFun (x : Fin 3 → ℝ)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨f, x, rfl⟩ := exists_rep z
      exact ⟨f, x, hz, rfl⟩
    · rintro ⟨f, x, hx, rfl⟩
      exact hx
  rw [e]
  exact isCompact_iUnion fun f => hK.image (continuous_mk side f)

/-- The neighbourhood of the cusps on which the chart around the cusps is defined: the points at
distance less than `1 / 4` from a vertex. -/
def cuspDomain (side : F → Fin 3 → E) : Set (IdealRealization side) :=
  {z | cuspRadius side z < 1 / 4}

/-- The neighbourhood of the cusps on which the chart around the cusps is defined is open. -/
theorem isOpen_cuspDomain : IsOpen (cuspDomain side) :=
  isOpen_lt continuous_cuspRadius continuous_const

/-- The class of a point `x` of a triangle lies in the domain of the chart around the cusps if and
only if some corner coordinate of `x` has modulus less than `1 / 4`. -/
theorem mk_mem_cuspDomain_iff {f : F} {x : idealTriangle} :
    mk side f x ∈ cuspDomain side ↔ ∃ i, ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4 :=
  cuspRadiusFun_lt_iff

/-! ### The chart around the cusps -/

section Chart

variable [Finite F] [Nonempty F] (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)

/-- The chart around the cusps, read on the triangle `f`: near the vertex `i` the corner
coordinate is carried by the model chart of the cusp of the corner `(f, i)`, into the disc around
the centre of that cusp; away from the vertices the value is one of the centres. -/
def cuspFun (f : F) (x : idealTriangle) : ℂ :=
  if cuspRadiusFun (x : Fin 3 → ℝ) < 1 / 4 then
    cuspCentre (CuspCycle.label (cornerPerm hs hb) (f, cornerOf x)) +
      cuspModel (CuspCycle.per (cornerPerm hs hb) (f, cornerOf x))
        (CuspCycle.idx (cornerPerm hs hb) (f, cornerOf x)) (cornerCoord (cornerOf x) x)
  else cuspCentre (CuspCycle.label (cornerPerm hs hb) (Classical.arbitrary F, 0))

/-- The chart around the cusps at a point near the vertex `i` of the triangle `f`. -/
theorem cuspFun_of_norm_lt {f : F} {x : idealTriangle} {i : Fin 3}
    (h : ‖cornerCoord i (x : Fin 3 → ℝ)‖ < 1 / 4) :
    cuspFun hs hb f x = cuspCentre (CuspCycle.label (cornerPerm hs hb) (f, i)) +
      cuspModel (CuspCycle.per (cornerPerm hs hb) (f, i))
        (CuspCycle.idx (cornerPerm hs hb) (f, i)) (cornerCoord i x) := by
  have h1 : cuspRadiusFun (x : Fin 3 → ℝ) < 1 / 4 := cuspRadiusFun_lt_iff.2 ⟨i, h⟩
  have h2 : cornerOf (x : Fin 3 → ℝ) = i := cornerOf_eq x.2 (lt_of_norm_cornerCoord_lt x.2 i h)
  unfold cuspFun
  rw [if_pos h1, h2]

omit [Nonempty F] in
/-- Passing to the next corner around a cusp: if `c'` follows `c`, the model chart of the cusp on
the corner `c` at `cornerUnit * u` is the model chart on the corner `c'` at `u`. -/
theorem cuspModel_cornerPerm {c c' : F × Fin 3} (h : cornerPerm hs hb c = c') {u : ℂ}
    (hu : 0 < u.re) :
    cuspCentre (CuspCycle.label (cornerPerm hs hb) c) +
        cuspModel (CuspCycle.per (cornerPerm hs hb) c) (CuspCycle.idx (cornerPerm hs hb) c)
          (cornerUnit * u) =
      cuspCentre (CuspCycle.label (cornerPerm hs hb) c') +
        cuspModel (CuspCycle.per (cornerPerm hs hb) c') (CuspCycle.idx (cornerPerm hs hb) c')
          u := by
  subst h
  rw [CuspCycle.label_apply, CuspCycle.per_apply, cuspModel_cornerUnit_mul _ _ hu]
  congr 1
  exact (cuspModel_eq_of_modEq (CuspCycle.per_pos _ c)
    (CuspCycle.idx_apply_modEq (cornerPerm hs hb) c) u).symm

/-- The chart around the cusps takes the same value at two glued points, the first of which is
near the first vertex of its side. -/
theorem cuspFun_eq_of_glued {f g : F} {k l : Fin 3} {x y : idealTriangle}
    (hne : (f, k) ≠ (g, l)) (he : side f k = side g l) (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1))
    (hr : ‖cornerCoord k (x : Fin 3 → ℝ)‖ < 1 / 4) :
    cuspFun hs hb f x = cuspFun hs hb g y := by
  have hxk : cornerCoord k (x : Fin 3 → ℝ) = ((x : Fin 3 → ℝ) (k + 1) : ℝ) :=
    cornerCoord_of_side hx
  have hyl : cornerCoord (l + 1) (y : Fin 3 → ℝ) = cornerUnit * cornerCoord k (x : Fin 3 → ℝ) := by
    rw [cornerCoord_add_one_of_side hy, hxk, h1, mul_comm]
  have hr' : ‖cornerCoord (l + 1) (y : Fin 3 → ℝ)‖ < 1 / 4 := by
    rwa [hyl, norm_mul, norm_cornerUnit, one_mul]
  rw [cuspFun_of_norm_lt hs hb hr, cuspFun_of_norm_lt hs hb hr', hyl]
  exact (cuspModel_cornerPerm hs hb (cornerPerm_of_side_eq hs hb hne he)
    (cornerCoord_re_pos x.2 k)).symm

/-- The chart around the cusps takes the same value at two glued points. -/
theorem cuspFun_glued (p q : (_ : F) × idealTriangle) (h : SideGlued side p q) :
    cuspFun hs hb p.1 p.2 = cuspFun hs hb q.1 q.2 := by
  have hrad : cuspRadiusFun (p.2 : Fin 3 → ℝ) = cuspRadiusFun (q.2 : Fin 3 → ℝ) :=
    le_antisymm (cuspRadiusFun_le_of_sideGlued h.symm) (cuspRadiusFun_le_of_sideGlued h)
  by_cases hlt : cuspRadiusFun (p.2 : Fin 3 → ℝ) < 1 / 4
  · obtain ⟨k, l, hne, he, hp, hq, h1, h2⟩ := h
    obtain ⟨i, hi⟩ := cuspRadiusFun_lt_iff.1 hlt
    have hi' := lt_of_norm_cornerCoord_lt p.2.2 i hi
    rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
    · exact cuspFun_eq_of_glued hs hb hne he hp hq h1 hi
    · -- the point is near the second vertex of its side: exchange the two points
      have hl : ‖cornerCoord l (q.2 : Fin 3 → ℝ)‖ < 1 / 4 := by
        have e : ‖cornerCoord l (q.2 : Fin 3 → ℝ)‖ ^ 2 =
            ‖cornerCoord (k + 1) (p.2 : Fin 3 → ℝ)‖ ^ 2 := by
          rw [sq_norm_cornerCoord, sq_norm_cornerCoord, add_one_add_one, add_one_add_two, hq, hp,
            h2]
          ring
        rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e]
      exact (cuspFun_eq_of_glued hs hb (Ne.symm hne) he.symm hq hp h2.symm hl).symm
    · rw [hp] at hi'
      norm_num at hi'
  · have hlt' : ¬ cuspRadiusFun (q.2 : Fin 3 → ℝ) < 1 / 4 := by rwa [← hrad]
    unfold cuspFun
    rw [if_neg hlt, if_neg hlt']

/-- **The chart around the cusps** of a glued space of ideal triangles without boundary, with
values in the complex plane: on the points at distance less than `1 / 4` from a vertex, the flat
cone around each cusp is opened up to a disc around the centre of that cusp. -/
def cuspMapC : IdealRealization side → ℂ :=
  lift (cuspFun hs hb) (cuspFun_glued hs hb)

/-- On the class of a point `x` of the triangle `f`, the chart around the cusps is read on that
triangle: its value is `cuspFun hs hb f x`. -/
@[simp] theorem cuspMapC_mk (f : F) (x : idealTriangle) :
    cuspMapC hs hb (mk side f x) = cuspFun hs hb f x :=
  rfl

/-- A point of the domain of the chart around the cusps is at distance `cuspRadius` from the
centre of one of the cusps. -/
theorem exists_norm_cuspMapC_sub {z : IdealRealization side} (hz : z ∈ cuspDomain side) :
    ∃ c : F × Fin 3, ‖cuspMapC hs hb z -
      cuspCentre (CuspCycle.label (cornerPerm hs hb) c)‖ = cuspRadius side z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  refine ⟨(f, i), ?_⟩
  rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hi, add_sub_cancel_left, norm_cuspModel,
    cuspRadius_mk, cuspRadiusFun_eq x.2 hi]

/-- Every point of the glued space goes to a point at distance less than `1 / 4` from the centre
of one of the cusps. -/
theorem exists_norm_cuspMapC_sub_lt (z : IdealRealization side) :
    ∃ c : F × Fin 3, ‖cuspMapC hs hb z -
      cuspCentre (CuspCycle.label (cornerPerm hs hb) c)‖ < 1 / 4 := by
  by_cases hz : z ∈ cuspDomain side
  · obtain ⟨c, hc⟩ := exists_norm_cuspMapC_sub hs hb hz
    exact ⟨c, by rw [hc]; exact hz⟩
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    refine ⟨(Classical.arbitrary F, 0), ?_⟩
    have : ¬ cuspRadiusFun (x : Fin 3 → ℝ) < 1 / 4 := hz
    rw [cuspMapC_mk, cuspFun, if_neg this, sub_self, norm_zero]
    norm_num

/-- A point of the domain of the chart around the cusps that goes to a point at distance less
than `1` from the centre of a cusp is at distance `cuspRadius` from that centre. -/
theorem norm_cuspMapC_sub_eq {z : IdealRealization side} (hz : z ∈ cuspDomain side)
    {c : F × Fin 3}
    (h : ‖cuspMapC hs hb z - cuspCentre (CuspCycle.label (cornerPerm hs hb) c)‖ < 1) :
    ‖cuspMapC hs hb z - cuspCentre (CuspCycle.label (cornerPerm hs hb) c)‖ =
      cuspRadius side z := by
  obtain ⟨c', hc'⟩ := exists_norm_cuspMapC_sub hs hb hz
  have hlt : cuspRadius side z < 1 / 4 := hz
  by_cases hl : CuspCycle.label (cornerPerm hs hb) c = CuspCycle.label (cornerPerm hs hb) c'
  · rw [hl, hc']
  · exfalso
    have h3 := three_le_norm_cuspCentre_sub hl
    have h4 : ‖cuspCentre (CuspCycle.label (cornerPerm hs hb) c) -
        cuspCentre (CuspCycle.label (cornerPerm hs hb) c')‖ ≤
        ‖cuspMapC hs hb z - cuspCentre (CuspCycle.label (cornerPerm hs hb) c)‖ +
          ‖cuspMapC hs hb z - cuspCentre (CuspCycle.label (cornerPerm hs hb) c')‖ := by
      have := norm_sub_le
        (cuspMapC hs hb z - cuspCentre (CuspCycle.label (cornerPerm hs hb) c'))
        (cuspMapC hs hb z - cuspCentre (CuspCycle.label (cornerPerm hs hb) c))
      rw [sub_sub_sub_cancel_left] at this
      linarith
    linarith

omit [Finite F] [Nonempty F] in
/-- Two points of two consecutive corners around a cusp, on the common side of these corners and
at the same distance from the vertex, are the same point of the glued space. -/
theorem mk_eq_mk_of_cornerPerm {f g : F} {i j : Fin 3} {x y : idealTriangle}
    (hc : cornerPerm hs hb (f, i) = (g, j)) (hx : (x : Fin 3 → ℝ) (i + 1) = 0)
    (hy : (y : Fin 3 → ℝ) (j + 2) = 0)
    (hn : ‖cornerCoord i (x : Fin 3 → ℝ)‖ = ‖cornerCoord j (y : Fin 3 → ℝ)‖) :
    mk side f x = mk side g y := by
  have hp : partner side f (i + 2) = (g, j) := hc
  obtain ⟨h1, h2⟩ := partner_spec (hb f (i + 2))
  rw [hp] at h1 h2
  have hxs := idealTriangle_sum x.2 i
  have hys := idealTriangle_sum y.2 j
  have hx2 := idealTriangle_nonneg x.2 (i + 2)
  have hy1 := idealTriangle_nonneg y.2 (j + 1)
  have hsq : (x : Fin 3 → ℝ) (i + 2) ^ 2 = (y : Fin 3 → ℝ) (j + 1) ^ 2 := by
    have := congrArg (fun t : ℝ => t ^ 2) hn
    simp only [sq_norm_cornerCoord, hx, hy] at this
    linarith
  have he : (x : Fin 3 → ℝ) (i + 2) = (y : Fin 3 → ℝ) (j + 1) :=
    (sq_eq_sq₀ hx2 hy1).1 hsq
  refine mk_eq_mk_of_glued ⟨i + 2, j, fun h => h1 h.symm, h2.symm, ?_, hy, ?_, ?_⟩
  · rw [add_two_add_two]
    exact hx
  · rw [add_two_add_one]
    change (y : Fin 3 → ℝ) j = (x : Fin 3 → ℝ) i
    linarith
  · exact he.symm

/-- **The chart around the cusps is injective on its domain.** -/
theorem injOn_cuspMapC : Set.InjOn (cuspMapC hs hb) (cuspDomain side) := by
  intro z hz z' hz' heq
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨g, y, rfl⟩ := exists_rep z'
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  obtain ⟨j, hj⟩ := mk_mem_cuspDomain_iff.1 hz'
  rw [cuspMapC_mk, cuspMapC_mk, cuspFun_of_norm_lt hs hb hi, cuspFun_of_norm_lt hs hb hj] at heq
  set σ := cornerPerm hs hb with hσ
  -- the two points are near the same cusp
  have hlabel : CuspCycle.label σ (f, i) = CuspCycle.label σ (g, j) := by
    by_contra hl
    have h3 := three_le_norm_cuspCentre_sub hl
    have h4 : cuspCentre (CuspCycle.label σ (f, i)) - cuspCentre (CuspCycle.label σ (g, j)) =
        cuspModel (CuspCycle.per σ (g, j)) (CuspCycle.idx σ (g, j)) (cornerCoord j y) -
          cuspModel (CuspCycle.per σ (f, i)) (CuspCycle.idx σ (f, i)) (cornerCoord i x) := by
      linear_combination heq
    rw [h4] at h3
    have h5 := norm_sub_le
      (cuspModel (CuspCycle.per σ (g, j)) (CuspCycle.idx σ (g, j)) (cornerCoord j y))
      (cuspModel (CuspCycle.per σ (f, i)) (CuspCycle.idx σ (f, i)) (cornerCoord i x))
    rw [norm_cuspModel, norm_cuspModel] at h5
    linarith
  have hbase : CuspCycle.base σ (f, i) = CuspCycle.base σ (g, j) :=
    (CuspCycle.label_eq_iff_base_eq σ).1 hlabel
  have hper : CuspCycle.per σ (f, i) = CuspCycle.per σ (g, j) :=
    CuspCycle.per_eq_of_base_eq σ hbase
  rw [hlabel, ← hper] at heq
  have hmodel := add_left_cancel heq
  obtain ⟨hn, hcases⟩ := cuspModel_eq_cuspModel (CuspCycle.per_pos σ (f, i))
    (cornerCoord_ne_zero x.2 i) (arg_cornerCoord_nonneg x.2 i) (arg_cornerCoord_le x.2 i)
    (arg_cornerCoord_nonneg y.2 j) (arg_cornerCoord_le y.2 j) hmodel
  rcases hcases with ⟨harg, hidx⟩ | ⟨harg, harg', hidx⟩ | ⟨harg, harg', hidx⟩
  · -- the same corner, the same corner coordinate
    have hc : (f, i) = (g, j) := CuspCycle.eq_of_idx_modEq σ hbase hidx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    have hu : cornerCoord i (x : Fin 3 → ℝ) = cornerCoord i (y : Fin 3 → ℝ) :=
      ext_norm_arg hn harg
    have hxy : (x : Fin 3 → ℝ) = y :=
      eq_of_cornerCoord_eq i (idealTriangle_sum x.2 i) (idealTriangle_sum y.2 i) hu
    rw [Subtype.ext hxy]
  · -- the second corner follows the first
    have hc : σ (f, i) = (g, j) := by
      refine CuspCycle.eq_of_idx_modEq σ ?_ ?_
      · rw [CuspCycle.base_apply, hbase]
      · rw [CuspCycle.per_apply]
        exact (CuspCycle.idx_apply_modEq σ (f, i)).trans hidx
    exact mk_eq_mk_of_cornerPerm hs hb hc ((arg_cornerCoord_eq_iff x.2 i).1 harg)
      ((arg_cornerCoord_eq_zero_iff y.2 j).1 harg') hn
  · -- the first corner follows the second
    have hc : σ (g, j) = (f, i) := by
      refine CuspCycle.eq_of_idx_modEq σ ?_ ?_
      · rw [CuspCycle.base_apply, hbase]
      · have h1 : CuspCycle.idx σ (σ (g, j)) ≡ CuspCycle.idx σ (g, j) + 1
            [MOD CuspCycle.per σ (f, i)] := by
          rw [hper]
          exact CuspCycle.idx_apply_modEq σ (g, j)
        rw [CuspCycle.per_apply, ← hper]
        exact h1.trans hidx
    exact (mk_eq_mk_of_cornerPerm hs hb hc ((arg_cornerCoord_eq_iff y.2 j).1 harg')
      ((arg_cornerCoord_eq_zero_iff x.2 i).1 harg) hn.symm).symm

/-- **The image of the chart around the cusps.**  Every complex number at distance less than
`1 / 4` from the centre of a cusp, other than the centre, is the image of a point of the domain
of the chart. -/
theorem exists_cuspMapC_eq (c₀ : F × Fin 3) {v : ℂ}
    (hv : v ≠ cuspCentre (CuspCycle.label (cornerPerm hs hb) c₀))
    (hlt : ‖v - cuspCentre (CuspCycle.label (cornerPerm hs hb) c₀)‖ < 1 / 4) :
    ∃ z ∈ cuspDomain side, cuspMapC hs hb z = v := by
  set σ := cornerPerm hs hb with hσ
  obtain ⟨n, hn, w, hw, hw0, hw1, hmodel⟩ :=
    exists_cuspModel_eq (CuspCycle.per_pos σ c₀) (sub_ne_zero.2 hv)
  -- the corner of the cusp of `c₀` at the position `n`
  set c : F × Fin 3 := σ^[n] (CuspCycle.base σ c₀) with hc
  have hidx : CuspCycle.idx σ c = n := CuspCycle.idx_iterate_base σ c₀ hn
  have hbase : CuspCycle.base σ c = CuspCycle.base σ c₀ := by
    rw [hc, CuspCycle.base_iterate, CuspCycle.base_base]
  have hlabel : CuspCycle.label σ c = CuspCycle.label σ c₀ :=
    (CuspCycle.label_eq_iff_base_eq σ).2 hbase
  have hper : CuspCycle.per σ c = CuspCycle.per σ c₀ := CuspCycle.per_eq_of_base_eq σ hbase
  have hwn : ‖w‖ < 1 / 4 := by rw [hw]; exact hlt
  have hw' : w ≠ 0 := by
    rw [← norm_ne_zero_iff, hw]
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 hv)
  obtain ⟨x, hx⟩ := exists_cornerCoord_eq c.2 hw' hw0 hw1 hwn
  have hr : ‖cornerCoord c.2 (x : Fin 3 → ℝ)‖ < 1 / 4 := by rw [hx]; exact hwn
  refine ⟨mk side c.1 x, mk_mem_cuspDomain_iff.2 ⟨c.2, hr⟩, ?_⟩
  rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hr, hx]
  change cuspCentre (CuspCycle.label σ c) + cuspModel (CuspCycle.per σ c) (CuspCycle.idx σ c) w
    = v
  rw [hlabel, hper, hidx, hmodel]
  ring

end Chart

end IdealRealization

end Surface
