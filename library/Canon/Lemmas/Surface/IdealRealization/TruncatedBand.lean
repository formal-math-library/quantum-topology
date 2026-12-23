/-
The bands of the truncated surface of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.TruncatedHexagon

/-!
# The bands of the truncated surface

In the truncated surface of a glued space of ideal triangles, the points of a triangle at
height at most `1 / 16` over one of its sides form a trapezoid
(`Surface.IdealRealization.trapSet`).  The two trapezoids along two glued sides form a band
across the edge: the image of the unit square under an injective continuous map
(`Surface.IdealRealization.band`), whose left and right sides are the reversed sides of the
hexagons of the two triangles (`Surface.IdealRealization.band_comp_squareLeft`,
`Surface.IdealRealization.band_comp_squareRight`).  So the band is a marked disc attached to the
two hexagons (`Surface.IdealRealization.isMarked_range_band`).
-/

open Set Function Topology

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### Trapezoids -/

/-- The point `x` of the plane of the triangle lies in the trapezoid along the side `k`: its
height over that side is at most `1 / 16`, and its two other coordinates are at most `3 / 4`. -/
def InTrap (k : Fin 3) (x : Fin 3 → ℝ) : Prop :=
  x (k + 2) ≤ 1 / 16 ∧ x k ≤ 3 / 4 ∧ x (k + 1) ≤ 3 / 4

/-- The coordinates of a point of a trapezoid are at most `3 / 4`. -/
theorem InTrap.le {k : Fin 3} {x : Fin 3 → ℝ} (h : InTrap k x) (i : Fin 3) : x i ≤ 3 / 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases fin3_eq_or k i with rfl | rfl | rfl
  · exact h2
  · exact h3
  · linarith

/-- The trapezoids along two different sides of a triangle are disjoint. -/
theorem InTrap.unique {k l : Fin 3} {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (h : InTrap k x)
    (h' : InTrap l x) : k = l := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hsum := idealTriangle_sum hx k
  rcases fin3_eq_or k l with rfl | rfl | rfl
  · rfl
  · rw [fin3_add_one_add_two] at h1'
    linarith
  · rw [fin3_add_two_add_two] at h1'
    linarith

/-- A point of the side `k` with coordinates at most `3 / 4` lies in the trapezoid along that
side. -/
theorem inTrap_of_eq_zero {k : Fin 3} {x : Fin 3 → ℝ} (h : ∀ i, x i ≤ 3 / 4)
    (hk : x (k + 2) = 0) : InTrap k x :=
  ⟨by rw [hk]; norm_num, h _, h _⟩

/-- The point at the position `s` and the depth `d ≤ 1 / 16` lies in the trapezoid. -/
theorem inTrap_trapPoint (k : Fin 3) {s d : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1 / 16) : InTrap k (trapPoint k s d) := by
  have h1 : 0 ≤ s * (1 / 2 + d) := mul_nonneg hs0 (by linarith)
  have h2 : s * (1 / 2 + d) ≤ 1 / 2 + d := mul_le_of_le_one_left (by linarith) hs1
  unfold InTrap trapPoint
  rw [cycPoint_self, cycPoint_add_one, cycPoint_add_two]
  refine ⟨hd1, ?_, ?_⟩ <;> linarith

/-- Every point of the trapezoid along the side `k` has a position along the side and a depth. -/
theorem exists_trapPoint_eq {k : Fin 3} {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h : InTrap k x) :
    ∃ s d : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 / 16 ∧ d = x (k + 2) ∧ trapPoint k s d = x := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsum := idealTriangle_sum hx k
  have hd0 := idealTriangle_nonneg hx (k + 2)
  have hpos : 0 < 1 / 2 + x (k + 2) := by linarith
  refine ⟨(3 / 4 - x k) / (1 / 2 + x (k + 2)), x (k + 2), div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).2 (by linarith), hd0, h1, rfl, ?_⟩
  unfold trapPoint
  rw [div_mul_cancel₀ _ hpos.ne']
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [cycPoint_self]
    ring
  · rw [cycPoint_add_one]
    linarith
  · rw [cycPoint_add_two]

/-- The position and the depth of a point of a trapezoid are determined by the point. -/
theorem trapPoint_injective {k : Fin 3} {s d s' d' : ℝ} (hd : 0 ≤ d)
    (h : trapPoint k s d = trapPoint k s' d') : s = s' ∧ d = d' := by
  unfold trapPoint at h
  obtain ⟨h1, -, rfl⟩ := (cycPoint_eq_iff k).1 h
  refine ⟨?_, rfl⟩
  have h2 : (s - s') * (1 / 2 + d) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

/-- Two points of trapezoids with the same image in the glued space: either they are the same
point of the same trapezoid, or they lie on two sides glued to each other and correspond. -/
theorem mk_eq_mk_of_inTrap (hs : SideLeTwo side) {f g : F} {x y : idealTriangle} {k l : Fin 3}
    (hx : InTrap k (x : Fin 3 → ℝ)) (hy : InTrap l (y : Fin 3 → ℝ))
    (h : mk side f x = mk side g y) :
    (f = g ∧ x = y ∧ k = l) ∨ ((f, k) ≠ (g, l) ∧ side f k = side g l ∧
      (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (y : Fin 3 → ℝ) (l + 2) = 0 ∧
      (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) ∧
      (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k) := by
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k₀, l₀, hne, hside, hk, hl, h1, h2⟩
  · exact Or.inl ⟨rfl, rfl, InTrap.unique x.2 hx hy⟩
  · obtain rfl : k₀ = k := InTrap.unique x.2 (inTrap_of_eq_zero hx.le hk) hx
    obtain rfl : l₀ = l := InTrap.unique y.2 (inTrap_of_eq_zero hy.le hl) hy
    exact Or.inr ⟨hne, hside, hk, hl, h1, h2⟩

/-- The trapezoid of the face `f` along its side `k`, in the glued space. -/
def trapSet (side : F → Fin 3 → E) (f : F) (k : Fin 3) : Set (IdealRealization side) :=
  mk side f '' {x | InTrap k (x : Fin 3 → ℝ)}

/-- The points of two glued sides with the positions `s` and `1 - s` are glued. -/
theorem mk_trapPoint_eq_of_depth_eq_zero {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) {s s' d d' : ℝ} (hd : d = 0) (hd' : d' = 0)
    (hs' : s' = 1 - s) (hx : trapPoint p.2 s d ∈ idealTriangle)
    (hy : trapPoint q.2 s' d' ∈ idealTriangle) :
    mk side p.1 ⟨trapPoint p.2 s d, hx⟩ = mk side q.1 ⟨trapPoint q.2 s' d', hy⟩ := by
  subst hd hd' hs'
  refine mk_eq_mk_of_glued ⟨p.2, q.2, hne, hside, ?_, ?_, ?_, ?_⟩
  · simp [trapPoint]
  · simp [trapPoint]
  · simp only [trapPoint, cycPoint_self, cycPoint_add_one]
    ring
  · simp only [trapPoint, cycPoint_self, cycPoint_add_one]
    ring

/-! ### The band across an edge -/

/-- The depth of the point of the band at the position `a` across the band, in its first half. -/
noncomputable def bandDepth₁ (a : ℝ) : ℝ :=
  max (1 - 2 * a) 0 / 16

/-- The depth of the point of the band at the position `a` across the band, in its second
half. -/
noncomputable def bandDepth₂ (a : ℝ) : ℝ :=
  max (2 * a - 1) 0 / 16

/-- The depth in the first half of the band is non-negative. -/
theorem bandDepth₁_nonneg (a : ℝ) : 0 ≤ bandDepth₁ a :=
  div_nonneg (le_max_right _ _) (by norm_num)

/-- The depth in the second half of the band is non-negative. -/
theorem bandDepth₂_nonneg (a : ℝ) : 0 ≤ bandDepth₂ a :=
  div_nonneg (le_max_right _ _) (by norm_num)

/-- The depth in the first half of the band is at most `1 / 16`. -/
theorem bandDepth₁_le {a : ℝ} (ha : 0 ≤ a) : bandDepth₁ a ≤ 1 / 16 := by
  unfold bandDepth₁
  have : max (1 - 2 * a) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  linarith

/-- The depth in the second half of the band is at most `1 / 16`. -/
theorem bandDepth₂_le {a : ℝ} (ha : a ≤ 1) : bandDepth₂ a ≤ 1 / 16 := by
  unfold bandDepth₂
  have : max (2 * a - 1) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  linarith

/-- The depth in the first half of the band, before the middle. -/
theorem bandDepth₁_of_le {a : ℝ} (ha : a ≤ 1 / 2) : bandDepth₁ a = (1 - 2 * a) / 16 := by
  unfold bandDepth₁
  rw [max_eq_left (by linarith)]

/-- The depth in the second half of the band, after the middle. -/
theorem bandDepth₂_of_ge {a : ℝ} (ha : 1 / 2 ≤ a) : bandDepth₂ a = (2 * a - 1) / 16 := by
  unfold bandDepth₂
  rw [max_eq_left (by linarith)]

/-- The point of a trapezoid depends continuously on its position and its depth. -/
theorem continuous_trapPoint {Y : Type*} [TopologicalSpace Y] (k : Fin 3) {s d : Y → ℝ}
    (hs : Continuous s) (hd : Continuous d) : Continuous fun y => trapPoint k (s y) (d y) :=
  continuous_cycPoint k (by fun_prop) (by fun_prop) hd

/-- The first half of the band across the edge of the sides `p` and `q`: the trapezoid along the
side `p`. -/
noncomputable def bandFst (side : F → Fin 3 → E) (p : F × Fin 3)
    (u : unitInterval × unitInterval) : IdealRealization side :=
  mk side p.1 ⟨trapPoint p.2 u.2 (bandDepth₁ u.1),
    trapPoint_mem _ u.2.2.1 u.2.2.2 (bandDepth₁_nonneg _) (bandDepth₁_le u.1.2.1)⟩

/-- The second half of the band across the edge of the sides `p` and `q`: the trapezoid along
the side `q`, with the direction of the side reversed. -/
noncomputable def bandSnd (side : F → Fin 3 → E) (q : F × Fin 3)
    (u : unitInterval × unitInterval) : IdealRealization side :=
  mk side q.1 ⟨trapPoint q.2 (1 - u.2) (bandDepth₂ u.1),
    trapPoint_mem _ (by linarith [u.2.2.2]) (by linarith [u.2.2.1]) (bandDepth₂_nonneg _)
      (bandDepth₂_le u.1.2.2)⟩

/-- The first half of the band is continuous. -/
theorem continuous_bandFst (p : F × Fin 3) : Continuous (bandFst side p) :=
  (continuous_mk side p.1).comp <| Continuous.subtype_mk
    (continuous_trapPoint p.2 (by fun_prop) (by unfold bandDepth₁; fun_prop)) _

/-- The second half of the band is continuous. -/
theorem continuous_bandSnd (q : F × Fin 3) : Continuous (bandSnd side q) :=
  (continuous_mk side q.1).comp <| Continuous.subtype_mk
    (continuous_trapPoint q.2 (by fun_prop) (by unfold bandDepth₂; fun_prop)) _

/-- The band across the edge of two different sides `p` and `q` with the same label: the first
coordinate of the square runs across the band, from the hexagon of the face of `p` to the
hexagon of the face of `q`, the second one along the side `p`. -/
noncomputable def band {p q : F × Fin 3} (hne : p ≠ q) (hside : side p.1 p.2 = side q.1 q.2) :
    C(unitInterval × unitInterval, IdealRealization side) where
  toFun u := if (u.1 : ℝ) ≤ 1 / 2 then bandFst side p u else bandSnd side q u
  continuous_toFun := by
    refine Continuous.if_le (continuous_bandFst p) (continuous_bandSnd q) (by fun_prop)
      continuous_const fun u hu => ?_
    exact mk_trapPoint_eq_of_depth_eq_zero hne hside
      (by rw [bandDepth₁_of_le hu.le, hu]; norm_num)
      (by rw [bandDepth₂_of_ge hu.ge, hu]; norm_num) rfl _ _

/-- The band before its middle is its first half. -/
theorem band_apply_of_le {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) {u : unitInterval × unitInterval}
    (hu : (u.1 : ℝ) ≤ 1 / 2) : band hne hside u = bandFst side p u :=
  if_pos hu

/-- The band after its middle is its second half. -/
theorem band_apply_of_lt {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) {u : unitInterval × unitInterval}
    (hu : 1 / 2 < (u.1 : ℝ)) : band hne hside u = bandSnd side q u :=
  if_neg (not_le.2 hu)

/-- The band is embedded. -/
theorem injective_band (hs : SideLeTwo side) {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) : Injective (band hne hside) := by
  have hfst : ∀ u : unitInterval × unitInterval, InTrap p.2 (trapPoint p.2 u.2 (bandDepth₁ u.1)) :=
    fun u => inTrap_trapPoint _ u.2.2.1 u.2.2.2 (bandDepth₁_nonneg _) (bandDepth₁_le u.1.2.1)
  have hsnd : ∀ u : unitInterval × unitInterval,
      InTrap q.2 (trapPoint q.2 (1 - u.2) (bandDepth₂ u.1)) :=
    fun u => inTrap_trapPoint _ (by linarith [u.2.2.2]) (by linarith [u.2.2.1])
      (bandDepth₂_nonneg _) (bandDepth₂_le u.1.2.2)
  -- a point of the first half is not a point of the second half off the edge
  have hmixed : ∀ u u' : unitInterval × unitInterval, (u.1 : ℝ) ≤ 1 / 2 → 1 / 2 < (u'.1 : ℝ) →
      bandFst side p u ≠ bandSnd side q u' := by
    intro u u' hu hu' h
    have hd : 0 < bandDepth₂ u'.1 := by
      rw [bandDepth₂_of_ge hu'.le]
      linarith
    rcases mk_eq_mk_of_inTrap hs (hfst u) (hsnd u') h with ⟨h1, -, h3⟩ | ⟨-, -, -, h4, -, -⟩
    · exact hne (Prod.ext h1 h3)
    · simp only [trapPoint, cycPoint_add_two] at h4
      linarith
  intro u u' h
  rcases le_or_gt (u.1 : ℝ) (1 / 2) with hu | hu <;>
    rcases le_or_gt (u'.1 : ℝ) (1 / 2) with hu' | hu'
  · rw [band_apply_of_le hne hside hu, band_apply_of_le hne hside hu'] at h
    rcases mk_eq_mk_of_inTrap hs (hfst u) (hfst u') h with ⟨-, h2, -⟩ | ⟨h1, -⟩
    · obtain ⟨e1, e2⟩ := trapPoint_injective (bandDepth₁_nonneg _) (congrArg Subtype.val h2)
      rw [bandDepth₁_of_le hu, bandDepth₁_of_le hu'] at e2
      exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext e1)
    · exact absurd rfl h1
  · rw [band_apply_of_le hne hside hu, band_apply_of_lt hne hside hu'] at h
    exact absurd h (hmixed u u' hu hu')
  · rw [band_apply_of_lt hne hside hu, band_apply_of_le hne hside hu'] at h
    exact absurd h.symm (hmixed u' u hu' hu)
  · rw [band_apply_of_lt hne hside hu, band_apply_of_lt hne hside hu'] at h
    rcases mk_eq_mk_of_inTrap hs (hsnd u) (hsnd u') h with ⟨-, h2, -⟩ | ⟨h1, -⟩
    · obtain ⟨e1, e2⟩ := trapPoint_injective (bandDepth₂_nonneg _) (congrArg Subtype.val h2)
      rw [bandDepth₂_of_ge hu.le, bandDepth₂_of_ge hu'.le] at e2
      exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
    · exact absurd rfl h1

/-- The band is the union of the two trapezoids along its two sides. -/
theorem range_band {p q : F × Fin 3} (hne : p ≠ q) (hside : side p.1 p.2 = side q.1 q.2) :
    range (band hne hside) = trapSet side p.1 p.2 ∪ trapSet side q.1 q.2 := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    rcases le_or_gt (u.1 : ℝ) (1 / 2) with hu | hu
    · rw [band_apply_of_le hne hside hu]
      exact Or.inl ⟨_, inTrap_trapPoint _ u.2.2.1 u.2.2.2 (bandDepth₁_nonneg _)
        (bandDepth₁_le u.1.2.1), rfl⟩
    · rw [band_apply_of_lt hne hside hu]
      exact Or.inr ⟨_, inTrap_trapPoint _ (by linarith [u.2.2.2]) (by linarith [u.2.2.1])
        (bandDepth₂_nonneg _) (bandDepth₂_le u.1.2.2), rfl⟩
  · rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨s, d, hs0, hs1, hd0, hd1, -, hsd⟩ := exists_trapPoint_eq x.2 hx
      have ha : (1 - 16 * d) / 2 ∈ unitInterval := ⟨by linarith, by linarith⟩
      refine ⟨(⟨(1 - 16 * d) / 2, ha⟩, ⟨s, hs0, hs1⟩), ?_⟩
      rw [band_apply_of_le hne hside (by simp only; linarith)]
      refine congrArg (mk side p.1) (Subtype.ext ?_)
      simp only
      rw [bandDepth₁_of_le (by linarith), ← hsd]
      congr 1
      ring
    · obtain ⟨s, d, hs0, hs1, hd0, hd1, -, hsd⟩ := exists_trapPoint_eq x.2 hx
      rcases hd0.eq_or_lt with rfl | hd0'
      · -- a point of the edge is also a point of the first half
        refine ⟨(⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 - s, by linarith, by linarith⟩), ?_⟩
        rw [band_apply_of_le hne hside (by simp only; exact le_rfl)]
        have h1 : trapPoint q.2 s 0 ∈ idealTriangle := hsd ▸ x.2
        have h2 : (⟨trapPoint q.2 s 0, h1⟩ : idealTriangle) = x := Subtype.ext hsd
        rw [← h2]
        exact mk_trapPoint_eq_of_depth_eq_zero hne hside
          (by rw [bandDepth₁_of_le le_rfl]; norm_num) rfl (by simp) _ _
      · have ha : (1 + 16 * d) / 2 ∈ unitInterval := ⟨by linarith, by linarith⟩
        refine ⟨(⟨(1 + 16 * d) / 2, ha⟩, ⟨1 - s, by linarith, by linarith⟩), ?_⟩
        rw [band_apply_of_lt hne hside (by simp only; linarith)]
        refine congrArg (mk side q.1) (Subtype.ext ?_)
        simp only
        rw [bandDepth₂_of_ge (by linarith), ← hsd]
        congr 1 <;> ring

/-- The four sides of the band. -/
noncomputable def bandChain {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) : List C(unitInterval, IdealRealization side) :=
  [(band hne hside).comp squareBottom, (band hne hside).comp squareRight,
    (band hne hside).comp squareTop, (band hne hside).comp squareLeft]

/-- **The band across an edge is a marked disc**, with its four sides as chain. -/
theorem isMarked_range_band (hs : SideLeTwo side) [T2Space (IdealRealization side)]
    {p q : F × Fin 3} (hne : p ≠ q) (hside : side p.1 p.2 = side q.1 q.2) :
    IsMarked (range (band hne hside)) (bandChain hne hside) 0 0 :=
  isMarked_range_square _ (injective_band hs hne hside)

/-- The left side of the band is the reversed side of the hexagon of the first face. -/
theorem band_comp_squareLeft {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) :
    (band hne hside).comp squareLeft = reverseArc (attachArc side p.1 p.2) := by
  ext t
  rw [ContinuousMap.comp_apply, reverseArc_apply, attachArc_apply]
  have h0 : ((squareLeft t).1 : ℝ) ≤ 1 / 2 := by
    simp [squareLeft]
  rw [band_apply_of_le hne hside h0]
  refine congrArg (mk side p.1) (Subtype.ext ?_)
  simp [squareLeft, bandDepth₁]

/-- The right side of the band is the reversed side of the hexagon of the second face. -/
theorem band_comp_squareRight {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) :
    (band hne hside).comp squareRight = reverseArc (attachArc side q.1 q.2) := by
  ext t
  rw [ContinuousMap.comp_apply, reverseArc_apply, attachArc_apply]
  have h0 : 1 / 2 < ((squareRight t).1 : ℝ) := by
    simp [squareRight]
    norm_num
  rw [band_apply_of_lt hne hside h0]
  refine congrArg (mk side q.1) (Subtype.ext ?_)
  simp [squareRight, bandDepth₂]
  norm_num

/-- The reversed side of the hexagon of the first face is a side of the band. -/
theorem reverseArc_attachArc_fst_mem {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) :
    reverseArc (attachArc side p.1 p.2) ∈ bandChain hne hside := by
  rw [← band_comp_squareLeft hne hside]
  simp [bandChain]

/-- The reversed side of the hexagon of the second face is a side of the band. -/
theorem reverseArc_attachArc_snd_mem {p q : F × Fin 3} (hne : p ≠ q)
    (hside : side p.1 p.2 = side q.1 q.2) :
    reverseArc (attachArc side q.1 q.2) ∈ bandChain hne hside := by
  rw [← band_comp_squareRight hne hside]
  simp [bandChain]

end IdealRealization

end Surface
