/-
A line field across a triangle in four-space that turns by half a turn round its centre.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CoordinateSurface
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Lemmas.Topology.PiecewiseLinear.SingularPointCriterion
import Canon.Lemmas.Topology.PiecewiseLinear.SquareKinds
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# The half turn on a triangle

The facet `x 3 = 0` of the unit tetrahedron in `ℝ⁴` lies in the box `[-4, 4]⁴`.  Across it, in the
coordinates `lift` round its centre, lines are pushed off that turn by half a turn: they are
`(1, 0)` below the horizontal, `(0, 1)` above it, with creases between.  The creases are piecewise
linear, so that every point has a chart in whose hyperplane the line lies.  The pushed-off points
of the sides make a narrow band along the boundary, a Möbius band, so that in `polyhedron`, the
triangle with this band, three sheets meet along the sides.

* `Geometry.SimplicialComplex.HalfTurnTriangle.polyhedron`: the triangle with the band.
* `Geometry.SimplicialComplex.HalfTurnTriangle.regionAt_polyhedron`: the inner points are a
  region of it.
* `Geometry.SimplicialComplex.HalfTurnTriangle.isPushOffAt`: push-offs away from the centre.
* `Geometry.SimplicialComplex.HalfTurnTriangle.hasIndexAt`: the index at the centre is `1 / 2`.
* `Geometry.SimplicialComplex.HalfTurnTriangle.lineField`: the line field on the region.
-/

noncomputable section

namespace Geometry.SimplicialComplex.HalfTurnTriangle

open Set Topology Filter CoordinateSurface Geometry.SimplicialComplex.Orientation SpineModel

/-- The triangle. -/
def facet : SimplicialComplex ℝ (Fin 4 → ℝ) :=
  realised facetFaces

/-- The inner points of the triangle. -/
def inner : Set (Fin 4 → ℝ) :=
  {y | y ∈ facet.space ∧ 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2}

/-- A box round the triangle. -/
def bigBox : Set (Fin 4 → ℝ) :=
  Icc (fun _ => -4) fun _ => 4

/-- The linear part of `lift`. -/
def liftLinear : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  let p : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun l => LinearMap.proj l
  LinearMap.pi ![p 0 + p 2, p 1 + p 2, p 2 - p 0 - p 1, p 3]

/-- The point with the coordinates `u`, `v` in the plane of the triangle from its centre, and
`z`, `h` across it. -/
def lift : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  AffineMap.const ℝ _ ![1 / 3, 1 / 3, 1 / 3, 0] + liftLinear.toAffineMap

theorem lift_apply (q : Fin 4 → ℝ) :
    lift q = ![1 / 3 + (q 0 + q 2), 1 / 3 + (q 1 + q 2), 1 / 3 + (q 2 - q 0 - q 1), q 3] := by
  ext l; fin_cases l <;> simp [lift, liftLinear]

theorem lift_injective : Function.Injective lift := fun p q h => by
  rw [lift_apply, lift_apply] at h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp at h0 h1 h2 h3
  ext l
  fin_cases l <;> simp <;> linarith

/-- The horizontal coordinate of a point of the triangle. -/
def hor (y : Fin 4 → ℝ) : ℝ :=
  y 0 - 1 / 3

/-- The vertical coordinate of a point of the triangle. -/
def ver (y : Fin 4 → ℝ) : ℝ :=
  y 1 - 1 / 3

theorem lift_coordinates {y : Fin 4 → ℝ} (hy : y ∈ facet.space) :
    lift ![hor y, ver y, 0, 0] = y := by
  obtain ⟨-, h1, h3⟩ := mem_space_facet.1 hy
  rw [Fin.sum_univ_four, h3, add_zero] at h1
  rw [lift_apply]
  ext l
  fin_cases l <;> simp [hor, ver, h3]
  linarith

theorem lift_mem_facet_iff {q : Fin 4 → ℝ} :
    lift q ∈ facet.space ↔
      q 2 = 0 ∧ q 3 = 0 ∧ -(1 / 3) ≤ q 0 ∧ -(1 / 3) ≤ q 1 ∧ q 0 + q 1 ≤ 1 / 3 := by
  rw [facet, mem_space_facet, Fin.sum_univ_four, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_two, lift_apply]
  simp
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, hs, h3⟩
    exact ⟨by linarith, h3, by linarith, by linarith, by linarith⟩
  · rintro ⟨h2, h3, h0, h1, hs⟩
    exact ⟨⟨by linarith, by linarith, by linarith, h3.ge⟩, by linarith, h3⟩

theorem bounds {y : Fin 4 → ℝ} (hy : y ∈ facet.space) :
    -(1 / 3) ≤ hor y ∧ hor y ≤ 2 / 3 ∧ -(1 / 3) ≤ ver y ∧ ver y ≤ 2 / 3 := by
  obtain ⟨h0, h1, h3⟩ := mem_space_facet.1 hy
  rw [Fin.sum_univ_four, h3, add_zero] at h1
  have := h0 0; have := h0 1; have := h0 2
  unfold hor ver
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem lift_mem_bigBox {q : Fin 4 → ℝ} (hq : ∀ l, |q l| ≤ 1) : lift q ∈ bigBox := by
  have := abs_le.1 (hq 0); have := abs_le.1 (hq 1); have := abs_le.1 (hq 2); have := abs_le.1 (hq 3)
  rw [lift_apply]
  constructor <;> intro l <;> fin_cases l <;> simp <;> linarith

/-! ### The inner points -/

theorem inner_eq : inner = facet.space \ (facet.boundary 2).space := by
  ext y
  refine ⟨fun ⟨hy, h0, h1, h2⟩ => ⟨hy, fun hb => ?_⟩, fun ⟨hy, hb⟩ => ?_⟩
  · obtain ⟨-, h | h | h⟩ := mem_space_boundary_facet.1 hb <;> linarith
  · obtain ⟨h, -, -⟩ := mem_space_facet.1 hy
    have hb' := fun h' => hb (mem_space_boundary_facet.2 ⟨hy, h'⟩)
    exact ⟨hy, (h 0).lt_of_ne fun e => hb' (.inl e.symm),
      (h 1).lt_of_ne fun e => hb' (.inr (.inl e.symm)),
      (h 2).lt_of_ne fun e => hb' (.inr (.inr e.symm))⟩

theorem convex_inner : Convex ℝ inner := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx', x0, x1, x2⟩ := hx
  obtain ⟨hy', y0, y1, y2⟩ := hy
  obtain ⟨xn, xs, x3⟩ := mem_space_facet.1 hx'
  obtain ⟨yn, ys, y3⟩ := mem_space_facet.1 hy'
  have pos : ∀ l, 0 < x l → 0 < y l → 0 < (a • x + b • y) l := fun l hl hl' => by
    rcases ha.eq_or_lt with h | h
    · obtain rfl : b = 1 := by linarith
      simpa [← h] using hl'
    · exact add_pos_of_pos_of_nonneg (mul_pos h hl) (mul_nonneg hb hl'.le)
  refine ⟨mem_space_facet.2 ⟨fun l => add_nonneg (mul_nonneg ha (xn l)) (mul_nonneg hb (yn l)),
    ?_, by simp [x3, y3]⟩, pos 0 x0 y0, pos 1 x1 y1, pos 2 x2 y2⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, xs, ys]
  simpa using hab

theorem centre_mem_inner : (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ) ∈ inner := by
  refine ⟨mem_space_facet.2 ⟨fun l => ?_, ?_, by simp⟩, ?_, ?_, ?_⟩
  · fin_cases l <;> simp
  · simp [Fin.sum_univ_four]; norm_num
  all_goals simp

/-- The plane of the first two coordinates of the model. -/
def flat (e : ℝ) (u v : ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  lift.comp (AffineMap.const ℝ _ ![u, v, 0, 0] + (LinearMap.pi ![e • LinearMap.proj 0,
    e • LinearMap.proj 1, (0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ), 0]).toAffineMap)

theorem flat_apply (e u v : ℝ) (z : Fin 3 → ℝ) :
    flat e u v z = lift ![u + e * z 0, v + e * z 1, 0, 0] := by
  simp only [flat, AffineMap.comp_apply]
  congr 1
  ext l
  fin_cases l <;> simp

/-! ### Push-offs -/

/-- The height reached by the crease at vertical coordinate `v`. -/
def turn (v s : ℝ) : ℝ :=
  max 0 (min v s)

/-- The pair of points pushed off the triangle at `y`: along the first normal direction where
`ver y ≤ 0`, along the second where `s ≤ ver y`. -/
def pair (y : Fin 4 → ℝ) (s : ℝ) : Sym2 (Fin 4 → ℝ) :=
  s(lift ![hor y, ver y, if 0 ≤ hor y then s - turn (ver y) s else turn (ver y) s - s,
      turn (ver y) s],
    lift ![hor y, ver y, -(if 0 ≤ hor y then s - turn (ver y) s else turn (ver y) s - s),
      -turn (ver y) s])

theorem pair_of_ver_nonpos {y : Fin 4 → ℝ} {s : ℝ} (hv : ver y ≤ 0) :
    pair y s = s(lift ![hor y, ver y, s, 0], lift ![hor y, ver y, -s, 0]) := by
  have ht : turn (ver y) s = 0 := max_eq_left ((min_le_left _ _).trans hv)
  unfold pair
  by_cases hy : 0 ≤ hor y
  · simp [ht, hy]
  · rw [Sym2.eq_swap]; simp [ht, hy]

theorem pair_of_le_ver {y : Fin 4 → ℝ} {s : ℝ} (hs : 0 ≤ s) (hv : s ≤ ver y) :
    pair y s = s(lift ![hor y, ver y, 0, s], lift ![hor y, ver y, 0, -s]) := by
  have ht : turn (ver y) s = s := by rw [turn, min_eq_right hv, max_eq_right hs]
  unfold pair
  simp [ht]

theorem pair_zero {y : Fin 4 → ℝ} (hy : y ∈ facet.space) : pair y 0 = s(y, y) := by
  have ht : turn (ver y) 0 = 0 := max_eq_left (min_le_right _ _)
  simp [pair, ht, lift_coordinates hy]

/-- The triangle with the band of pushed-off points along its sides. -/
def polyhedron : Set (Fin 4 → ℝ) :=
  facet.space ∪
    {p | ∃ y ∈ (facet.boundary 2).space, ∃ s ∈ Icc (0 : ℝ) (1 / 16), p ∈ pair y s}

/-- A point of the band sits over the boundary. -/
theorem of_lift_mem_pair {y : Fin 4 → ℝ} {s : ℝ} {q : Fin 4 → ℝ} (h : lift q ∈ pair y s) :
    q 0 = hor y ∧ q 1 = ver y := by
  rcases Sym2.mem_iff.1 h with h | h <;>
    exact ⟨by simpa using congrFun (lift_injective h) 0,
      by simpa using congrFun (lift_injective h) 1⟩

/-- A boundary point is not near the centre. -/
theorem boundary_far {y : Fin 4 → ℝ} (hy : y ∈ (facet.boundary 2).space) (h0 : |hor y| ≤ 1 / 8) :
    1 / 8 < |ver y| := by
  obtain ⟨hys, h⟩ := mem_space_boundary_facet.1 hy
  obtain ⟨-, hs, h3⟩ := mem_space_facet.1 hys
  rw [Fin.sum_univ_four, h3] at hs
  have := abs_le.1 h0
  unfold hor at this
  rcases h with h | h | h
  · linarith
  · rw [ver, h]; norm_num
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    unfold ver
    linarith

/-- The crease: `z` cut off at the height `v`. -/
def crease (z v : ℝ) : ℝ :=
  max (-max 0 v) (min (max 0 v) z)

theorem crease_neg (z v : ℝ) : crease (-z) v = -crease z v := by
  unfold crease
  rcases le_total z (max 0 v) with h | h <;> rcases le_total (-max 0 v) z with h' | h' <;>
    grind

theorem crease_zero (v : ℝ) : crease 0 v = 0 := by
  unfold crease
  simp

theorem abs_crease_le (z v : ℝ) : |crease z v| ≤ |z| := by
  unfold crease
  grind

theorem crease_eq_turn {s : ℝ} (hs : 0 < s) (v : ℝ) : crease s v = turn v s := by
  unfold crease turn
  grind

theorem turn_mem {s : ℝ} (hs : 0 ≤ s) (v : ℝ) : 0 ≤ turn v s ∧ turn v s ≤ s :=
  ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩

/-- Data of a chart across the triangle: two directions across it and whether it is creased. -/
structure Across where
  /-- The first direction. -/
  d : Fin 2 → ℝ
  /-- The second direction. -/
  e : Fin 2 → ℝ
  /-- `1` with a crease, `0` without. -/
  κ : ℝ
  indep : d 0 * e 1 - d 1 * e 0 ≠ 0
  d_le : ∀ l, |d l| ≤ 1
  e_le : ∀ l, |e l| ≤ 1
  kappa_mem : κ = 0 ∨ κ = 1

/-- The coordinates across the triangle of a point of the chart. -/
def Across.coord (A : Across) (z h v : ℝ) (l : Fin 2) : ℝ :=
  z * A.d l + (h + A.κ * crease z v) * A.e l

/-- The chart at the coordinates `u`, `v`. -/
def Across.chart (A : Across) (ε u v : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  lift ![u + ε * q 0, v + ε * q 1, A.coord (ε * q 2) (ε * q 3) (v + ε * q 1) 0,
    A.coord (ε * q 2) (ε * q 3) (v + ε * q 1) 1]

theorem Across.coord_eq_zero (A : Across) {z h v : ℝ} (h0 : A.coord z h v 0 = 0)
    (h1 : A.coord z h v 1 = 0) : z = 0 ∧ h = 0 := by
  unfold Across.coord at h0 h1
  have hz : z = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right A.indep
    linear_combination A.e 1 * h0 - A.e 0 * h1
  subst hz
  refine ⟨rfl, (mul_eq_zero.1 ?_).resolve_right A.indep⟩
  simp only [crease_zero, mul_zero, add_zero, zero_mul, zero_add] at h0 h1
  linear_combination A.d 0 * h1 - A.d 1 * h0

theorem Across.injective_chart (A : Across) {ε : ℝ} (hε : ε ≠ 0) (u v : ℝ) :
    Function.Injective (A.chart ε u v) := fun p q h => by
  have h := lift_injective h
  have h0 : p 0 = q 0 := by simpa [hε] using congrFun h 0
  have h1 : p 1 = q 1 := by simpa [hε] using congrFun h 1
  have a : A.coord (ε * p 2) (ε * p 3) (v + ε * p 1) 0 =
      A.coord (ε * q 2) (ε * q 3) (v + ε * q 1) 0 := by simpa using congrFun h 2
  have b : A.coord (ε * p 2) (ε * p 3) (v + ε * p 1) 1 =
      A.coord (ε * q 2) (ε * q 3) (v + ε * q 1) 1 := by simpa using congrFun h 3
  rw [h1] at a b
  unfold Across.coord at a b
  have hz : ε * p 2 = ε * q 2 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right A.indep)
    linear_combination A.e 1 * a - A.e 0 * b
  rw [hz] at a b
  have hh : ε * p 3 = ε * q 3 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right A.indep)
    linear_combination A.d 0 * b - A.d 1 * a
  ext l
  fin_cases l
  · exact h0
  · exact h1
  · exact mul_left_cancel₀ hε hz
  · exact mul_left_cancel₀ hε hh

/-- A coordinate of the model as an affine function. -/
def coordFun (ε c : ℝ) (l : Fin 4) : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ c + (ε • (LinearMap.proj l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem coordFun_apply (ε c : ℝ) (l : Fin 4) (q : Fin 4 → ℝ) :
    coordFun ε c l q = c + ε * q l := by
  simp [coordFun]

theorem Across.isPLEmbeddingOn_chart (A : Across) {ε : ℝ} (hε : ε ≠ 0) (u v : ℝ) :
    IsPLEmbeddingOn (Icc (-1) 1) (A.chart ε u v) := by
  classical
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 4 → ℝ) 1
    (toFinite ({coordFun ε v 1, coordFun ε 0 2 - coordFun ε v 1,
      coordFun ε 0 2 + coordFun ε v 1} : Set _))
  refine isPLEmbeddingOn_of_cells T hT hsp (A.injective_chart hε u v).injOn fun σ hσ => ?_
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ, ∀ q ∈ convexHull ℝ (σ : Set (Fin 4 → ℝ)),
      crease (ε * q 2) (v + ε * q 1) = ℓ q := by
    have s1 := hsign σ hσ _ (Or.inl rfl)
    have s2 := hsign σ hσ _ (Or.inr (Or.inl rfl))
    have s3 := hsign σ hσ _ (Or.inr (Or.inr rfl))
    simp only [AffineMap.coe_sub, AffineMap.coe_add, Pi.sub_apply, Pi.add_apply, coordFun_apply,
      zero_add] at s1 s2 s3
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · exact ⟨coordFun ε v 1, fun q hq => by
          have := s1 q hq; have := s2 q hq
          rw [coordFun_apply]; unfold crease; grind⟩
      · rcases s3 with s3 | s3
        · exact ⟨coordFun ε 0 2, fun q hq => by
            have := s1 q hq; have := s2 q hq; have := s3 q hq
            rw [coordFun_apply]; unfold crease; grind⟩
        · exact ⟨-coordFun ε v 1, fun q hq => by
            have := s1 q hq; have := s2 q hq; have := s3 q hq
            rw [AffineMap.coe_neg, Pi.neg_apply, coordFun_apply]; unfold crease; grind⟩
    · exact ⟨0, fun q hq => by
        have := s1 q hq
        rw [AffineMap.coe_zero, Pi.zero_apply]; unfold crease; grind⟩
  refine ⟨lift.comp (AffineMap.pi ![coordFun ε u 0, coordFun ε v 1,
    A.d 0 • coordFun ε 0 2 + A.e 0 • (coordFun ε 0 3 + A.κ • ℓ),
    A.d 1 • coordFun ε 0 2 + A.e 1 • (coordFun ε 0 3 + A.κ • ℓ)]), fun q hq => ?_⟩
  simp only [Across.chart, AffineMap.comp_apply]
  congr 1
  ext l
  fin_cases l <;> simp [coordFun_apply, Across.coord, hℓ q hq] <;> ring

theorem Across.chart_mem_bigBox (A : Across) {ε u v : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hu : |u| ≤ 2 / 3) (hv : |v| ≤ 2 / 3) {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1) 1) :
    A.chart ε u v q ∈ bigBox := by
  have h : ∀ l, |ε * q l| ≤ 1 / 8 := fun l => by
    rw [abs_mul, abs_of_pos hε]
    have := abs_le.2 ⟨hq.1 l, hq.2 l⟩
    simp only [Pi.one_apply] at this
    nlinarith [abs_nonneg (q l)]
  have hc : ∀ l, |A.coord (ε * q 2) (ε * q 3) (v + ε * q 1) l| ≤ 3 / 8 := fun l => by
    unfold Across.coord
    have hk : |A.κ * crease (ε * q 2) (v + ε * q 1)| ≤ 1 / 8 := by
      have := abs_crease_le (ε * q 2) (v + ε * q 1)
      rcases A.kappa_mem with h' | h' <;> rw [h'] <;> simp only [zero_mul, one_mul, abs_zero] <;>
        linarith [h 2]
    have h1 : |ε * q 2 * A.d l| ≤ 1 / 8 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (A.d_le l)).trans (h 2)
    have h2 : |(ε * q 3 + A.κ * crease (ε * q 2) (v + ε * q 1)) * A.e l| ≤ 2 / 8 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (A.e_le l)).trans ((abs_add_le _ _).trans ?_)
      linarith [h 3]
    refine (abs_add_le _ _).trans ?_
    linarith
  refine lift_mem_bigBox fun l => ?_
  fin_cases l <;> simp
  · exact (abs_add_le _ _).trans (by linarith [h 0])
  · exact (abs_add_le _ _).trans (by linarith [h 1])
  · linarith [hc 0]
  · linarith [hc 1]

/-- Where a chart reads the pairs as straight ones they are push-offs. -/
theorem isPushOffAt_of_across (A : Across) {x : Fin 4 → ℝ} (hx : x ∈ facet.space) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (h : ∀ y ∈ facet.space, |hor y - hor x| ≤ ε → |ver y - ver x| ≤ ε → ∀ s > 0,
      s ≤ ε ∨ (y ∈ (facet.boundary 2).space ∧ s ≤ 1 / 16) → pair y s = s(lift ![hor y, ver y, A.coord s 0 (ver y) 0, A.coord s 0 (ver y) 1],
        lift ![hor y, ver y, A.coord (-s) 0 (ver y) 0, A.coord (-s) 0 (ver y) 1])) :
    IsPushOffAt bigBox polyhedron facet.space (facet.boundary 2).space id pair x := by
  obtain ⟨b1, b2, b3, b4⟩ := bounds hx
  have hu : |hor x| ≤ 2 / 3 := abs_le.2 ⟨by linarith, b2⟩
  have hv : |ver x| ≤ 2 / 3 := abs_le.2 ⟨by linarith, b4⟩
  set g := A.chart ε (hor x) (ver x) with hg
  have hg0 : g 0 = x := by
    simp [hg, Across.chart, Across.coord, crease_zero, lift_coordinates hx]
  have hPL := A.isPLEmbeddingOn_chart hε.ne' (hor x) (ver x)
  let N := {y | y ∈ facet.space ∧ |hor y - hor x| ≤ ε ∧ |ver y - ver x| ≤ ε}
  let a : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y s =>
    ![(hor y - hor x) / ε, (ver y - ver x) / ε, s / ε, 0]
  have hamem : ∀ y ∈ N, ∀ s, |s| ≤ ε → a y s ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    rintro y ⟨-, h1, h2⟩ s hs
    have key : ∀ l, |a y s l| ≤ 1 := fun l => by
      fin_cases l <;> simp [a, abs_div, abs_of_pos hε, div_le_one hε, h1, h2, hs]
    exact ⟨fun l => (abs_le.1 (key l)).1, fun l => (abs_le.1 (key l)).2⟩
  have hga : ∀ y s, g (a y s) =
      lift ![hor y, ver y, A.coord s 0 (ver y) 0, A.coord s 0 (ver y) 1] := fun y s => by
    simp [hg, Across.chart, a, mul_div_cancel₀ _ hε.ne']
  have hzero : ∀ y ∈ N, g (a y 0) = y := fun y hy => by
    rw [hga]; simp [Across.coord, crease_zero, lift_coordinates hy.1]
  have hplane : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ polyhedron → q 3 = 0 := by
    intro q hq hX
    rcases hX with hX | ⟨y, hy, s, ⟨hs0, hs1⟩, hmem⟩
    · obtain ⟨h2, h3, -⟩ := lift_mem_facet_iff.1 hX
      have := (A.coord_eq_zero (by simpa using h2) (by simpa using h3)).2
      simpa [hε.ne'] using this
    obtain ⟨hys, -⟩ := mem_space_boundary_facet.1 hy
    rcases hs0.eq_or_lt with rfl | hs0
    · rw [pair_zero hys, Sym2.mem_iff, or_self] at hmem
      rw [← hmem] at hys
      obtain ⟨h2, h3, -⟩ := lift_mem_facet_iff.1 hys
      have := (A.coord_eq_zero (by simpa using h2) (by simpa using h3)).2
      simpa [hε.ne'] using this
    obtain ⟨e0, e1⟩ := of_lift_mem_pair hmem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have hb : ∀ l, |ε * q l| ≤ ε := fun l => by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨hq.1 l, hq.2 l⟩)
    have key := h y hys (by rw [← e0]; simpa using hb 0) (by rw [← e1]; simpa using hb 1) s hs0
      (Or.inr ⟨hy, hs1⟩)
    have hmem' : g q ∈ pair y s := hmem
    rw [key, hg, Across.chart, e1] at hmem'
    obtain ⟨z, hz⟩ : ∃ z, ∀ l, A.coord (ε * q 2) (ε * q 3) (ver y) l = A.coord z 0 (ver y) l := by
      rcases Sym2.mem_iff.1 hmem' with h' | h'
      on_goal 1 => refine ⟨s, fun l => ?_⟩
      on_goal 2 => refine ⟨-s, fun l => ?_⟩
      all_goals
        have hl := lift_injective h'
        fin_cases l
        · simpa using congrFun hl 2
        · simpa using congrFun hl 3
    have h0 := hz 0
    have h1 := hz 1
    unfold Across.coord at h0 h1
    have hzq : ε * q 2 = z := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right A.indep)
      linear_combination A.e 1 * h0 - A.e 0 * h1
    rw [hzq] at h0 h1
    have : ε * q 3 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right A.indep
      linear_combination A.d 0 * h1 - A.d 1 * h0
    simpa [hε.ne'] using this
  have hside : x ∈ (facet.boundary 2).space → IsTwoSided polyhedron g := by
    intro hxB
    obtain ⟨x0, x1, x3⟩ := mem_space_facet.1 hx
    rw [Fin.sum_univ_four, x3] at x1
    have hsmall : ∀ l : Fin 4, ∀ᶠ δ in 𝓝[>] (0 : ℝ), x l = 0 ∨ δ < x l := fun l => by
      rcases (x0 l).eq_or_lt with h | h
      · exact Eventually.of_forall fun _ => Or.inl h.symm
      · filter_upwards [Ioo_mem_nhdsGT h] with δ hδ
        exact Or.inr hδ.2
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hsmall 0, hsmall 1, hsmall 2]
      with δ ⟨hδ, hδ1⟩ hx0 hx1 hx2
    let base : (Fin 4 → ℝ) → Fin 4 → ℝ := fun q =>
      lift ![hor x + ε * q 0, ver x + ε * q 1, 0, 0]
    have hcube : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → q ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun q hq => by
      have hl : ∀ l, -1 ≤ q l ∧ q l ≤ 1 := fun l =>
        abs_le.1 (((norm_le_pi_norm q l).trans hq).trans hδ1.le)
      exact ⟨fun l => (hl l).1, fun l => (hl l).2⟩
    have hbase : ∀ q, hor (base q) = hor x + ε * q 0 ∧ ver (base q) = ver x + ε * q 1 := fun q => by
      simp [base, hor, ver, lift_apply]
    have hnear : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → base q ∈ (facet.boundary 2).space →
        ∀ l, base q l = 0 → x l = 0 := by
      intro q hq hb l hl
      have ex := lift_coordinates hx
      have hq0 := abs_le.1 ((norm_le_pi_norm q 0).trans hq)
      have hq1 := abs_le.1 ((norm_le_pi_norm q 1).trans hq)
      fin_cases l
      · simp [base, lift_apply, hor] at hl ⊢
        exact hx0.resolve_right (by nlinarith)
      · simp [base, lift_apply, ver] at hl ⊢
        exact hx1.resolve_right (by nlinarith)
      · simp [base, lift_apply, hor, ver] at hl ⊢
        exact hx2.resolve_right (by nlinarith)
      · exact x3
    -- either side is made up of the points over the boundary
    have hiff : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → q 2 ≠ 0 →
        (g q ∈ polyhedron ↔ q 3 = 0 ∧ base q ∈ (facet.boundary 2).space) := by
      intro q hq h2
      refine ⟨fun hX => ⟨hplane q (hcube q hq) hX, ?_⟩, fun ⟨h3, hB⟩ => ?_⟩
      · rcases hX with hX | ⟨y, hy, s, -, hmem⟩
        · obtain ⟨e2, e3, -⟩ := lift_mem_facet_iff.1 hX
          exact absurd ((A.coord_eq_zero (by simpa using e2) (by simpa using e3)).1)
            (mul_ne_zero hε.ne' h2)
        · obtain ⟨e0, e1⟩ := of_lift_mem_pair hmem
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
          have : base q = y := by
            rw [← lift_coordinates (mem_space_boundary_facet.1 hy).1]
            simp only [base, ← e0, ← e1]
          rwa [this]
      have hq' := hcube q hq
      have hd : |hor (base q) - hor x| ≤ ε ∧ |ver (base q) - ver x| ≤ ε := by
        rw [(hbase q).1, (hbase q).2, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
          abs_of_pos hε]
        exact ⟨mul_le_of_le_one_right hε.le (abs_le.2 ⟨hq'.1 0, hq'.2 0⟩),
          mul_le_of_le_one_right hε.le (abs_le.2 ⟨hq'.1 1, hq'.2 1⟩)⟩
      have hs : |ε * q 2| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨hq'.1 2, hq'.2 2⟩)
      have hP := h _ (mem_space_boundary_facet.1 hB).1 hd.1 hd.2 _
        (abs_pos.2 (mul_ne_zero hε.ne' h2)) (Or.inl hs)
      refine Or.inr ⟨_, hB, |ε * q 2|, ⟨abs_nonneg _, hs.trans hε1⟩, ?_⟩
      rw [hP, (hbase q).1, (hbase q).2, Sym2.mem_iff]
      rcases abs_choice (ε * q 2) with e | e <;> rw [e] <;>
        simp [hg, Across.chart, h3, -map_add]
    let σ : ℝ → Set (Fin 4 → ℝ) := fun t => {q | ‖q‖ ≤ δ ∧ g q ∈ polyhedron ∧ 0 < t * q 2}
    have star : ∀ t : ℝ, t = 1 ∨ t = -1 → IsPreconnected (σ t) := by
      intro t ht
      let c : Fin 4 → ℝ := ![0, 0, t * (δ / 2), 0]
      have hc : ‖c‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).2 fun l => by
        rcases ht with rfl | rfl <;> fin_cases l <;> simp [c] <;>
          linarith [abs_of_pos hδ]
      have hc2 : 0 < t * c 2 := by rcases ht with rfl | rfl <;> simp [c, hδ]
      have hcb : base c = x := by simp [base, c, lift_coordinates hx]
      refine isPreconnected_of_forall c fun q hq => ⟨segment ℝ c q, ?_, left_mem_segment ℝ c q,
        right_mem_segment ℝ c q, (convex_segment c q).isPreconnected⟩
      obtain ⟨hqn, hqX, hq2⟩ := hq
      obtain ⟨h3, hB⟩ := (hiff q hqn (right_ne_zero_of_mul hq2.ne')).1 hqX
      obtain ⟨hBs, hB0⟩ := mem_space_boundary_facet.1 hB
      obtain ⟨y0, y1, y3⟩ := mem_space_facet.1 hBs
      rw [Fin.sum_univ_four, y3] at y1
      rintro _ ⟨u, w, hu, hw, huw, rfl⟩
      have hn : ‖u • c + w • q‖ ≤ δ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hw]
        nlinarith
      have h2 : 0 < t * (u • c + w • q) 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases hu.eq_or_lt with rfl | hu
        · obtain rfl : w = 1 := by linarith
          simpa using hq2
        · nlinarith [mul_pos hu hc2, mul_nonneg hw hq2.le]
      refine ⟨hn, (hiff _ hn (right_ne_zero_of_mul h2.ne')).2 ⟨by simp [c, h3], ?_⟩, h2⟩
      have e : base (u • c + w • q) = u • x + w • base q := by
        have ex := lift_coordinates hx
        conv_rhs => rw [← ex]
        obtain rfl : u = 1 - w := by linarith
        simp only [base, lift_apply]
        ext l
        fin_cases l <;> simp [c] <;> ring
      rw [e]
      refine mem_space_boundary_facet.2 ⟨mem_space_facet.2 ⟨fun l => ?_, ?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hu (x0 l)) (mul_nonneg hw (y0 l))
      · simp [Fin.sum_univ_four, x3, y3]
        linear_combination u * x1 + w * y1 + huw
      · simp [x3, y3]
      · rcases hB0 with e | e | e
        · left; simp [e, hnear q hqn hB 0 e]
        · right; left; simp [e, hnear q hqn hB 1 e]
        · right; right; simp [e, hnear q hqn hB 2 e]
    exact ⟨by simpa [σ] using star 1 (Or.inl rfl), by simpa [σ] using star (-1) (Or.inr rfl)⟩
  refine ⟨g, N, ε, a, fun y s => a y (-s), ⟨hPL, ?_, ?_, hg0, fun y hy => hy.1, ?_, injOn_id _,
    fun y hy => ⟨a y 0, hamem y hy 0 (by simp [hε.le]), ?_, hzero y hy⟩, hplane⟩,
    hside, hε, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact A.chart_mem_bigBox hε (by linarith) hu hv hq
  · exact mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
      (show id x ∈ interior (g '' Icc (-1) 1) from
        hg0 ▸ mem_interior_image_cube (Module.finrank_fin_fun ℝ) hPL))
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hε)] with y hy hd
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    exact ⟨hy, by simpa [hor] using (norm_le_pi_norm (y - x) 0).trans hd,
      by simpa [ver] using (norm_le_pi_norm (y - x) 1).trans hd⟩
  · simp [normalCoord, a, Complex.ext_iff]
  · have hc : Continuous fun z : (Fin 4 → ℝ) × ℝ => (a z.1 z.2, a z.1 (-z.2)) := by
      refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun l => ?_ <;>
        fin_cases l <;> simp [a, hor, ver] <;> fun_prop
    exact hc.continuousOn
  · intro y hy
    simp only [neg_zero]
    exact ⟨hamem y hy 0 (by simp [hε.le]), hamem y hy 0 (by simp [hε.le]), hzero y hy,
      hzero y hy⟩
  · intro y hy s hs
    have hs' : |s| ≤ ε := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    have hP := h y hy.1 hy.2.1 hy.2.2 s hs.1 (Or.inl hs.2)
    have hoff : y ∉ (facet.boundary 2).space →
        g (a y s) ∉ polyhedron ∧ g (a y (-s)) ∉ polyhedron := by
      intro hB
      constructor
      all_goals
        rw [hga]
        rintro (hX | ⟨z, hz, t, -, hmem⟩)
        · obtain ⟨e2, e3, -⟩ := lift_mem_facet_iff.1 hX
          have := (A.coord_eq_zero (by simpa using e2) (by simpa using e3)).1
          linarith [hs.1]
        · obtain ⟨e0, e1⟩ := of_lift_mem_pair hmem
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
          apply hB
          rw [← lift_coordinates hy.1, e0, e1,
            lift_coordinates (mem_space_boundary_facet.1 hz).1]
          exact hz
    refine ⟨hamem y hy s hs', hamem y hy (-s) (by rwa [abs_neg]), ?_, ?_, ?_, fun hB => ?_,
      fun hB => ⟨(hoff hB).1, (hoff hB).2, fun e => ?_⟩⟩
    · rw [hga, hga]; exact hP
    · simp [normalCoord, a, Complex.ext_iff, hs.1.ne', hε.ne']
    · simp [normalCoord, a, Complex.ext_iff, hs.1.ne', hε.ne']
    · have hmem : ∀ p ∈ pair y s, p ∈ polyhedron := fun p hp =>
        Or.inr ⟨y, hB, s, ⟨hs.1.le, hs.2.trans hε1⟩, hp⟩
      refine ⟨hmem _ ?_, hmem _ ?_, ?_⟩
      · rw [hga, hP]; exact Sym2.mem_mk_left _ _
      · rw [hga, hP]; exact Sym2.mem_mk_right _ _
      have : 0 < s / ε := div_pos hs.1 hε
      change s / ε * (-s / ε) < 0
      rw [neg_div]
      nlinarith
    · have h2 : s / ε = -s / ε := congrFun e 2
      rw [neg_div] at h2
      linarith [div_pos hs.1 hε]

/-- Away from the centre the pairs are push-offs. -/
theorem isPushOffAt {x : Fin 4 → ℝ} (hx : x ∈ facet.space)
    (hne : x ≠ ![1 / 3, 1 / 3, 1 / 3, 0]) :
    IsPushOffAt bigBox polyhedron facet.space (facet.boundary 2).space id pair x := by
  rcases lt_trichotomy (hor x) 0 with hu | hu | hu
  · refine isPushOffAt_of_across ⟨![-1, 0], ![1, 1], 1, by simp, fun l => by fin_cases l <;> simp,
      fun l => by fin_cases l <;> simp, Or.inr rfl⟩ hx (ε := min (-hor x / 2) (1 / 16))
      (lt_min (by linarith) (by norm_num)) (min_le_right _ _) fun y _ h1 _ s hs _ => ?_
    have hn : ¬0 ≤ hor y := by
      have := (abs_le.1 h1).2; have := min_le_left (-hor x / 2) (1 / 16); linarith
    unfold pair Across.coord
    simp [hn, crease_neg, crease_eq_turn hs]
    ring_nf
    simp
  · have hv : ver x ≠ 0 := fun h => hne (by
      conv_lhs => rw [← lift_coordinates hx]
      rw [lift_apply, hu, h]
      ext l; fin_cases l <;> simp)
    rcases hv.lt_or_gt with hv | hv
    · refine isPushOffAt_of_across ⟨![1, 0], ![0, 1], 0, by simp,
        fun l => by fin_cases l <;> simp, fun l => by fin_cases l <;> simp, Or.inl rfl⟩ hx
        (ε := min (-ver x / 2) (1 / 16)) (lt_min (by linarith) (by norm_num)) (min_le_right _ _)
        fun y _ _ h2 s hs _ => ?_
      rw [pair_of_ver_nonpos (by
        have := (abs_le.1 h2).2; have := min_le_left (-ver x / 2) (1 / 16); linarith)]
      unfold Across.coord
      simp
    · refine isPushOffAt_of_across ⟨![0, 1], ![1, 0], 0, by simp,
        fun l => by fin_cases l <;> simp, fun l => by fin_cases l <;> simp, Or.inl rfl⟩ hx
        (ε := min (ver x / 2) (1 / 16)) (lt_min (by linarith) (by norm_num)) (min_le_right _ _)
        fun y _ h1 h2 s hs hs' => ?_
      have := (abs_le.1 h2).1
      have := min_le_left (ver x / 2) (1 / 16)
      have := min_le_right (ver x / 2) (1 / 16)
      have hle : s ≤ ver y := by
        rcases hs' with hs' | ⟨hB, hs'⟩
        · linarith
        · have h1' : |hor y| ≤ 1 / 8 := by rw [hu, sub_zero] at h1; linarith
          have := boundary_far hB h1'
          rw [abs_of_pos (by linarith)] at this
          linarith
      rw [pair_of_le_ver hs.le hle]
      unfold Across.coord
      simp
  · refine isPushOffAt_of_across ⟨![1, 0], ![-1, 1], 1, by simp, fun l => by fin_cases l <;> simp,
      fun l => by fin_cases l <;> simp, Or.inr rfl⟩ hx (ε := min (hor x / 2) (1 / 16))
      (lt_min (by linarith) (by norm_num)) (min_le_right _ _) fun y _ h1 _ s hs _ => ?_
    have hn : 0 ≤ hor y := by
      have := (abs_le.1 h1).1; have := min_le_left (hor x / 2) (1 / 16); linarith
    unfold pair Across.coord
    simp [hn, crease_neg, crease_eq_turn hs]
    ring_nf
    simp

/-! ### The index at the centre -/

/-- The chart at the centre, narrow along the triangle so that it misses the band. -/
def near : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  let p : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun l => LinearMap.proj l
  lift.comp (LinearMap.pi ![(1 / 8 : ℝ) • p 0, (1 / 8 : ℝ) • p 1, p 2, p 3]).toAffineMap

theorem near_apply (q : Fin 4 → ℝ) : near q = lift ![q 0 / 8, q 1 / 8, q 2, q 3] := by
  simp only [near, AffineMap.comp_apply]
  congr 1
  ext l; fin_cases l <;> simp <;> ring

theorem near_injective : Function.Injective near := fun p q h => by
  rw [near_apply, near_apply] at h
  have h := lift_injective h
  ext l
  fin_cases l
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2
  · simpa using congrFun h 3

theorem rowsDet_near (p : Fin 5 → Fin 4 → ℝ) :
    rowsDet (fun i => near (p i)) = 3 / 64 * rowsDet p := by
  have hT : (!![1, 1 / 3, 1 / 3, 1 / 3, 0; 0, 1 / 8, 0, -1 / 8, 0; 0, 0, 1 / 8, -1 / 8, 0;
      0, 1, 1, 1, 0; 0, 0, 0, 0, 1] : Matrix (Fin 5) (Fin 5) ℝ).det = 3 / 64 := by
    simp [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  rw [rowsDet, rowsDet, ← hT, mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  have key : ∀ x : Fin 4 → ℝ, (Fin.cons 1 x : Fin 5 → ℝ) = ![1, x 0, x 1, x 2, x 3] := fun x => by
    ext l; fin_cases l <;> rfl
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five, near_apply, lift_apply, key] <;> ring

theorem isPositiveCube_near (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (h : near '' Icc (-1) 1 ⊆ W.space) : (euclideanOrientation W).IsPositiveCube near :=
  isPositiveCube_of_rowsDet hWf
    (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) near near_injective.injOn) h
    (by norm_num) rowsDet_near

/-- The lines turn by half a turn: the index at the centre is one half. -/
theorem hasIndexAt (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = bigBox) :
    HasIndexAt (euclideanOrientation W) polyhedron facet.space (facet.boundary 2).space id pair
      {![1 / 3, 1 / 3, 1 / 3, 0]} ![1 / 3, 1 / 3, 1 / 3, 0] (1 / 2) := by
  have hbox : near '' Icc (-1) 1 ⊆ W.space := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hW, near_apply]
    have h : ∀ l, |q l| ≤ 1 := fun l => abs_le.2 ⟨hq.1 l, hq.2 l⟩
    refine lift_mem_bigBox fun l => ?_
    fin_cases l <;> simp [abs_div] <;> linarith [h 0, h 1, h 2, h 3]
  have hc : near (0 : Fin 4 → ℝ) = ![1 / 3, 1 / 3, 1 / 3, 0] := by
    rw [near_apply, lift_apply]; ext l; fin_cases l <;> simp
  have hPL : IsPLEmbeddingOn (Icc (-1) 1) near :=
    isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) near near_injective.injOn
  let N := {y | y ∈ facet.space ∧ |hor y| ≤ 1 / 8 ∧ |ver y| ≤ 1 / 8}
  refine ⟨near, N, 1, ⟨hPL, hbox, ?_, hc, fun y hy => hy.1, ?_,
    injOn_id _, fun y hy => ⟨![8 * hor y, 8 * ver y, 0, 0], ?_,
      by simp [normalCoord, Complex.ext_iff], ?_⟩, ?_⟩,
    isPositiveCube_near W hWf hbox, ⟨one_pos, le_rfl⟩,
    fun y hy => ⟨fun hB => (boundary_far hB hy.2.1).not_ge hy.2.2, Finset.mem_singleton.1⟩, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
      (show id _ ∈ interior (near '' Icc (-1) 1) from
        hc ▸ mem_interior_image_cube (Module.finrank_fin_fun ℝ) hPL))
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 1 / 8 by norm_num))] with y hy hd
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    exact ⟨hy, by simpa [hor] using (norm_le_pi_norm (y - _) 0).trans hd,
      by simpa [ver] using (norm_le_pi_norm (y - _) 1).trans hd⟩
  · have := abs_le.1 hy.2.1
    have := abs_le.1 hy.2.2
    constructor <;> intro l <;> fin_cases l <;> simp <;> linarith
  · rw [near_apply, ← lift_coordinates hy.1]
    simp [lift_coordinates hy.1]
  · intro q hq hX
    rw [near_apply] at hX
    rcases hX with hX | ⟨y, hy, s, -, hmem⟩
    · exact (lift_mem_facet_iff.1 hX).2.1
    obtain ⟨e0, e1⟩ := of_lift_mem_pair hmem
    have h : ∀ l, |q l / 8| ≤ 1 / 8 := fun l => by
      rw [abs_div]; simp; linarith [abs_le.2 (show -1 ≤ q l ∧ q l ≤ 1 from ⟨hq.1 l, hq.2 l⟩)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    exact absurd (e1 ▸ h 1) (not_le.2 (boundary_far hy (e0 ▸ h 0)))
  · intro q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    have h0 := abs_le.1 ((Complex.abs_re_le_norm q).trans hq)
    have h1 := abs_le.1 ((Complex.abs_im_le_norm q).trans hq)
    refine ⟨lift ![q.re / 8, q.im / 8, 0, 0], ⟨lift_mem_facet_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
      ?_⟩
    any_goals simp [near_apply, hor, ver, lift_apply]
    all_goals first | linarith | (rw [abs_le]; constructor <;> linarith)
  rintro r ⟨hr0, hr1⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < r / 16 by positivity)] with s hs
  have hs0 : 0 < s := hs.1
  let U : ℝ → ℝ := fun t => r / 8 * Real.cos (2 * Real.pi * t)
  let V : ℝ → ℝ := fun t => r / 8 * Real.sin (2 * Real.pi * t)
  let τ : ℝ → ℝ := fun t => turn (V t) s
  let A : ℝ → ℝ := fun t => if t ≤ 1 / 4 then s - τ t else τ t - s
  let ρ : ℝ → ℝ := fun t => Real.sqrt (A t ^ 2 + τ t ^ 2)
  have hτc : Continuous τ := continuous_const.max
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).min
      continuous_const)
  have hquarter : τ (1 / 4) = s := by
    have : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp only [τ, V, turn, this, mul_one]
    rw [min_eq_right (by linarith [hs.2]), max_eq_right hs0.le]
  have hAc : Continuous A := by
    refine Continuous.if_le (continuous_const.sub hτc) (hτc.sub continuous_const) continuous_id
      continuous_const fun t ht => ?_
    rw [show t = 1 / 4 from ht, hquarter, sub_self]
  have hτm : ∀ t, 0 ≤ τ t ∧ τ t ≤ s := fun t => turn_mem hs0.le _
  have hsum : ∀ t, 0 < A t ^ 2 + τ t ^ 2 := fun t => by
    obtain ⟨h0, h1⟩ := hτm t
    rcases h0.eq_or_lt with h | h
    · simp only [A, ← h]; split_ifs <;> simp <;> positivity
    · positivity
  have hρ : ∀ t, 0 < ρ t := fun t => Real.sqrt_pos.2 (hsum t)
  have hρc : Continuous ρ := ((hAc.pow 2).add (hτc.pow 2)).sqrt
  let φ : ℝ → ℝ := fun t => Real.arccos (A t / ρ t)
  have hφc : Continuous φ := Real.continuous_arccos.comp (hAc.div hρc fun t => (hρ t).ne')
  have hUVb : ∀ t, |U t| ≤ 1 / 8 ∧ |V t| ≤ 1 / 8 := fun t => by
    constructor <;> simp only [U, V, abs_mul] <;> rw [abs_of_pos (by positivity : 0 < r / 8)]
    · nlinarith [Real.abs_cos_le_one (2 * Real.pi * t)]
    · nlinarith [Real.abs_sin_le_one (2 * Real.pi * t)]
  let C : ℝ → ℝ := fun t => r * Real.cos (2 * Real.pi * t)
  let S : ℝ → ℝ := fun t => r * Real.sin (2 * Real.pi * t)
  refine ⟨fun t => lift ![U t, V t, 0, 0], fun t => ![C t, S t, A t, τ t],
    fun t => ![C t, S t, -A t, -τ t], fun t => Real.pi + 2 * φ t, ?_, ?_,
    (continuous_const.add (continuous_const.mul hφc)).continuousOn, ?_, fun t ht => ?_⟩
  · refine (continuous_pi fun l => ?_).continuousOn
    fin_cases l <;> simp [C, S] <;> first | exact hAc | exact hτc | fun_prop
  · refine (continuous_pi fun l => ?_).continuousOn
    fin_cases l <;> simp [C, S] <;> first | exact hAc.neg | exact hτc.neg | fun_prop
  · have hV0 : τ 0 = 0 ∧ τ 1 = 0 := by simp [τ, V, turn, hs0.le]
    have e0 : A 0 / ρ 0 = 1 := by
      simp only [ρ, A, hV0.1]
      rw [if_pos (by norm_num), sub_zero]
      simp [Real.sqrt_sq hs0.le, hs0.ne']
    have e1 : A 1 / ρ 1 = -1 := by
      simp only [ρ, A, hV0.2]
      rw [if_neg (by norm_num), zero_sub]
      simp [Real.sqrt_sq hs0.le, hs0.ne']
    simp only [φ, e0, e1, Real.arccos_one, Real.arccos_neg_one]
    ring
  obtain ⟨hU, hV⟩ := hUVb t
  have hU' := abs_le.1 hU
  have hV' := abs_le.1 hV
  obtain ⟨hτ0, hτ1⟩ := hτm t
  have hAs : |A t| ≤ s := by
    simp only [A]; split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hy : lift ![U t, V t, 0, 0] ∈ facet.space :=
    lift_mem_facet_iff.2 ⟨by simp, by simp, by simp; linarith, by simp; linarith,
      by simp; linarith⟩
  have hhv : hor (lift ![U t, V t, 0, 0]) = U t ∧ ver (lift ![U t, V t, 0, 0]) = V t := by
    simp [hor, ver, lift_apply]
  have hC := abs_le.1 (show |C t| ≤ 1 by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_one₀ hr1 (abs_nonneg _) (Real.abs_cos_le_one _))
  have hS := abs_le.1 (show |S t| ≤ 1 by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_one₀ hr1 (abs_nonneg _) (Real.abs_sin_le_one _))
  have hmem : ∀ σ : ℝ, |σ| = 1 → ![C t, S t, σ * A t, σ * τ t] ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
    intro σ hσ
    have a1 := abs_le.1 (show |σ * A t| ≤ 1 by rw [abs_mul, hσ]; linarith [hs.2])
    have a2 := abs_le.1 (show |σ * τ t| ≤ 1 by
      rw [abs_mul, hσ, abs_of_nonneg hτ0]; linarith [hs.2])
    constructor <;> intro l <;> fin_cases l <;> simp [C, S] <;> linarith [a1.1, a1.2, a2.1, a2.2, hC.1, hC.2, hS.1, hS.2]
  have ha : normalCoord ![C t, S t, A t, τ t] =
      (ρ t : ℂ) * Complex.exp ((φ t : ℝ) * Complex.I) := by
    have hlo : -1 ≤ A t / ρ t ∧ A t / ρ t ≤ 1 := abs_le.1 (by
      rw [abs_div, abs_of_pos (hρ t), div_le_one (hρ t)]
      exact Real.abs_le_sqrt (by nlinarith))
    have hcos : Real.cos (φ t) = A t / ρ t := Real.cos_arccos hlo.1 hlo.2
    have hsin : Real.sin (φ t) = τ t / ρ t := by
      rw [Real.sin_arccos, Real.sqrt_eq_iff_eq_sq (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2
        (abs_le.2 hlo))) (div_nonneg hτ0 (hρ t).le), div_pow, div_pow,
        Real.sq_sqrt (hsum t).le]
      field_simp [(hsum t).ne']
      ring
    apply Complex.ext <;> simp [normalCoord, Complex.exp_re, Complex.exp_im, hcos, hsin,
      mul_div_cancel₀ _ (hρ t).ne']
  have hb : normalCoord ![C t, S t, -A t, -τ t] = -normalCoord ![C t, S t, A t, τ t] := by
    apply Complex.ext <;> simp [normalCoord]
  refine ⟨⟨hy, hhv.1.symm ▸ hU, hhv.2.symm ▸ hV⟩, ?_, by simpa using hmem 1 abs_one, by simpa using hmem (-1) (by simp), ?_, ?_, ?_⟩
  · simp [U, V, near_apply]
    ring_nf
  · have e : ∀ A B, near ![C t, S t, A, B] = lift ![U t, V t, A, B] := fun A B => by
      rw [near_apply]; simp [C, S, U, V]; ring_nf
    rw [pair, hhv.1, hhv.2, e, e]
    by_cases h1 : t ≤ 1 / 4
    · have : 0 ≤ U t := mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos]⟩)
      rw [if_pos this]
      simp only [A, τ, if_pos h1]
    · by_cases h2 : t < 3 / 4
      · have : U t < 0 := mul_neg_of_pos_of_neg (by positivity) (Real.cos_neg_of_pi_div_two_lt_of_lt
          (by nlinarith [Real.pi_pos, not_le.1 h1]) (by nlinarith [Real.pi_pos]))
        rw [if_neg (not_le.2 this)]
        simp only [A, τ, if_neg h1]
      · have hV0 : V t ≤ 0 := by
          refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, ht.2])
            (by nlinarith [Real.pi_pos, not_lt.1 h2])
        have hU0 : 0 ≤ U t := by
          refine mul_nonneg (by positivity) ?_
          rw [← Real.cos_sub_two_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, not_lt.1 h2],
            by nlinarith [Real.pi_pos, ht.2]⟩
        have ht0 : turn (V t) s = 0 := max_eq_left ((min_le_left _ _).trans hV0)
        rw [if_pos hU0, Sym2.eq_swap]
        simp only [A, τ, if_neg h1, ht0]
        simp
  · rw [hb, ha]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ t).ne') (Complex.exp_ne_zero _))
      (neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ t).ne') (Complex.exp_ne_zero _)))
  · have e : normalCoord ![C t, S t, A t, τ t] * normalCoord ![C t, S t, -A t, -τ t] =
        ((ρ t ^ 2 : ℝ) : ℂ) * Complex.exp ((Real.pi + 2 * φ t : ℝ) * Complex.I) := by
      rw [hb, ha, show ((Real.pi + 2 * φ t : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I +
        ((φ t : ℝ) * Complex.I + (φ t : ℝ) * Complex.I) by push_cast; ring, Complex.exp_add,
        Complex.exp_add, Complex.exp_pi_mul_I]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### The region -/

/-- The open set that meets the polyhedron in the inner triangle: the three coordinates stay
positive after projection to the plane of the triangle. -/
def around : Set (Fin 4 → ℝ) :=
  {p | ∀ l : Fin 3, (p 0 + p 1 + p 2 - 1) / 3 < p l.castSucc}

theorem isOpen_around : IsOpen around := by
  rw [around, ofPred_forall]
  exact isOpen_iInter_of_finite fun l => isOpen_lt
    (f := fun p : Fin 4 → ℝ => (p 0 + p 1 + p 2 - 1) / 3) (g := fun p => p l.castSucc)
    (by fun_prop) (continuous_apply _)

theorem polyhedron_inter_around : polyhedron ∩ around ⊆ inner := by
  rintro p ⟨hp | ⟨y, hy, s, -, hmem⟩, ha⟩
  · obtain ⟨-, hs, h3⟩ := mem_space_facet.1 hp
    rw [Fin.sum_univ_four, h3] at hs
    exact ⟨hp, by have := ha 0; simp at this; linarith, by have := ha 1; simp at this; linarith,
      by have := ha 2; simp at this; linarith⟩
  exfalso
  obtain ⟨hys, hb⟩ := mem_space_boundary_facet.1 hy
  obtain ⟨-, hs, h3⟩ := mem_space_facet.1 hys
  rw [Fin.sum_univ_four, h3] at hs
  obtain ⟨A, B, rfl⟩ : ∃ A B, p = lift ![hor y, ver y, A, B] := by
    rcases Sym2.mem_iff.1 hmem with h | h <;> exact ⟨_, _, h⟩
  rw [around] at ha
  simp only [mem_ofPred_eq, lift_apply, hor, ver] at ha
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2
  simp at a0 a1 a2
  rcases hb with hb | hb | hb <;> linarith

theorem inner_subset_around : inner ⊆ around := by
  rintro y ⟨hy, h0, h1, h2⟩ l
  obtain ⟨-, hs, h3⟩ := mem_space_facet.1 hy
  rw [Fin.sum_univ_four, h3] at hs
  fin_cases l <;> simp <;> linarith

theorem inner_subset_discPoints : inner ⊆ discPoints polyhedron := by
  rintro y hy
  obtain ⟨hyX, y0, y1, y2⟩ := id hy
  refine ⟨Or.inl hyX, ?_⟩
  set e := min (y 0) (min (y 1) (y 2)) / 3 with he
  have he0 : 0 < e := div_pos (lt_min y0 (lt_min y1 y2)) three_pos
  have hb0 : 3 * e ≤ y 0 := by
    rw [he, mul_div_cancel₀ _ three_ne_zero]; exact min_le_left _ _
  have hb1 : 3 * e ≤ y 1 := by
    rw [he, mul_div_cancel₀ _ three_ne_zero]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : 3 * e ≤ y 2 := by
    rw [he, mul_div_cancel₀ _ three_ne_zero]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨-, hs, h3⟩ := mem_space_facet.1 hyX
  rw [Fin.sum_univ_four, h3] at hs
  have hinj : InjOn (flat e (hor y) (ver y)) disc := fun z hz w hw h => by
    rw [flat_apply, flat_apply] at h
    have h := lift_injective h
    ext l
    fin_cases l
    · simpa [he0.ne'] using congrFun h 0
    · simpa [he0.ne'] using congrFun h 1
    · exact hz.1.trans hw.1.symm
  refine ⟨flat e (hor y) (ver y),
    isPLEmbeddingOn_affine SimplePolyhedronSanity.isCompactPolyhedron_disc _ hinj, ?_, ?_, ?_⟩
  · rw [flat_apply]; simpa using lift_coordinates hyX
  · rintro _ ⟨z, ⟨-, hz0, hz1⟩, rfl⟩
    left
    rw [flat_apply, lift_mem_facet_iff]
    have h00 := abs_le.1 hz0
    have h11 := abs_le.1 hz1
    simp only [hor, ver, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> nlinarith
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_around.mem_nhds (inner_subset_around hy)),
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds y he0)] with w hwX hwa hwd
    have hw : w ∈ facet.space := (polyhedron_inter_around ⟨hwX, hwa⟩).1
    rw [Metric.mem_closedBall, dist_eq_norm] at hwd
    have hd : ∀ l, |w l - y l| ≤ e := fun l => (norm_le_pi_norm (w - y) l).trans hwd
    refine ⟨![(w 0 - y 0) / e, (w 1 - y 1) / e, 0], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simpa [abs_div, abs_of_pos he0, div_le_one he0] using hd 0
    · simpa [abs_div, abs_of_pos he0, div_le_one he0] using hd 1
    · rw [flat_apply]
      convert lift_coordinates hw using 2
      ext l
      fin_cases l <;> simp [hor, ver, mul_div_cancel₀, he0.ne']

/-- Along the boundary the band and the triangle meet in a singular set. -/
theorem notMem_discPoints_boundary {y : Fin 4 → ℝ} (hy : y ∈ (facet.boundary 2).space) :
    y ∉ discPoints polyhedron := by
  obtain ⟨hys, hb⟩ := mem_space_boundary_facet.1 hy
  obtain ⟨hy0, hy1, hy3⟩ := mem_space_facet.1 hys
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, y k.castSucc = 0 := by
    rcases hb with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  refine notMem_discPoints_of_branching fun V hV => ?_
  let m : Fin 4 → ℝ := fun l => if l = k.castSucc ∨ l = 3 then 0 else 1 / 2
  let d : Fin 4 → ℝ := fun l =>
    if l = k.castSucc ∨ l = 3 then 0 else if l = (k + 1).castSucc then 1 else -1
  let q : ℝ → Fin 4 → ℝ := fun t => (1 - t) • y + t • m
  have hqc : Continuous q := by fun_prop
  have hvm : ver m ≠ 0 := by
    fin_cases k <;> simp [ver, m] <;> norm_num
  have hvq : ∀ t, ver (q t) = (1 - t) * ver y + t * ver m := fun t => by
    simp [ver, q]; ring
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ver (q t) ≠ 0 := by
    by_cases hv : ver y = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hvq, hv, mul_zero, zero_add]
      exact mul_ne_zero (ne_of_gt ht) hvm
    · have hc : Continuous fun t => ver (q t) := by
        simp only [hvq]; fun_prop
      exact (hc.continuousAt.eventually_ne (by simpa [hvq] using hv)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t, ⟨htv, htV⟩, ht0, ht1⟩ := Filter.nonempty_of_mem (inter_mem
    (inter_mem hev (mem_nhdsWithin_of_mem_nhds (hqc.continuousAt.preimage_mem_nhds
      (show V ∈ 𝓝 (q 0) by simpa [q] using hV)))) (Ioc_mem_nhdsGT one_pos))
  set p := q t with hp
  have hm : ∑ l, m l = 1 ∧ ∑ l, d l = 0 ∧ m 3 = 0 ∧ d 3 = 0 := by
    fin_cases k <;> simp [m, d, Fin.sum_univ_four] <;> norm_num
  have hp1 : ∑ l, p l = 1 := by
    simp [hp, q, Finset.sum_add_distrib, ← Finset.mul_sum, hy1, hm.1]
  have hpz : p k.castSucc = 0 ∧ p 3 = 0 := by simp [hp, q, hk, hy3, m]
  have hpl : ∀ l, ¬(l = k.castSucc ∨ l = 3) → t / 2 ≤ p l := fun l hl => by
    simp only [hp, q, m, Pi.add_apply, Pi.smul_apply, if_neg hl, smul_eq_mul]
    nlinarith [hy0 l]
  have hv0 : 0 < |ver p| := abs_pos.2 htv
  set r := min (t / 4) (|ver p| / 4) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  set c := min (1 / 16) (|ver p| / 2) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (by linarith)
  let side : ℝ → Fin 4 → ℝ := fun a => p + (r * a) • d
  have hdle : ∀ l, |d l| ≤ 1 := fun l => by simp only [d]; split_ifs <;> simp
  have hside : ∀ a ∈ Icc (-1 : ℝ) 1,
      side a ∈ (facet.boundary 2).space ∧ |ver (side a) - ver p| ≤ |ver p| / 4 := fun a ha => by
    have hra : |r * a| ≤ r := by
      rw [abs_mul, abs_of_pos hr0]; exact mul_le_of_le_one_right hr0.le (abs_le.2 ha)
    have hb : ∀ l, |r * a * d l| ≤ r := fun l => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hdle l)).trans hra
    refine ⟨mem_space_boundary_facet.2 ⟨mem_space_facet.2 ⟨fun l => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases hl : l = k.castSucc ∨ l = 3
      · have hd : d l = 0 := by simp [d, hl]
        rcases hl with rfl | rfl <;> simp [side, hd, hpz]
      · simp [side]
        linarith [hpl l hl, (abs_le.1 (hb l)).1, min_le_left (t / 4) (|ver p| / 4)]
    · simp [side, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hm.2.1]
    · simp [side, hpz, hm.2.2.2]
    · have : side a k.castSucc = 0 := by simp [side, hpz, d]
      fin_cases k
      exacts [Or.inl this, Or.inr (Or.inl this), Or.inr (Or.inr this)]
    · have e : ver (side a) - ver p = r * a * d 1 := by simp [ver, side]
      rw [e]
      exact (hb 1).trans (min_le_right _ _)
  let w : ℝ → Fin 2 → ℝ := fun z => if ver p < 0 then ![z, 0] else ![0, z]
  let φ : (Fin 2 → ℝ) → Fin 4 → ℝ := fun u =>
    lift ![hor (side (u 0)), ver (side (u 0)), w (c * u 1) 0, w (c * u 1) 1]
  have hφc : Continuous φ := by
    refine lift.continuous_of_finiteDimensional.comp (continuous_pi fun l => ?_)
    have hw : ∀ i, Continuous fun z => w z i := fun i => by
      simp only [w]
      split_ifs <;> fin_cases i <;> simp <;> fun_prop
    have hw' := fun i => (hw i).comp (show Continuous fun u : Fin 2 → ℝ => c * u 1 by fun_prop)
    fin_cases l
    · simp [side, hor]; fun_prop
    · simp [side, ver]; fun_prop
    · simpa [Function.comp_def] using hw' 0
    · simpa [Function.comp_def] using hw' 1
  have hI : ∀ u ∈ Icc (-1 : Fin 2 → ℝ) 1, u 0 ∈ Icc (-1 : ℝ) 1 ∧ |c * u 1| ≤ c := fun u hu =>
    ⟨⟨hu.1 0, hu.2 0⟩, by
      rw [abs_mul, abs_of_pos hc0]
      exact mul_le_of_le_one_right hc0.le (abs_le.2 ⟨hu.1 1, hu.2 1⟩)⟩
  have hk1 : (k + 1).castSucc ≠ k.castSucc ∧ (k + 1).castSucc ≠ (3 : Fin 4) := by
    fin_cases k <;> decide
  refine ⟨φ, hφc.continuousOn, fun u hu v hv e => ?_, fun u hu => Or.inr ?_, ?_, ?_⟩
  · have e := lift_injective e
    have ew : c * u 1 = c * v 1 := by
      by_cases h : ver p < 0
      · simpa [w, h] using congrFun e 2
      · simpa [w, h] using congrFun e 3
    have es : side (u 0) = side (v 0) := by
      have e0 : hor (side (u 0)) = hor (side (v 0)) := by simpa using congrFun e 0
      have e1 : ver (side (u 0)) = ver (side (v 0)) := by simpa using congrFun e 1
      rw [← lift_coordinates (mem_space_boundary_facet.1 (hside _ (hI u hu).1).1).1,
        ← lift_coordinates (mem_space_boundary_facet.1 (hside _ (hI v hv).1).1).1, e0, e1]
    have e00 : u 0 = v 0 := by
      simpa [side, d, hk1, hr0.ne'] using congrFun es (k + 1).castSucc
    ext l
    fin_cases l
    · exact e00
    · exact mul_left_cancel₀ hc0.ne' ew
  · obtain ⟨hS, hSv⟩ := hside _ (hI u hu).1
    obtain ⟨hSv0, hSv1⟩ := abs_le.1 hSv
    have hz := (hI u hu).2
    refine ⟨_, hS, |c * u 1|, ⟨abs_nonneg _, hz.trans (min_le_left _ _)⟩, ?_⟩
    rcases lt_or_ge (ver p) 0 with h | h
    · rw [abs_of_neg h] at hSv1
      rw [pair_of_ver_nonpos (by linarith), Sym2.mem_iff]
      rcases abs_choice (c * u 1) with e | e <;> rw [e] <;> simp [φ, w, h]
    · rw [abs_of_nonneg h] at hSv0
      have hle : |c * u 1| ≤ ver (side (u 0)) := by
        linarith [hz, (min_le_right (1 / 16) (|ver p| / 2)), abs_of_nonneg h]
      rw [pair_of_le_ver (abs_nonneg _) hle, Sym2.mem_iff]
      rcases abs_choice (c * u 1) with e | e <;> rw [e] <;> simp [φ, w, not_lt.2 h]
  · have : φ 0 = p := by
      have hp' : side 0 = p := by simp [side]
      have hps := (mem_space_boundary_facet.1 (hside 0 ⟨by simp, by simp⟩).1).1
      rw [hp'] at hps
      simpa [φ, hp', w] using lift_coordinates hps
    rwa [this]
  · have hp' : side 0 = p := by simp [side]
    have hps := hp' ▸ (mem_space_boundary_facet.1 (hside 0 ⟨by simp, by simp⟩).1).1
    have : φ 0 = p := by simpa [φ, hp', w] using lift_coordinates hps
    rw [this]
    let o : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]
    refine mem_closure_of_tendsto (f := fun r : ℝ => (1 - r) • p + r • o)
      (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have hcl : Continuous fun r : ℝ => (1 - r) • p + r • o := by fun_prop
      simpa using (hcl.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT one_pos] with a ha
    obtain ⟨n0, n1, n3⟩ := mem_space_facet.1 hps
    have hin : (1 - a) • p + a • o ∈ inner := by
      have := n0 0; have := n0 1; have := n0 2
      have := mul_nonneg (sub_nonneg.2 ha.2.le) (n0 0)
      have := mul_nonneg (sub_nonneg.2 ha.2.le) (n0 1)
      have := mul_nonneg (sub_nonneg.2 ha.2.le) (n0 2)
      refine ⟨mem_space_facet.2 ⟨fun l => ?_, ?_, by simp [o, n3]⟩, ?_, ?_, ?_⟩
      · fin_cases l <;> simp [o, n3] <;> linarith [ha.1]
      · simp [o, Finset.sum_add_distrib, ← Finset.mul_sum, n1, Fin.sum_univ_four]; ring
      all_goals simp [o]; linarith [ha.1]
    refine ⟨Or.inl hin.1, fun ⟨u, hu, hue⟩ => ?_⟩
    obtain ⟨hS, -⟩ := hside _ (hI u hu).1
    rw [← lift_coordinates hin.1] at hue
    have hue := lift_injective hue
    have e0 : hor (side (u 0)) = hor ((1 - a) • p + a • o) := by simpa using congrFun hue 0
    have e1 : ver (side (u 0)) = ver ((1 - a) • p + a • o) := by simpa using congrFun hue 1
    have es : side (u 0) = (1 - a) • p + a • o := by
      rw [← lift_coordinates hin.1, ← lift_coordinates (mem_space_boundary_facet.1 hS).1, e0, e1]
    exact (inner_eq.le hin).2 (es ▸ hS)

/-- The inner points are a region of the polyhedron. -/
theorem regionAt_polyhedron {x : Fin 4 → ℝ} (hx : x ∈ inner) : regionAt polyhedron x = inner :=
  regionAt_eq convex_inner.isPreconnected hx inner_subset_discPoints isOpen_around
    (isCompact_space_of_finite_faces (finite_faces _)).isClosed inner_subset_around
    (fun _ h => h.1) (fun _ h => polyhedron_inter_around ⟨h.1.1, h.2⟩)
    fun _ h => inner_eq.ge ⟨h.2, fun hb => notMem_discPoints_boundary hb h.1⟩

/-- The line field on the region of the triangle. -/
def lineField (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = bigBox) :
    RegionLineField (euclideanOrientation W) polyhedron inner where
  ambientDim := 4
  surface := facet
  map := id
  singular := {![1 / 3, 1 / 3, 1 / 3, 0]}
  pair := pair
  index _ := 1 / 2
  surface_manifold := isCombinatorialManifold_facet
  map_isPL := isPLMap_of_eqOn_cells facet (finite_faces _) id fun _ _ =>
    ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩
  map_immersive _ _ := ⟨_, self_mem_nhdsWithin, injOn_id _⟩
  map_interior := inner_eq ▸ bijOn_id _
  map_boundary y hy := ⟨Or.inl (mem_space_boundary_facet.1 hy).1, notMem_discPoints_boundary hy⟩
  singular_interior y hy := inner_eq.le (by
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
    exact hy ▸ centre_mem_inner)
  isPushOffAt y hy hs := hW ▸ isPushOffAt hy (by simpa using hs)
  hasIndexAt y hy := by
    rw [Finset.mem_singleton.1 hy]
    exact hasIndexAt W hWf hW

theorem gleam_lineField (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hWf : W.faces.Finite)
    (hW : W.space = bigBox) :
    (lineField W hWf hW).gleam = 1 / 2 :=
  Finset.sum_singleton _ _

theorem exists_space_eq_bigBox :
    ∃ W : SimplicialComplex ℝ (Fin 4 → ℝ), W.faces.Finite ∧ W.space = bigBox := by
  obtain ⟨T, hTf, hT, -⟩ := exists_space_eq_Icc (fun _ : Fin 4 => (-4 : ℝ)) (fun _ => 4)
    (L := ∅) finite_empty
  exact ⟨T, hTf, hT⟩

end Geometry.SimplicialComplex.HalfTurnTriangle
