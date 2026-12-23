/-
Points of the tubes and of the arcs over the centre of the square.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Points of tubes and arcs over the centre of the square

The figures of the structure morphisms of the category of ribbon diagrams over the square are
tubes of objects carried along paths of blocks, and arcs.  This file reads off, for an object
with one point, the points of such a figure: where they lie, which way the ribbon runs through
them (the sign of the height of the tangent vector) and how the framing has turned.

## Main statements

* `RibbonGraphB.Boundary.of_mem_tubeFigure_single`,
  `RibbonGraphB.Boundary.exists_mem_tubeFigure_single`: the points of the tube of an object with
  one point.
* `RibbonGraphB.Block.cross_app_centre_fst`: in the middle of a crossing the block that crosses
  through the front half is in front.
* `RibbonGraphB.Block.fullTurn_lin_snd_nonneg`, `RibbonGraphB.Block.exists_fullTurn_lin_snd_pos`:
  in its first half a full turn turns the first coordinate direction towards the second.
* `RibbonGraphB.of_mem_arcFigure_centre`: the points of the arc over the centre of the square.
-/

open CategoryTheory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- A smooth step takes every value between `0` and `1`. -/
theorem exists_smoothStep_eq {a b : ℝ} (hab : a < b) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc a b, smoothStep a b t = c := by
  have h := intermediate_value_Icc hab.le (contDiff_smoothStep a b).continuous.continuousOn
  rw [smoothStep_of_le hab le_rfl, smoothStep_of_ge hab le_rfl] at h
  exact h hc

/-- The world line of a point carried along a smooth path of blocks rises with unit speed. -/
theorem Block.deriv_tube_height {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (p : ℝ × ℝ) (t : ℝ) :
    (deriv (fun s => Block.tube P (p.1, p.2, s)) t).2.2 = 1 := by
  have hγ : HasDerivAt (fun s : ℝ => ((p.1, p.2, s) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hd : DifferentiableAt ℝ (fun s => Block.tube P (p.1, p.2, s)) t :=
    (((Block.contDiff_tube hP).differentiable (by simp)).differentiableAt).comp t
      hγ.differentiableAt
  have h1 := hd.hasDerivAt
  have h2 : HasDerivAt (fun s => (Block.tube P (p.1, p.2, s)).2.2)
      (deriv (fun s => Block.tube P (p.1, p.2, s)) t).2.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.unique (hasDerivAt_id t)

/-- The velocity of a vertical line. -/
theorem deriv_vertical_line (p : ℝ × ℝ) (t : ℝ) :
    deriv (fun s : ℝ => ((p.1, p.2, s) : ℝ × ℝ × ℝ)) t = (0, 0, 1) :=
  ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv

/-- The points of the tube of an object with one point carried along a smooth path of blocks. -/
theorem Boundary.mem_tubeFigure_single {A : Boundary C} {p v : ℝ × ℝ} {V : C} {d : Bool}
    (hA : A.pts = {(p, v, V, d)}) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (A.tubeFigure P).1 ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > 0, ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = (Block.tube P (p.1, p.2, t),
        (x * outward d) • deriv (fun s => Block.tube P (p.1, p.2, s)) t,
        y • (((P t).lin v).1, ((P t).lin v).2, (0 : ℝ)) +
          w • deriv (fun s => Block.tube P (p.1, p.2, s)) t, V) := by
  rw [Boundary.mem_tubeFigure_fst A hP, hA]
  simp

/-- A point of the tube of an object with one point: its position, the height of its tangent
vector, which has the sign of the direction of the point, and its colour. -/
theorem Boundary.of_mem_tubeFigure_single {A : Boundary C} {p v : ℝ × ℝ} {V : C} {d : Bool}
    (hA : A.pts = {(p, v, V, d)}) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (A.tubeFigure P).1) :
    ∃ t ∈ Icc (0 : ℝ) 1, z.1 = (((P t).app p).1, ((P t).app p).2, t) ∧
      0 < z.2.1.2.2 * outward d ∧ z.2.2.2 = V := by
  obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (Boundary.mem_tubeFigure_single hA hP z).1 hz
  refine ⟨t, ht, rfl, ?_, rfl⟩
  simp only [Prod.smul_snd, smul_eq_mul, Block.deriv_tube_height hP, mul_one]
  have : outward d * outward d = 1 := by cases d <;> simp [outward]
  nlinarith

/-- The tube of an object with one point has a point over it at every height of the cube. -/
theorem Boundary.exists_mem_tubeFigure_single {A : Boundary C} {p v : ℝ × ℝ} {V : C} {d : Bool}
    (hA : A.pts = {(p, v, V, d)}) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ (A.tubeFigure P).1, z.1 = (((P t).app p).1, ((P t).app p).2, t) ∧
      z.2.1.2.2 = outward d ∧ z.2.2.2 = V := by
  refine ⟨_, (Boundary.mem_tubeFigure_single hA hP _).2 ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩,
    rfl, ?_, rfl⟩
  simp [Block.deriv_tube_height hP]

/-- A point of the tube of the object with one point at the centre of the square, framed by
the first coordinate direction, carried along a smooth path of blocks that keep the centre in
place: it lies over the centre, and the second coordinate of its framing vector is a positive
multiple of the second coordinate of the first coordinate direction moved by the block at its
height. -/
theorem Boundary.framing_of_mem_tubeFigure_centre {A : Boundary C} {V : C} {d : Bool}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), V, d)}) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hc : ∀ t, (P t).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (A.tubeFigure P).1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ y > (0 : ℝ), z.1 = (1 / 2, 1 / 2, t) ∧
      z.2.2.1.2.1 = y * ((P t).lin (1, 0)).2 := by
  obtain ⟨t, ht, x, -, y, hy, w, rfl⟩ := (Boundary.mem_tubeFigure_single hA hP z).1 hz
  have e : (fun s => Block.tube P (((1 / 2 : ℝ), (1 / 2 : ℝ)).1, ((1 / 2 : ℝ), (1 / 2 : ℝ)).2, s)) =
      fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), s) := by
    funext s
    simp only [Block.tube, hc]
  refine ⟨t, ht, y, hy, by simp only [Block.tube, hc], ?_⟩
  simp only [e]
  rw [show deriv (fun s : ℝ => (((1 / 2 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) t = (0, 0, 1) from
    deriv_vertical_line (1 / 2, 1 / 2) t]
  simp

/-- The tube of the object with one point at the centre of the square, framed by the first
coordinate direction, carried along a smooth path of blocks that keep the centre in place, has
at every height a point framed by the first coordinate direction moved by the block. -/
theorem Boundary.exists_framing_mem_tubeFigure_centre {A : Boundary C} {V : C} {d : Bool}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), V, d)}) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hc : ∀ t, (P t).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ (A.tubeFigure P).1, z.1 = (1 / 2, 1 / 2, t) ∧
      z.2.2.1.2.1 = ((P t).lin (1, 0)).2 := by
  refine ⟨_, (Boundary.mem_tubeFigure_single hA hP _).2 ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩,
    by simp only [Block.tube, hc], ?_⟩
  simp

namespace Block

/-- In the middle part of a crossing through a half `x ↦ a + w * x` of the square, between two
places that do not change the first coordinate, the centre of the block has the first
coordinate `a + w / 2`. -/
theorem cross_app_centre_fst (a w b b' : ℝ) {t : ℝ} (h1 : 2 / 9 ≤ t) (h2 : t ≤ 7 / 9) :
    ((cross (rect a w 0 1) (rect 0 1 b (1 / 2)) (rect 0 1 b' (1 / 2)) t).app (1 / 2, 1 / 2)).1 =
      a + w / 2 := by
  rw [cross, slide3_of_mem h1 h2, app_fst]
  simp only [rect, comp, app, lin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- A crossing starts at its first place. -/
theorem cross_zero (h m m' : Block) : cross h m m' 0 = m :=
  slide3_zero _ _ _ _

/-- A crossing ends at its second place. -/
theorem cross_one (h m m' : Block) : cross h m m' 1 = m' :=
  slide3_one _ _ _ _

/-- A crossing is a smooth path of blocks. -/
theorem contDiff_cross (h m m' : Block) : ContDiff ℝ ∞ (cross h m m') :=
  contDiff_slide3 _ _ _ _

/-- A full turn keeps the centre of the square in place. -/
theorem fullTurn_app_centre (t : ℝ) : (fullTurn t).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := by
  ext
  · simp only [fullTurn, spin, app_fst]; ring
  · simp only [fullTurn, spin, app_snd]; ring

/-- The second coordinate of the first coordinate direction carried along a full turn. -/
theorem fullTurn_lin_snd (t : ℝ) :
    ((fullTurn t).lin (1, 0)).2 =
      (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
        Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) := by
  simp [fullTurn, spin, lin_snd]

/-- The scale of a full turn is positive. -/
theorem fullTurn_scale_pos (t : ℝ) :
    0 < 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2 := by
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) t
  have h2 := smoothStep_nonneg (7 / 9) (8 / 9) t
  linarith

/-- Up to the height `1 / 2`, a full turn has turned the first coordinate direction towards
the second by at most a half turn. -/
theorem fullTurn_lin_snd_nonneg {t : ℝ} (ht : t ≤ 1 / 2) : 0 ≤ ((fullTurn t).lin (1, 0)).2 := by
  rw [fullTurn_lin_snd]
  have h0 := smoothStep_nonneg (4 / 9) (5 / 9) t
  have h1 : smoothStep (4 / 9) (5 / 9) t ≤ 1 / 2 := by
    rw [← smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num)]
    exact monotone_smoothStep (by norm_num) ht
  refine mul_nonneg (fullTurn_scale_pos t).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · positivity
  · nlinarith [Real.pi_pos]

/-- From the height `1 / 2` on, a full turn has turned the first coordinate direction by at
least a half turn. -/
theorem fullTurn_lin_snd_nonpos {t : ℝ} (ht : 1 / 2 ≤ t) : ((fullTurn t).lin (1, 0)).2 ≤ 0 := by
  rw [fullTurn_lin_snd]
  have h0 := smoothStep_le_one (4 / 9) (5 / 9) t
  have h1 : 1 / 2 ≤ smoothStep (4 / 9) (5 / 9) t := by
    rw [← smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num)]
    exact monotone_smoothStep (by norm_num) ht
  have hs : Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) ≤ 0 := by
    have e := Real.sin_two_pi_sub (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)
    have h2 : 0 ≤ Real.sin (2 * Real.pi - 2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (fullTurn_scale_pos t).le hs

/-- Before the height `1 / 2` there is a height at which a full turn has turned the first
coordinate direction strictly towards the second. -/
theorem exists_fullTurn_lin_snd_pos :
    ∃ t ∈ Ico (0 : ℝ) (1 / 2), 0 < ((fullTurn t).lin (1, 0)).2 := by
  obtain ⟨t, ht, hs⟩ := exists_smoothStep_eq (a := 4 / 9) (b := 5 / 9) (by norm_num)
    (c := 1 / 4) ⟨by norm_num, by norm_num⟩
  have hlt : t < 1 / 2 := by
    by_contra hge
    have := monotone_smoothStep (a := 4 / 9) (b := 5 / 9) (by norm_num) (not_lt.1 hge)
    rw [smoothStep_half (by norm_num) (by norm_num), hs] at this
    norm_num at this
  refine ⟨t, ⟨by linarith [ht.1], hlt⟩, ?_⟩
  rw [fullTurn_lin_snd, hs, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    mul_one]
  exact fullTurn_scale_pos t

/-- After the height `1 / 2` there is a height at which a full turn has turned the first
coordinate direction strictly beyond a half turn. -/
theorem exists_fullTurn_lin_snd_neg :
    ∃ t ∈ Ioc (1 / 2 : ℝ) 1, ((fullTurn t).lin (1, 0)).2 < 0 := by
  obtain ⟨t, ht, hs⟩ := exists_smoothStep_eq (a := 4 / 9) (b := 5 / 9) (by norm_num)
    (c := 3 / 4) ⟨by norm_num, by norm_num⟩
  have hlt : 1 / 2 < t := by
    by_contra hge
    have := monotone_smoothStep (a := 4 / 9) (b := 5 / 9) (by norm_num) (not_lt.1 hge)
    rw [smoothStep_half (by norm_num) (by norm_num), hs] at this
    norm_num at this
  refine ⟨t, ⟨hlt, by linarith [ht.2]⟩, ?_⟩
  rw [fullTurn_lin_snd, hs, show 2 * Real.pi * (3 / 4) = 2 * Real.pi - Real.pi / 2 by ring,
    Real.sin_two_pi_sub, Real.sin_pi_div_two]
  linarith [fullTurn_scale_pos t]

end Block

/-- A point of the ribbon along the arc over the centre of the square, framed by the first
coordinate direction: it lies in the plane of first coordinate `1 / 2`, at a distance at most
`1 / 2` from the face of the ends of the arc, it has the colour of the ribbon, and the height
of its tangent vector has a definite sign on each side of the middle of the arc. -/
theorem of_mem_arcFigure_centre {top : Bool} {σ : ℝ} (hσ : σ * σ = 1) {V : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1) :
    z.1.1 = 1 / 2 ∧ z.2.2.2 = V ∧ 0 ≤ (level top - z.1.2.2) * outward top ∧
      (level top - z.1.2.2) * outward top ≤ 1 / 2 ∧
      (z.1.2.1 < 1 / 2 → 0 < z.2.1.2.2 * (-σ * outward top)) ∧
      (1 / 2 < z.1.2.1 → z.2.1.2.2 * (-σ * outward top) < 0) := by
  obtain ⟨s, hs, a, ha, b, -, e, rfl⟩ := hz
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hd := (hasDerivAt_arc top 0 (1 / 2, 1 / 2) s).deriv
  have hmid := smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
  have hmono := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num)
  have key : ((a * σ) • deriv (arc top 0 (1 / 2, 1 / 2)) s).2.2 * (-σ * outward top) =
      a * deriv arcHeight s := by
    rw [hd]
    simp only [Prod.smul_snd, smul_eq_mul]
    calc a * σ * -(outward top * deriv arcHeight s) * (-σ * outward top)
        = a * (σ * σ) * (outward top * outward top) * deriv arcHeight s := by ring
      _ = a * deriv arcHeight s := by rw [hσ, ho]; ring
  refine ⟨by simp [arc], rfl, ?_, ?_, ?_, ?_⟩
  · have : (level top - (arc top 0 (1 / 2, 1 / 2) s).2.2) * outward top =
        outward top * outward top * arcHeight s := by simp only [arc]; ring
    rw [this, ho, one_mul]
    exact arcHeight_nonneg hs
  · have : (level top - (arc top 0 (1 / 2, 1 / 2) s).2.2) * outward top =
        outward top * outward top * arcHeight s := by simp only [arc]; ring
    rw [this, ho, one_mul]
    exact arcHeight_le_half s
  · intro hy
    rw [key]
    have hy' : smoothStep (1 / 3) (2 / 3) s < 1 / 2 := by
      simp only [arc] at hy
      linarith
    have hlt : s < 1 / 2 := by
      by_contra hge
      have := hmono (not_lt.1 hge)
      rw [hmid] at this
      linarith
    exact mul_pos ha (deriv_arcHeight_pos hlt)
  · intro hy
    rw [key]
    have hy' : 1 / 2 < smoothStep (1 / 3) (2 / 3) s := by
      simp only [arc] at hy
      linarith
    have hlt : 1 / 2 < s := by
      by_contra hge
      have := hmono (not_lt.1 hge)
      rw [hmid] at this
      linarith
    exact mul_neg_of_pos_of_neg ha (deriv_arcHeight_neg hlt)

/-- The ribbon along the arc over the centre of the square has a point at each end of the arc
and at its middle. -/
theorem exists_mem_arcFigure_centre (top : Bool) (σ : ℝ) (V : C) :
    (∃ z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1, z.1 = (1 / 2, 1 / 4, level top)) ∧
      (∃ z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1, z.1 = (1 / 2, 3 / 4, level top)) ∧
      ∃ z ∈ (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ V).1,
        z.1.2.2 = level top - outward top / 2 := by
  refine ⟨⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩,
    ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩,
    ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩⟩
  · rw [arc_start]
    norm_num
  · rw [arc_finish]
    norm_num
  · simp only [arc, arcHeight_half]
    ring

end RibbonGraphB
