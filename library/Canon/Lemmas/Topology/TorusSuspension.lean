/-
The suspension of the torus, glued from four tetrahedra.
-/
import Canon.Lemmas.Topology.TorusCone
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The suspension of the torus, glued from four tetrahedra

The suspension of the torus is modelled by the triples `(z, w, h)` with
`‖z‖ = ‖w‖ = 1 - |h|`; its two poles are `(0, 0, ±1)`.  A square with opposite sides identified
gives the torus from two triangles, cut along a diagonal, and the cones on them from the two
poles are four tetrahedra.  In each of these the vertices `0, 1, 2` are the corners
`(0, 0)`, `(1, 0)` or `(0, 1)`, and `(1, 1)` of a triangle, and the vertex `3` is a pole.

This file imports no definition of gluings: it gives the table of the face pairing
(`TorusSuspension.partner`, `TorusSuspension.vertexMap`), the relation that the table induces on
the points of the tetrahedra (`TorusSuspension.Glue`) and the homeomorphism from the quotient by
this relation onto the suspension (`TorusSuspension.homeo`).

* `TorusSuspension.polar`, `TorusSuspension.isOpenEmbedding_polar`: off the poles the suspension
  is the product of the torus with a line.
* `TorusSuspension.not_homeomorph_northPole`: no neighbourhood of the north pole is a cone over a
  compact simply connected space.
* `TorusSuspension.coord_single`: the corners go to the two poles and to `(1, 1, 0)`.
-/

noncomputable section

namespace TorusSuspension

open Set Topology unitInterval

/-- The suspension of the torus. -/
def space : Set (ℂ × ℂ × ℝ) :=
  {q | ‖q.1‖ = 1 - |q.2.2| ∧ ‖q.2.1‖ = 1 - |q.2.2|}

/-- The pole of height `1`. -/
def northPole : space := ⟨(0, 0, 1), by simp [space]⟩

/-- The pole of height `-1`. -/
def southPole : space := ⟨(0, 0, -1), by simp [space]⟩

/-- The common image of the corners of the square. -/
def equatorPoint : space := ⟨(1, 1, 0), by simp [space]⟩

/-- The height of a point of the suspension lies between `-1` and `1`. -/
theorem abs_height_le (q : space) : |(q : ℂ × ℂ × ℝ).2.2| ≤ 1 := by
  have h1 := q.2.1
  have h2 := norm_nonneg (q : ℂ × ℂ × ℝ).1
  linarith

/-- A point of absolute height `1` is a pole. -/
theorem eq_pole_of_abs_height {q : space} (h : |(q : ℂ × ℂ × ℝ).2.2| = 1) :
    q = northPole ∨ q = southPole := by
  have h1 := q.2.1
  have h2 := q.2.2
  rw [h, sub_self, norm_eq_zero] at h1 h2
  rcases (abs_eq zero_le_one).1 h with h3 | h3
  · exact .inl (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))
  · exact .inr (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))

/-- The sign of the pole of a tetrahedron. -/
def poleSign : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Whether the triangle of a tetrahedron is the one below the diagonal, with the corner
`(1, 0)`. -/
def isLower : Fin 4 → Bool := ![true, false, true, false]

/-- The table of the partner faces. -/
def partner (f : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (if f.2 = 3 then ![2, 3, 0, 1] f.1 else ![1, 0, 3, 2] f.1, ![2, 1, 0, 3] f.2)

/-- The exchange of the corners along two opposite sides of the square. -/
def sideShift : Equiv.Perm (Fin 4) :=
  ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

/-- The table of the vertex maps. -/
def vertexMap (f : Fin 4 × Fin 4) : Equiv.Perm (Fin 4) :=
  ![sideShift, 1, sideShift⁻¹, 1] f.2

/-- The relation that the tables induce on the points of the tetrahedra. -/
def Glue (x y : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ a : Fin 4, (x.2 : Fin 4 → ℝ) a = 0 ∧ (partner (x.1, a)).1 = y.1 ∧
    ∀ c, (y.2 : Fin 4 → ℝ) (vertexMap (x.1, a) c) = (x.2 : Fin 4 → ℝ) c

/-- The first coordinate in the square of a point of a tetrahedron, times the distance of the
point from the pole. -/
def squareFst (z : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) : ℝ :=
  if isLower z.1 then (z.2 : Fin 4 → ℝ) 1 + (z.2 : Fin 4 → ℝ) 2 else (z.2 : Fin 4 → ℝ) 2

/-- The second coordinate in the square of a point of a tetrahedron, times the distance of the
point from the pole. -/
def squareSnd (z : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) : ℝ :=
  if isLower z.1 then (z.2 : Fin 4 → ℝ) 2 else (z.2 : Fin 4 → ℝ) 1 + (z.2 : Fin 4 → ℝ) 2

/-- The barycentric coordinates of a point of a tetrahedron add up to `1`. -/
theorem sum_coords (x : stdSimplex ℝ (Fin 4)) :
    (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) 1 + (x : Fin 4 → ℝ) 2 + (x : Fin 4 → ℝ) 3 = 1 := by
  have := stdSimplex.sum_eq_one x
  rwa [Fin.sum_univ_four] at this

/-- The point of a tetrahedron with the given barycentric coordinates. -/
def tetPoint (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 1) : stdSimplex ℝ (Fin 4) :=
  ⟨![a, b, c, d], fun i => by fin_cases i <;> assumption, by simpa [Fin.sum_univ_four] using h⟩

section tetPoint

variable {a b c d : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} {hc : 0 ≤ c} {hd : 0 ≤ d}
  {h : a + b + c + d = 1}

/-- The first coordinate of `tetPoint`. -/
theorem tetPoint_zero : (tetPoint a b c d ha hb hc hd h : Fin 4 → ℝ) 0 = a := rfl

/-- The second coordinate of `tetPoint`. -/
theorem tetPoint_one : (tetPoint a b c d ha hb hc hd h : Fin 4 → ℝ) 1 = b := rfl

/-- The third coordinate of `tetPoint`. -/
theorem tetPoint_two : (tetPoint a b c d ha hb hc hd h : Fin 4 → ℝ) 2 = c := rfl

/-- The last coordinate of `tetPoint`. -/
theorem tetPoint_three : (tetPoint a b c d ha hb hc hd h : Fin 4 → ℝ) 3 = d := rfl

end tetPoint

attribute [local simp] tetPoint_zero tetPoint_one tetPoint_two tetPoint_three

/-- A point of the complex plane of norm `u`, from the angle `2 π r / u`. -/
def turn (u r : ℝ) : ℂ := u • (Circle.exp (2 * Real.pi * (r / u)) : ℂ)

/-- The norm of `turn u r` is the absolute value of `u`. -/
theorem norm_turn (u r : ℝ) : ‖turn u r‖ = |u| := by
  rw [turn, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs]

/-- The angle `2 π` is the angle `0`. -/
theorem turn_self (u : ℝ) : turn u u = turn u 0 := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [turn]
  · simp [turn, div_self h]

/-- The image in the suspension of a point of a tetrahedron. -/
def coord (z : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) : space :=
  ⟨(turn (1 - (z.2 : Fin 4 → ℝ) 3) (squareFst z), turn (1 - (z.2 : Fin 4 → ℝ) 3) (squareSnd z),
    poleSign z.1 * (z.2 : Fin 4 → ℝ) 3), by
    have h0 := stdSimplex.zero_le z.2 3
    have h1 := stdSimplex.le_one z.2 3
    have hs : |poleSign z.1| = 1 := by
      obtain ⟨t, x⟩ := z
      fin_cases t <;> norm_num [poleSign]
    show ‖turn _ _‖ = _ ∧ ‖turn _ _‖ = _
    rw [norm_turn, norm_turn, abs_mul, hs, one_mul, abs_of_nonneg h0,
      abs_of_nonneg (sub_nonneg.2 h1)]
    exact ⟨rfl, rfl⟩⟩

/-- The map to the suspension is continuous. -/
theorem continuous_coord : Continuous coord := by
  refine continuous_sigma fun t => Continuous.subtype_mk ?_ _
  have hk : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have hturn : ∀ r : stdSimplex ℝ (Fin 4) → ℝ, Continuous r →
      Continuous fun x : stdSimplex ℝ (Fin 4) => turn (1 - (x : Fin 4 → ℝ) 3) (r x) := by
    intro r hr
    have hu : Continuous fun x : stdSimplex ℝ (Fin 4) => 1 - (x : Fin 4 → ℝ) 3 :=
      continuous_const.sub (hk 3)
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : 1 - (x : Fin 4 → ℝ) 3 = 0
    · show Filter.Tendsto _ _ (𝓝 (turn (1 - (x : Fin 4 → ℝ) 3) (r x)))
      rw [h, show turn 0 (r x) = 0 from zero_smul ℝ _]
      refine squeeze_zero_norm (fun y => (norm_turn _ _).le) ?_
      simpa [h] using hu.abs.tendsto x
    · refine hu.continuousAt.smul (continuous_subtype_val.continuousAt.comp
        (Circle.exp.continuous.continuousAt.comp ?_))
      exact continuousAt_const.mul (hr.continuousAt.div hu.continuousAt h)
  refine Continuous.prodMk (hturn _ ?_) (Continuous.prodMk (hturn _ ?_) (continuous_const.mul (hk 3)))
  · cases h : isLower t <;> simp only [squareFst, h, Bool.false_eq_true, if_false, if_true]
    exacts [hk 2, (hk 1).add (hk 2)]
  · cases h : isLower t <;> simp only [squareSnd, h, Bool.false_eq_true, if_false, if_true]
    exacts [(hk 1).add (hk 2), hk 2]

/-- Glued points have the same image. -/
theorem coord_glue {x y : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)} (h : Glue x y) :
    coord x = coord y := by
  obtain ⟨t, x⟩ := x
  obtain ⟨s, y⟩ := y
  obtain ⟨a, ha, hs, hc⟩ := h
  have hsum := sum_coords x
  have hy0 := hc 0
  have hy1 := hc 1
  have hy2 := hc 2
  have hy3 := hc 3
  simp only at hs hy0 hy1 hy2 hy3 ha
  subst hs
  refine Subtype.ext ?_
  fin_cases a <;> fin_cases t <;>
    simp [vertexMap, sideShift, Equiv.Perm.inv_def] at hy0 hy1 hy2 hy3 ha <;>
    simp [coord, squareFst, squareSnd, partner, isLower, poleSign, ha, hy0, hy1, hy2, hy3] at hsum ⊢ <;>
    (try rw [show 1 - (x : Fin 4 → ℝ) 3 = (x : Fin 4 → ℝ) 1 + (x : Fin 4 → ℝ) 2 by linarith]) <;>
    (try rw [show 1 - (x : Fin 4 → ℝ) 3 = (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) 1 by linarith]) <;>
    simp [turn_self]

/-- The point of the upper or lower cone over the square point `(r / u, s / u)` at distance `u`
from the pole. -/
def fill (north : Bool) (u r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hru : r ≤ u) (hsu : s ≤ u)
    (hu : u ≤ 1) : Σ _ : Fin 4, stdSimplex ℝ (Fin 4) :=
  if h : s ≤ r then
    ⟨if north then 0 else 2, tetPoint (u - r) (r - s) (s) (1 - u) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)⟩
  else
    ⟨if north then 1 else 3, tetPoint (u - s) (s - r) (r) (1 - u) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)⟩

/-- The quotient of the four tetrahedra. -/
abbrev glued : Type := Quot Glue

/-- Whether the pole of a tetrahedron is the north pole. -/
def isNorth : Fin 4 → Bool := ![true, true, false, false]

/-- The bounds of the square coordinates. -/
theorem square_bounds (z : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) :
    0 ≤ squareFst z ∧ 0 ≤ squareSnd z ∧ squareFst z ≤ 1 - (z.2 : Fin 4 → ℝ) 3 ∧
      squareSnd z ≤ 1 - (z.2 : Fin 4 → ℝ) 3 ∧ 1 - (z.2 : Fin 4 → ℝ) 3 ≤ 1 := by
  have h0 := stdSimplex.zero_le z.2 0
  have h1 := stdSimplex.zero_le z.2 1
  have h2 := stdSimplex.zero_le z.2 2
  have h3 := stdSimplex.zero_le z.2 3
  have h := sum_coords z.2
  unfold squareFst squareSnd
  split_ifs <;> exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A point of a tetrahedron is identified with the standard point with its coordinates. -/
theorem mk_eq_fill (z : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) {north : Bool} {u r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hru : r ≤ u) (hsu : s ≤ u) (hu : u ≤ 1) (hn : isNorth z.1 = north)
    (hu' : 1 - (z.2 : Fin 4 → ℝ) 3 = u) (hr' : squareFst z = r) (hs' : squareSnd z = s) :
    (Quot.mk _ z : glued) = Quot.mk _ (fill north u r s hr hs hru hsu hu) := by
  obtain ⟨t, x⟩ := z
  subst hn hu' hr' hs'
  have hsum := sum_coords x
  have h1 := stdSimplex.zero_le x 1
  by_cases h : squareSnd ⟨t, x⟩ ≤ squareFst ⟨t, x⟩
  all_goals first
    | rw [fill, dif_pos h]
    | rw [fill, dif_neg h]
  all_goals fin_cases t
  all_goals simp [squareFst, squareSnd, isLower] at h
  all_goals first
    | (refine congrArg (Quot.mk _) (Sigma.ext ?_ (heq_of_eq ?_))
       focus (simp [isNorth]; done)
       refine DFunLike.ext _ _ fun i => ?_
       fin_cases i <;> (simp [squareFst, squareSnd, isLower]; try linarith))
    | (refine Quot.sound ⟨1, le_antisymm (by linarith) h1, by simp [partner, isNorth], fun c => ?_⟩
       fin_cases c <;> simp [vertexMap, squareFst, squareSnd, isLower] <;> linarith)

/-- The two sides of the square on which the first coordinate is `0` or `1` are identified. -/
theorem fill_fst_eq (north : Bool) (u s : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    (Quot.mk _ (fill north u u s (hs.trans hsu) hs le_rfl hsu hu) : glued) =
      Quot.mk _ (fill north u 0 s le_rfl hs (hs.trans hsu) hsu hu) := by
  let y : Σ _ : Fin 4, stdSimplex ℝ (Fin 4) :=
    ⟨if north then 1 else 3, tetPoint (u - s) (s) (0) (1 - u) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)⟩
  refine Eq.trans (b := Quot.mk _ y) (Quot.sound ?_) (mk_eq_fill y _ _ _ _ _ ?_ ?_ ?_ ?_)
  · rw [fill, dif_pos hsu]
    refine ⟨0, by simp, ?_, fun c => ?_⟩
    · cases north <;> simp [partner, y]
    · cases north <;> fin_cases c <;> simp [vertexMap, sideShift, y]
  all_goals cases north <;> simp [y, isNorth, squareFst, squareSnd, isLower]

/-- The two sides of the square on which the second coordinate is `0` or `1` are identified. -/
theorem fill_snd_eq (north : Bool) (u r : ℝ) (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) :
    (Quot.mk _ (fill north u r 0 hr le_rfl hru (hr.trans hru) hu) : glued) =
      Quot.mk _ (fill north u r u hr (hr.trans hru) hru le_rfl hu) := by
  let y : Σ _ : Fin 4, stdSimplex ℝ (Fin 4) :=
    ⟨if north then 1 else 3, tetPoint (0) (u - r) (r) (1 - u) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)⟩
  refine Eq.trans (b := Quot.mk _ y) (Quot.sound ?_) (mk_eq_fill y _ _ _ _ _ ?_ ?_ ?_ ?_)
  · rw [fill, dif_pos hr]
    refine ⟨2, by simp, ?_, fun c => ?_⟩
    · cases north <;> simp [partner, y]
    · cases north <;> fin_cases c <;> simp [vertexMap, sideShift, Equiv.Perm.inv_def, y]
  all_goals cases north <;> simp [y, isNorth, squareFst, squareSnd, isLower]

/-- The two cones are identified along the equator. -/
theorem fill_equator (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hru : r ≤ 1) (hsu : s ≤ 1) :
    (Quot.mk _ (fill true 1 r s hr hs hru hsu le_rfl) : glued) =
      Quot.mk _ (fill false 1 r s hr hs hru hsu le_rfl) := by
  refine Quot.sound ⟨3, ?_, ?_, fun c => ?_⟩ <;> by_cases h : s ≤ r <;>
    simp [fill, h, partner, vertexMap]

/-- Equal angles differ by a side of the square. -/
theorem eq_or_ends_of_turn_eq {u r r' : ℝ} (hu : 0 < u) (hr : r ∈ Icc 0 u) (hr' : r' ∈ Icc 0 u)
    (h : turn u r = turn u r') : r = r' ∨ r = 0 ∧ r' = u ∨ r = u ∧ r' = 0 := by
  have h' : Circle.exp (2 * Real.pi * (r / u)) = Circle.exp (2 * Real.pi * (r' / u)) :=
    Circle.ext (smul_right_injective ℂ hu.ne' h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  have hm' : r = r' + m * u := by
    have hpi := Real.pi_pos
    field_simp at hm
    nlinarith
  have h1 : -1 ≤ m := by
    by_contra hlt
    have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
    nlinarith [hr.1, hr'.2]
  have h2 : m ≤ 1 := by
    by_contra hlt
    have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    nlinarith [hr.2, hr'.1]
  interval_cases m
  · exact .inr (.inl ⟨by push_cast at hm'; linarith [hr.1, hr'.2],
      by push_cast at hm'; linarith [hr.1, hr'.2]⟩)
  · exact .inl (by simpa using hm')
  · exact .inr (.inr ⟨by push_cast at hm'; linarith [hr.2, hr'.1],
      by push_cast at hm'; linarith [hr.2, hr'.1]⟩)

/-- The map from the quotient to the suspension. -/
def toSpace : glued → space := Quot.lift coord fun _ _ h => coord_glue h

/-- The map from the quotient to the suspension is injective. -/
theorem toSpace_injective : Function.Injective toSpace := by
  rintro ⟨z⟩ ⟨z'⟩ h
  change coord z = coord z' at h
  obtain ⟨a1, a2, a3, a4, a5⟩ := square_bounds z
  obtain ⟨b1, b2, b3, b4, b5⟩ := square_bounds z'
  rw [mk_eq_fill z a1 a2 a3 a4 a5 rfl rfl rfl rfl, mk_eq_fill z' b1 b2 b3 b4 b5 rfl rfl rfl rfl]
  have h1 := congrArg (fun q : space => (q : ℂ × ℂ × ℝ).1) h
  have h2 := congrArg (fun q : space => (q : ℂ × ℂ × ℝ).2.1) h
  have h3 : poleSign z.1 * (z.2 : Fin 4 → ℝ) 3 = poleSign z'.1 * (z'.2 : Fin 4 → ℝ) 3 :=
    congrArg (fun q : space => (q : ℂ × ℂ × ℝ).2.2) h
  simp only [coord] at h1 h2
  have hx := stdSimplex.zero_le z.2 3
  have hx' := stdSimplex.zero_le z'.2 3
  have hsign : ∀ t, poleSign t = if isNorth t then 1 else -1 := fun t => by
    fin_cases t <;> rfl
  have h33 : (z.2 : Fin 4 → ℝ) 3 = (z'.2 : Fin 4 → ℝ) 3 := by
    rw [hsign, hsign] at h3
    split_ifs at h3 <;> linarith
  -- the same pole, or both on the equator
  have hpole : ∀ r s (hr : 0 ≤ r) (hs : 0 ≤ s) (hru : r ≤ 1 - (z.2 : Fin 4 → ℝ) 3)
      (hsu : s ≤ 1 - (z.2 : Fin 4 → ℝ) 3),
      (Quot.mk _ (fill (isNorth z.1) _ r s hr hs hru hsu a5) : glued) =
        Quot.mk _ (fill (isNorth z'.1) _ r s hr hs hru hsu a5) := by
    intro r s hr hs hru hsu
    rw [hsign, hsign] at h3
    cases hn : isNorth z.1 <;> cases hn' : isNorth z'.1
    · rfl
    · simp [hn, hn'] at h3
      have h30 : (z.2 : Fin 4 → ℝ) 3 = 0 := by linarith
      simp only [h30, sub_zero] at hru hsu ⊢
      exact (fill_equator r s hr hs hru hsu).symm
    · simp [hn, hn'] at h3
      have h30 : (z.2 : Fin 4 → ℝ) 3 = 0 := by linarith
      simp only [h30, sub_zero] at hru hsu ⊢
      exact fill_equator r s hr hs hru hsu
    · rfl
  rw [hpole _ _ a1 a2 a3 a4]
  clear hpole hsign h3
  have huu : 1 - (z.2 : Fin 4 → ℝ) 3 = 1 - (z'.2 : Fin 4 → ℝ) 3 := by rw [h33]
  generalize 1 - (z'.2 : Fin 4 → ℝ) 3 = u' at *
  generalize 1 - (z.2 : Fin 4 → ℝ) 3 = u at *
  subst huu
  generalize squareFst z = r, squareSnd z = s at *
  generalize squareFst z' = r', squareSnd z' = s' at *
  rcases (a1.trans a3).eq_or_lt with hu | hu
  · subst hu
    obtain rfl : r = r' := by linarith
    obtain rfl : s = s' := by linarith
    rfl
  · calc (Quot.mk _ (fill (isNorth z'.1) u r s a1 a2 a3 a4 a5) : glued)
        = Quot.mk _ (fill (isNorth z'.1) u r' s b1 a2 b3 a4 a5) := by
          rcases eq_or_ends_of_turn_eq hu ⟨a1, a3⟩ ⟨b1, b3⟩ h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (fill_fst_eq _ _ _ a2 a4 a5).symm
          · exact fill_fst_eq _ _ _ a2 a4 a5
      _ = Quot.mk _ (fill (isNorth z'.1) u r' s' b1 b2 b3 b4 b5) := by
          rcases eq_or_ends_of_turn_eq hu ⟨a2, a4⟩ ⟨b2, b4⟩ h2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact fill_snd_eq _ _ _ b1 b3 b5
          · exact (fill_snd_eq _ _ _ b1 b3 b5).symm

/-- The standard point has the coordinates it was made from. -/
theorem coord_fill (north : Bool) (u r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hru : r ≤ u)
    (hsu : s ≤ u) (hu : u ≤ 1) :
    (coord (fill north u r s hr hs hru hsu hu) : ℂ × ℂ × ℝ) =
      (turn u r, turn u s, (if north then 1 else -1) * (1 - u)) := by
  unfold fill
  split_ifs <;> cases north <;> simp [coord, squareFst, squareSnd, isLower, poleSign]

/-- Every point of the plane of norm `u` is `turn u r` for some `r` between `0` and `u`. -/
theorem exists_turn {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : ‖z‖ = u) :
    ∃ r ∈ Icc 0 u, turn u r = z := by
  rcases hu.eq_or_lt with rfl | hu
  · exact ⟨0, by simp, by simp [turn, norm_eq_zero.1 hz]⟩
  · refine ⟨u * Int.fract (z.arg / (2 * Real.pi)), ⟨mul_nonneg hu.le (Int.fract_nonneg _),
      mul_le_of_le_one_right hu.le (Int.fract_lt_one _).le⟩, ?_⟩
    rw [turn, mul_div_cancel_left₀ _ hu.ne', Int.fract]
    have h : Circle.exp (2 * Real.pi * (z.arg / (2 * Real.pi) - ⌊z.arg / (2 * Real.pi)⌋)) =
        Circle.exp z.arg := by
      refine Circle.exp_eq_exp.2 ⟨-⌊z.arg / (2 * Real.pi)⌋, ?_⟩
      have := Real.pi_pos
      push_cast
      field_simp
      ring
    rw [h, Circle.coe_exp, Complex.real_smul, ← hz]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- The map from the quotient to the suspension is surjective. -/
theorem toSpace_surjective : Function.Surjective toSpace := by
  intro q
  have habs := abs_height_le q
  obtain ⟨r, ⟨hr, hru⟩, h1⟩ := exists_turn (sub_nonneg.2 habs) q.2.1
  obtain ⟨s, ⟨hs, hsu⟩, h2⟩ := exists_turn (sub_nonneg.2 habs) q.2.2
  refine ⟨Quot.mk _ (fill (decide (0 ≤ (q : ℂ × ℂ × ℝ).2.2)) _ r s hr hs hru hsu
    (sub_le_self _ (abs_nonneg _))), Subtype.ext ?_⟩
  show (coord _ : ℂ × ℂ × ℝ) = _
  rw [coord_fill, h1, h2]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases h : 0 ≤ (q : ℂ × ℂ × ℝ).2.2
  · simp [h, abs_of_nonneg]
  · simp [h, abs_of_neg (not_le.1 h)]

/-- The quotient of the four tetrahedra is the suspension of the torus. -/
def homeo : glued ≃ₜ space :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toSpace ⟨toSpace_injective, toSpace_surjective⟩)
    (continuous_quot_lift _ continuous_coord)

/-- The value of the homeomorphism on the class of a point. -/
@[simp] theorem homeo_mk (z : Σ _ : Fin 4, stdSimplex ℝ (Fin 4)) : homeo (Quot.mk _ z) = coord z :=
  rfl

/-- The corners go to the point on the equator and to the two poles. -/
theorem coord_single (t a : Fin 4) :
    coord ⟨t, Pi.single a 1, single_mem_stdSimplex ℝ a⟩ =
      if a = 3 then (if isNorth t then northPole else southPole) else equatorPoint := by
  refine Subtype.ext ?_
  fin_cases t <;> fin_cases a <;>
    simp [coord, squareFst, squareSnd, isLower, poleSign, isNorth, northPole, southPole,
      equatorPoint, turn]

/-- The poles and the point on the equator are three points. -/
theorem poles_ne : northPole ≠ southPole ∧ northPole ≠ equatorPoint ∧ southPole ≠ equatorPoint := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := congrArg (fun q : space => (q : ℂ × ℂ × ℝ).2.2) h <;>
    norm_num [northPole, southPole, equatorPoint] at this

/-- Off the poles the suspension is the product of the torus with a line. -/
def polar : Circle × Circle × ℝ ≃ₜ {q : space // |(q : ℂ × ℂ × ℝ).2.2| < 1} where
  toFun a :=
    ⟨⟨((1 + |a.2.2|)⁻¹ • (a.1 : ℂ), (1 + |a.2.2|)⁻¹ • (a.2.1 : ℂ), a.2.2 / (1 + |a.2.2|)), by
      have h : 0 < 1 + |a.2.2| := by positivity
      show ‖_ • (a.1 : ℂ)‖ = _ ∧ ‖_ • (a.2.1 : ℂ)‖ = _
      rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, abs_div,
        abs_of_pos h, Real.norm_of_nonneg (inv_pos.2 h).le, one_sub_div h.ne',
        add_sub_cancel_right, one_div]
      exact ⟨rfl, rfl⟩⟩, by
      have h : 0 < 1 + |a.2.2| := by positivity
      rw [abs_div, abs_of_pos h, div_lt_one h]
      linarith⟩
  invFun q :=
    (⟨(1 - |(q.1 : ℂ × ℂ × ℝ).2.2|)⁻¹ • (q.1 : ℂ × ℂ × ℝ).1, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, q.1.2.1, Real.norm_of_nonneg (sub_pos.2 q.2).le,
          inv_mul_cancel₀ (sub_pos.2 q.2).ne'])⟩,
      ⟨(1 - |(q.1 : ℂ × ℂ × ℝ).2.2|)⁻¹ • (q.1 : ℂ × ℂ × ℝ).2.1, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, q.1.2.2, Real.norm_of_nonneg (sub_pos.2 q.2).le,
          inv_mul_cancel₀ (sub_pos.2 q.2).ne'])⟩,
      (q.1 : ℂ × ℂ × ℝ).2.2 / (1 - |(q.1 : ℂ × ℂ × ℝ).2.2|))
  left_inv a := by
    have h : 0 < 1 + |a.2.2| := by positivity
    have h' : 1 - |a.2.2 / (1 + |a.2.2|)| = (1 + |a.2.2|)⁻¹ := by
      rw [abs_div, abs_of_pos h, one_sub_div h.ne', add_sub_cancel_right, one_div]
    refine Prod.ext (Circle.ext ?_) (Prod.ext (Circle.ext ?_) ?_)
    · show (1 - |a.2.2 / (1 + |a.2.2|)|)⁻¹ • (1 + |a.2.2|)⁻¹ • (a.1 : ℂ) = a.1
      rw [h', inv_inv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · show (1 - |a.2.2 / (1 + |a.2.2|)|)⁻¹ • (1 + |a.2.2|)⁻¹ • (a.2.1 : ℂ) = a.2.1
      rw [h', inv_inv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · show a.2.2 / (1 + |a.2.2|) / (1 - |a.2.2 / (1 + |a.2.2|)|) = a.2.2
      rw [h']
      field_simp
  right_inv q := by
    have h : 0 < 1 - |(q.1 : ℂ × ℂ × ℝ).2.2| := sub_pos.2 q.2
    have h' : (1 + |(q.1 : ℂ × ℂ × ℝ).2.2 / (1 - |(q.1 : ℂ × ℂ × ℝ).2.2|)|)⁻¹ =
        1 - |(q.1 : ℂ × ℂ × ℝ).2.2| := by
      rw [abs_div, abs_of_pos h, one_add_div h.ne', sub_add_cancel, inv_div, div_one]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · show _ • _ • _ = _
      rw [h', smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · show _ • _ • _ = _
      rw [h', smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · show _ / _ / _ = _
      rw [div_eq_mul_inv _ (1 + _), h', div_mul_cancel₀ _ h.ne']
  continuous_toFun := by
    have h : ∀ a : Circle × Circle × ℝ, 1 + |a.2.2| ≠ 0 := fun a => by positivity
    have hi : Continuous fun a : Circle × Circle × ℝ => (1 + |a.2.2|)⁻¹ :=
      (by fun_prop : Continuous fun a : Circle × Circle × ℝ => 1 + |a.2.2|).inv₀ h
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
      (hi.smul (by fun_prop)) (Continuous.prodMk (hi.smul (by fun_prop)) ?_)) _) _
    exact Continuous.div (by fun_prop) (by fun_prop) h
  continuous_invFun := by
    have hq : Continuous fun q : {q : space // |(q : ℂ × ℂ × ℝ).2.2| < 1} =>
        (q.1 : ℂ × ℂ × ℝ) := by fun_prop
    have hu : Continuous fun q : {q : space // |(q : ℂ × ℂ × ℝ).2.2| < 1} =>
        1 - |(q.1 : ℂ × ℂ × ℝ).2.2| := by fun_prop
    have hi := hu.inv₀ fun q => (sub_pos.2 q.2).ne'
    refine Continuous.prodMk (Continuous.subtype_mk (hi.smul hq.fst) _)
      (Continuous.prodMk (Continuous.subtype_mk (hi.smul hq.snd.fst) _) ?_)
    exact hq.snd.snd.div hu fun q => (sub_pos.2 q.2).ne'

/-- The polar coordinates embed the product of the torus with a line as an open subset. -/
theorem isOpenEmbedding_polar :
    IsOpenEmbedding fun a : Circle × Circle × ℝ => (polar a : space) :=
  (IsOpen.isOpenEmbedding_subtypeVal
    (isOpen_lt (f := fun q : space => |(q : ℂ × ℂ × ℝ).2.2|) (by fun_prop) continuous_const)).comp
    polar.isOpenEmbedding

/-- A point that is no pole has polar coordinates. -/
theorem exists_polar_eq {q : space} (hn : q ≠ northPole) (hs : q ≠ southPole) :
    ∃ a, (polar a : space) = q := by
  have h : |(q : ℂ × ℂ × ℝ).2.2| < 1 :=
    lt_of_le_of_ne (abs_height_le q) fun h => (eq_pole_of_abs_height h).elim hn hs
  exact ⟨polar.symm ⟨q, h⟩, by rw [polar.apply_symm_apply]⟩

/-- The exchange of the two poles. -/
def flipPoles : space ≃ₜ space where
  toFun q := ⟨((q : ℂ × ℂ × ℝ).1, (q : ℂ × ℂ × ℝ).2.1, -(q : ℂ × ℂ × ℝ).2.2),
    by simpa [space] using q.2⟩
  invFun q := ⟨((q : ℂ × ℂ × ℝ).1, (q : ℂ × ℂ × ℝ).2.1, -(q : ℂ × ℂ × ℝ).2.2),
    by simpa [space] using q.2⟩
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exchange of the poles carries the south pole to the north pole. -/
theorem flipPoles_southPole : flipPoles southPole = northPole :=
  Subtype.ext (by simp [flipPoles, southPole, northPole])

/-- No neighbourhood of the north pole is a cone over a compact simply connected space with the
pole at the vertex: a small loop around the first circle is not null-homotopic off the pole. -/
theorem not_homeomorph_northPole {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SimplyConnectedSpace X] {U : Set space} (hU : U ∈ 𝓝 northPole)
    (e : U ≃ₜ Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) (x : X)
    (he : e ⟨northPole, mem_of_mem_nhds hU⟩ = Quot.mk _ (x, 0)) : False := by
  have he' : e.symm (Quot.mk _ (x, 0)) = ⟨northPole, mem_of_mem_nhds hU⟩ := by
    rw [← he, e.symm_apply_apply]
  have hpos : IsOpen {q : space | 0 < (q : ℂ × ℂ × ℝ).2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ε, hε, hsub⟩ := ConeQuotient.exists_height_lt_subset (x := x)
    (U := (fun q => (e.symm q : space)) ⁻¹' {q : space | 0 < (q : ℂ × ℂ × ℝ).2.2})
    ((continuous_subtype_val.comp e.symm.continuous).continuousAt.preimage_mem_nhds
      (by rw [Function.comp_apply, he']; exact hpos.mem_nhds (by simp [northPole])))
  let s : I := ⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hs0 : (0 : ℝ) < s := lt_min (by positivity) one_pos
  have hsε : (s : ℝ) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let A := {q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0 // ConeQuotient.height q ≠ 0}
  have : ContractibleSpace {t : I // t ≠ 0} := ConeQuotient.contractibleSpace_ne_zero
  have : SimplyConnectedSpace (X × {t : I // t ≠ 0}) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace A :=
    (ConeQuotient.puncturedHomeo (X := X)).symm.toHomotopyEquiv.simplyConnectedSpace
  let low : A → A := fun q => ConeQuotient.puncturedHomeo
    ((ConeQuotient.puncturedHomeo.symm q).1, ⟨min (ConeQuotient.puncturedHomeo.symm q).2.1 s,
      fun h => by
        rcases min_choice (ConeQuotient.puncturedHomeo.symm q).2.1 s with h' | h' <;>
          rw [h'] at h
        · exact (ConeQuotient.puncturedHomeo.symm q).2.2 h
        · exact hs0.ne' (congrArg Subtype.val h)⟩)
  have hlow : Continuous low := ConeQuotient.puncturedHomeo.continuous.comp (by fun_prop)
  have hlowh : ∀ q, ConeQuotient.height (low q).1 ≤ s := fun q => by
    rw [ConeQuotient.coe_puncturedHomeo, ConeQuotient.height_mk]
    exact min_le_right (α := I) _ _
  have hlowid : ∀ q : A, ConeQuotient.height q.1 ≤ s → low q = q := by
    intro q hq
    obtain ⟨a, rfl⟩ := ConeQuotient.puncturedHomeo.surjective q
    rw [ConeQuotient.coe_puncturedHomeo, ConeQuotient.height_mk] at hq
    simp only [low, Homeomorph.symm_apply_apply]
    exact congrArg ConeQuotient.puncturedHomeo (Prod.ext rfl (Subtype.ext (min_eq_left hq)))
  have hz : ∀ q : A, ((e.symm (low q).1 : space) : ℂ × ℂ × ℝ).1 ≠ 0 := fun q h0 => by
    have hp : 0 < ((e.symm (low q).1 : space) : ℂ × ℂ × ℝ).2.2 :=
      hsub (lt_of_le_of_lt (hlowh q) hsε)
    have h1 := (e.symm (low q).1 : space).2.1
    rw [h0, norm_zero, abs_of_pos hp] at h1
    rcases eq_pole_of_abs_height (q := (e.symm (low q).1 : space))
        (by rw [abs_of_pos hp]; linarith) with h | h
    · refine (low q).2 ?_
      have h' : e.symm (low q).1 = e.symm (Quot.mk _ (x, 0)) := Subtype.ext (by rw [h, he'])
      rw [e.symm.injective h', ConeQuotient.height_mk]
      rfl
    · rw [h] at hp
      simp [southPole] at hp
      linarith
  have hcont : Continuous fun q : A => ((e.symm (low q).1 : space) : ℂ × ℂ × ℝ).1 :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_subtype_val.comp hlow))))
  let ρ : C(A, Circle) :=
    ⟨fun q => ⟨(‖((e.symm (low q).1 : space) : ℂ × ℂ × ℝ).1‖⁻¹ : ℝ) •
        ((e.symm (low q).1 : space) : ℂ × ℂ × ℝ).1, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz q))])⟩,
      Continuous.subtype_mk
        (((continuous_norm.comp hcont).inv₀ fun q => norm_ne_zero_iff.2 (hz q)).smul hcont) _⟩
  -- the loop
  let near : Set space := Subtype.val '' (e ⁻¹' {q | ConeQuotient.height q < s})
  have hnear : near ∈ 𝓝 northPole := by
    rw [← map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hU) hU]
    exact Filter.image_mem_map (e.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_lt ConeQuotient.continuous_height continuous_const).mem_nhds
        (by rw [mem_ofPred_eq, he]; exact hs0)))
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hnear
  let δ : ℝ := min (ε' / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ < ε' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let loop : I → space := fun θ =>
    ⟨(δ • (Circle.exp (2 * Real.pi * θ) : ℂ), (δ : ℂ), 1 - δ), by
      show ‖_‖ = _ ∧ ‖(δ : ℂ)‖ = _
      rw [norm_smul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 - δ by linarith), sub_sub_cancel]
      exact ⟨rfl, rfl⟩⟩
  have hmem : ∀ θ, loop θ ∈ near := fun θ => hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hδε
    show ‖(δ • (Circle.exp (2 * Real.pi * θ) : ℂ) - 0, (δ : ℂ) - 0, 1 - δ - 1)‖ ≤ δ
    rw [sub_zero, sub_zero, sub_sub_cancel_left, Prod.norm_def, Prod.norm_def, norm_smul,
      Circle.norm_coe, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg hδ.le, max_self,
      max_self])
  choose u hu hueq using hmem
  have hup : ∀ θ, ConeQuotient.height (e (u θ)) ≠ 0 := fun θ h => by
    rw [ConeQuotient.height_eq_zero_iff (x := x), ← he, e.injective.eq_iff] at h
    have h2 : loop θ = northPole := by rw [← hueq θ, h]
    have h3 := congrArg (fun q : space => (q : ℂ × ℂ × ℝ).2.2) h2
    simp [loop, northPole] at h3
    linarith
  let γ : I → A := fun θ => ⟨e (u θ), hup θ⟩
  have huc : Continuous u := by
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    show Continuous fun θ => (u θ : space)
    rw [funext hueq]
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
    have h1 : Continuous fun θ : I => (Circle.exp (2 * Real.pi * θ) : ℂ) := by fun_prop
    exact h1.const_smul δ
  have hends : γ 1 = γ 0 := Subtype.ext (congrArg e (Subtype.ext (by
    rw [hueq, hueq]
    exact Subtype.ext (by simp [loop]))))
  let path : Path (γ 0) (γ 0) :=
    ⟨⟨γ, Continuous.subtype_mk (e.continuous.comp huc) _⟩, rfl, hends⟩
  refine Path.not_homotopic_refl_of_circle_exp path ρ (fun θ => ?_)
    (SimplyConnectedSpace.paths_homotopic _ _)
  apply Circle.ext
  show (‖((e.symm (low (γ θ)).1 : space) : ℂ × ℂ × ℝ).1‖⁻¹ : ℝ) •
    ((e.symm (low (γ θ)).1 : space) : ℂ × ℂ × ℝ).1 = _
  rw [hlowid (γ θ) (le_of_lt (hu θ)), show e.symm (γ θ).1 = u θ from e.symm_apply_apply _, hueq]
  show (‖δ • (Circle.exp (2 * Real.pi * θ) : ℂ)‖⁻¹ : ℝ) •
    δ • (Circle.exp (2 * Real.pi * θ) : ℂ) = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hδ.le, smul_smul,
    inv_mul_cancel₀ hδ.ne', one_smul]

end TorusSuspension
