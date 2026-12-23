/-
A fat graph whose thickening is the once-punctured torus.
-/
import Canon.Lemmas.Published5.StripRetraction
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The punctured torus as a thickened fat graph

The torus is the quotient of the plane by the points with integral coordinates.  The sides of the
square around the origin, with corners `(±1/2, ±1/2)`, form a graph with one vertex and two loops.
Its thickening is the torus without the origin.

## Main definitions

* `Published5.torusRose`: the fat graph.
* `Published5.torusRose.toTorus`: the map of its thickening to the torus.
-/

noncomputable section

open Set unitInterval

namespace Published5

/-- The fat graph with one vertex and two loops whose ends alternate around the vertex. -/
abbrev torusRose : CombinatorialMap where
  H := Fin 4
  rot := Equiv.addRight 1
  opp := Equiv.addRight 2
  opp_opp := by decide
  opp_ne := by decide

/-- The point of the torus with the given coordinates. -/
def torusPoint (p : ℝ × ℝ) : UnitAddCircle × UnitAddCircle := (p.1, p.2)

theorem continuous_torusPoint : Continuous torusPoint :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

/-- Two points of the plane give the same point of the torus when their difference is integral. -/
theorem torusPoint_eq_iff {p q : ℝ × ℝ} :
    torusPoint p = torusPoint q ↔ (∃ m : ℤ, p.1 = q.1 + m) ∧ ∃ n : ℤ, p.2 = q.2 + n := by
  have h (a b : ℝ) : (a : UnitAddCircle) = b ↔ ∃ m : ℤ, a = b + m := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine exists_congr fun m => ?_
    rw [zsmul_one, eq_comm, sub_eq_iff_eq_add']
  simp only [torusPoint, Prod.mk.injEq, h]

/-- Every point of the torus comes from the square around the origin. -/
theorem exists_torusPoint (z : UnitAddCircle × UnitAddCircle) :
    ∃ p : ℝ × ℝ, |p.1| ≤ 1 / 2 ∧ |p.2| ≤ 1 / 2 ∧ torusPoint p = z := by
  have h (a : UnitAddCircle) : ∃ u : ℝ, |u| ≤ 1 / 2 ∧ (u : UnitAddCircle) = a := by
    have := (AddCircle.coe_image_Icc_eq 1 (-1 / 2 : ℝ)).symm ▸ mem_univ a
    obtain ⟨u, hu, rfl⟩ := this
    exact ⟨u, abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  obtain ⟨u, hu, h1⟩ := h z.1
  obtain ⟨v, hv, h2⟩ := h z.2
  exact ⟨(u, v), hu, hv, Prod.ext h1 h2⟩

/-- The point at the parameter `x` of the side `h` of the square around the origin. -/
def squareSide (h : Fin 4) (x : ℝ) : ℝ × ℝ :=
  ![(x - 1 / 2, -1 / 2), (1 / 2, x - 1 / 2), (1 / 2 - x, 1 / 2), (-1 / 2, 1 / 2 - x)] h

theorem continuous_squareSide (h : Fin 4) : Continuous (squareSide h) := by
  unfold squareSide
  fin_cases h
  · change Continuous fun x : ℝ => (x - 1 / 2, (-1 / 2 : ℝ))
    fun_prop
  · change Continuous fun x : ℝ => ((1 / 2 : ℝ), x - 1 / 2)
    fun_prop
  · change Continuous fun x : ℝ => (1 / 2 - x, (1 / 2 : ℝ))
    fun_prop
  · change Continuous fun x : ℝ => ((-1 / 2 : ℝ), 1 / 2 - x)
    fun_prop

/-- The point at the height `y` above the point at the parameter `x` of the side `h`, on the way
to the origin. -/
def squarePoint (h : Fin 4) (x y : ℝ) : ℝ × ℝ := (1 - y) • squareSide h x

/-- Two numbers between `-1 / 2` and `1 / 2` do not differ by an integer. -/
theorem eq_zero_of_abs_lt {u v : ℝ} {m : ℤ} (hu : |u| < 1 / 2) (hv : |v| < 1 / 2) (h : u = v + m) :
    m = 0 := by
  rw [abs_lt] at hu hv
  have h1 : (m : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < m := by linarith
  have h3 : m < 1 := by exact_mod_cast h1
  have h4 : -1 < m := by exact_mod_cast h2
  lia

/-- The points above the sides of the square lie inside. -/
theorem abs_squarePoint_lt (h : Fin 4) (x : I) {y : Ico (0 : ℝ) 1} (hy : 0 < (y : ℝ)) :
    |(squarePoint h x y).1| < 1 / 2 ∧ |(squarePoint h x y).2| < 1 / 2 := by
  have h1 : |(x : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  have h2 : |1 / 2 - (x : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
  have h3 : |(1 / 2 : ℝ)| ≤ 1 / 2 := (abs_of_pos (by norm_num)).le
  have h4 : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by rwa [neg_div, abs_neg]
  have key {u : ℝ} (hu : |u| ≤ 1 / 2) : |(1 - (y : ℝ)) * u| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (sub_pos.2 y.2.2)]
    nlinarith [y.2.2, abs_nonneg u]
  fin_cases h
  exacts [⟨key h1, key h4⟩, ⟨key h3, key h1⟩, ⟨key h2, key h3⟩, ⟨key h4, key h2⟩]

/-- The larger one of the distances of the two coordinates from zero. -/
theorem max_norm_squarePoint (h : Fin 4) (x : I) (y : Ico (0 : ℝ) 1) :
    max ‖(torusPoint (squarePoint h x y)).1‖ ‖(torusPoint (squarePoint h x y)).2‖ =
      (1 - y) / 2 := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  have key (u : ℝ) (hu : |u| ≤ 1 / 2) : ‖(u : UnitAddCircle)‖ = |u| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hu)
  have h1 (u : ℝ) (hu : |u| ≤ 1 / 2) : ‖(((1 - y) * u : ℝ) : UnitAddCircle)‖ = (1 - y) * |u| := by
    have h2 : |(1 - y) * u| = (1 - y) * |u| := by rw [abs_mul, abs_of_pos (sub_pos.2 hy1)]
    rw [key _ (h2.trans_le ((mul_le_of_le_one_left (abs_nonneg u) (by linarith)).trans hu)), h2]
  have h2 : |x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |1 / 2 - x| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have h5 : |(-1 / 2 : ℝ)| = 1 / 2 := by rw [neg_div, abs_neg, h4]
  have h6 : 0 ≤ 1 - y := by linarith
  have h7 := mul_le_mul_of_nonneg_left h2 h6
  have h8 := mul_le_mul_of_nonneg_left h3 h6
  fin_cases h
  · change max ‖(((1 - y) * (x - 1 / 2) : ℝ) : UnitAddCircle)‖
      ‖(((1 - y) * (-1 / 2) : ℝ) : UnitAddCircle)‖ = _
    rw [h1 _ h2, h1 _ h5.le, h5, max_eq_right h7]
    ring
  · change max ‖(((1 - y) * (1 / 2) : ℝ) : UnitAddCircle)‖
      ‖(((1 - y) * (x - 1 / 2) : ℝ) : UnitAddCircle)‖ = _
    rw [h1 _ h2, h1 _ h4.le, h4, max_eq_left h7]
    ring
  · change max ‖(((1 - y) * (1 / 2 - x) : ℝ) : UnitAddCircle)‖
      ‖(((1 - y) * (1 / 2) : ℝ) : UnitAddCircle)‖ = _
    rw [h1 _ h3, h1 _ h4.le, h4, max_eq_right h8]
    ring
  · change max ‖(((1 - y) * (-1 / 2) : ℝ) : UnitAddCircle)‖
      ‖(((1 - y) * (1 / 2 - x) : ℝ) : UnitAddCircle)‖ = _
    rw [h1 _ h3, h1 _ h5.le, h5, max_eq_left h8]
    ring

/-- Opposite sides of the square are glued. -/
theorem torusPoint_squareSide_add_two (h : Fin 4) (x : ℝ) :
    torusPoint (squareSide (h + 2) (1 - x)) = torusPoint (squareSide h x) := by
  refine torusPoint_eq_iff.2 ?_
  fin_cases h
  · change (∃ m : ℤ, 1 / 2 - (1 - x) = x - 1 / 2 + m) ∧ ∃ n : ℤ, (1 / 2 : ℝ) = -1 / 2 + n
    exact ⟨⟨0, by push_cast; ring⟩, 1, by norm_num⟩
  · change (∃ m : ℤ, (-1 / 2 : ℝ) = 1 / 2 + m) ∧ ∃ n : ℤ, 1 / 2 - (1 - x) = x - 1 / 2 + n
    exact ⟨⟨-1, by norm_num⟩, 0, by push_cast; ring⟩
  · change (∃ m : ℤ, 1 - x - 1 / 2 = 1 / 2 - x + m) ∧ ∃ n : ℤ, (-1 / 2 : ℝ) = 1 / 2 + n
    exact ⟨⟨0, by push_cast; ring⟩, -1, by norm_num⟩
  · change (∃ m : ℤ, (1 / 2 : ℝ) = -1 / 2 + m) ∧ ∃ n : ℤ, 1 - x - 1 / 2 = 1 / 2 - x + n
    exact ⟨⟨1, by norm_num⟩, 0, by push_cast; ring⟩

/-- Each side of the square begins where the one before it ends. -/
theorem squareSide_one (h : Fin 4) : squareSide h 1 = squareSide (h + 1) 0 := by
  fin_cases h
  · change ((1 - 1 / 2 : ℝ), (-1 / 2 : ℝ)) = (1 / 2, 0 - 1 / 2)
    norm_num
  · change ((1 / 2 : ℝ), (1 - 1 / 2 : ℝ)) = (1 / 2 - 0, 1 / 2)
    norm_num
  · change ((1 / 2 - 1 : ℝ), (1 / 2 : ℝ)) = (-1 / 2, 1 / 2 - 0)
    norm_num
  · change ((-1 / 2 : ℝ), (1 / 2 - 1 : ℝ)) = (0 - 1 / 2, -1 / 2)
    norm_num

namespace torusRose

theorem facePerm_apply : ∀ h : Fin 4, torusRose.facePerm h = h + 1 := by
  decide

/-- The map of the thickened fat graph to the torus. -/
def toTorus : torusRose.surface → UnitAddCircle × UnitAddCircle :=
  Quot.lift (r := torusRose.StripRel) (fun p => torusPoint (squarePoint p.1 p.2.1 p.2.2)) (by
    rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
    · simpa [squarePoint] using (torusPoint_squareSide_add_two h x).symm
    · refine Eq.trans ?_ (congrArg (torusPoint <| squarePoint · 0 y) (facePerm_apply h)).symm
      simp [squarePoint, squareSide_one])

theorem toTorus_stripPoint (h : Fin 4) (x : I) (y : Ico (0 : ℝ) 1) :
    toTorus (torusRose.stripPoint h x y) = torusPoint (squarePoint h x y) :=
  rfl

theorem continuous_toTorus : Continuous toTorus := by
  refine continuous_quot_lift _ (continuous_sigma fun h => continuous_torusPoint.comp ?_)
  exact (by fun_prop : Continuous fun p : I × Ico (0 : ℝ) 1 => 1 - (p.2 : ℝ)).smul
    ((continuous_squareSide h).comp (by fun_prop))

theorem toTorus_ne_zero (z : torusRose.surface) : toTorus z ≠ 0 := by
  obtain ⟨h, x, y⟩ := z
  intro h0
  have h1 := max_norm_squarePoint h x y
  rw [show torusPoint (squarePoint h x y) = 0 from h0] at h1
  have h2 := y.2.2
  simp at h1
  linarith

/-- The two strips along an edge are glued along it. -/
theorem stripPoint_add_two (h : Fin 4) (x : I) :
    torusRose.stripPoint (h + 2) (σ x) 0 = torusRose.stripPoint h x 0 :=
  stripPoint_opp torusRose h x

/-- The strip along a half-edge is glued to the next strip around the square. -/
theorem stripPoint_add_one (h : Fin 4) (y : Ico (0 : ℝ) 1) :
    torusRose.stripPoint (h + 1) 0 y = torusRose.stripPoint h 1 y :=
  (congrArg (torusRose.stripPoint · 0 y) (facePerm_apply h)).symm.trans
    (stripPoint_facePerm torusRose h y)

/-- All ends of the edges are the vertex. -/
theorem stripPoint_zero (h : Fin 4) :
    torusRose.stripPoint h 0 0 = torusRose.stripPoint (0 : Fin 4) 0 0 := by
  have h1 (h : Fin 4) : torusRose.stripPoint h 0 0 = torusRose.stripPoint (h + 3) 0 0 := by
    rw [← stripPoint_add_two h, symm_zero, ← stripPoint_add_one, add_assoc]
    rfl
  fin_cases h
  exacts [rfl, h1 1, (h1 2).trans (h1 1), h1 0 |>.symm]

/-- The two ends of every edge are the vertex. -/
theorem stripPoint_of_end (h : Fin 4) {x : I} (hx : x = 0 ∨ x = 1) :
    torusRose.stripPoint h x 0 = torusRose.stripPoint (0 : Fin 4) 0 0 := by
  rcases hx with rfl | rfl
  · exact stripPoint_zero h
  · rw [← stripPoint_add_one]
    exact stripPoint_zero _

/-- Points of the sides of the square agree only at its corners. -/
theorem stripPoint_eq_of_squareSide_eq {h h' : Fin 4} {x x' : I} (y : Ico (0 : ℝ) 1)
    (hs : squareSide h x = squareSide h' x') :
    torusRose.stripPoint h x y = torusRose.stripPoint h' x' y := by
  have key : h = h' ∧ (x : ℝ) = x' ∨ h' = h + 1 ∧ (x : ℝ) = 1 ∧ (x' : ℝ) = 0 ∨
      h = h' + 1 ∧ (x' : ℝ) = 1 ∧ (x : ℝ) = 0 := by
    obtain ⟨x, hx0, hx1⟩ := x
    obtain ⟨x', hx0', hx1'⟩ := x'
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    clear hs
    fin_cases h <;> fin_cases h' <;> simp [squareSide] at h1 h2 <;>
      first
      | exact Or.inl ⟨rfl, by linarith⟩
      | exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)
      | exfalso; linarith
  rcases key with ⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩ | ⟨rfl, hx', hx⟩
  · rw [Subtype.ext hx]
  · rw [show x = 1 from Subtype.ext hx, show x' = 0 from Subtype.ext hx', stripPoint_add_one]
  · rw [show x' = 1 from Subtype.ext hx', show x = 0 from Subtype.ext hx, stripPoint_add_one]

/-- Every point of the graph lies on one of the first two sides. -/
theorem exists_stripPoint_eq (h : Fin 4) (x : I) : ∃ (b : Bool) (x' : I),
    torusRose.stripPoint h x 0 = torusRose.stripPoint (if b then 1 else 0 : Fin 4) x' 0 := by
  fin_cases h
  exacts [⟨false, x, rfl⟩, ⟨true, x, rfl⟩, ⟨false, σ x, (stripPoint_add_two 2 x).symm⟩,
    ⟨true, σ x, (stripPoint_add_two 3 x).symm⟩]

/-- The parameters that are integers are the two ends. -/
theorem stripPoint_of_int (h : Fin 4) {x : I} {m : ℤ} (hx : (x : ℝ) = m) :
    torusRose.stripPoint h x 0 = torusRose.stripPoint (0 : Fin 4) 0 0 := by
  have h0 : (0 : ℝ) ≤ m := hx ▸ x.2.1
  have h1 : (m : ℝ) ≤ 1 := hx ▸ x.2.2
  have h2 : 0 ≤ m := by exact_mod_cast h0
  have h3 : m ≤ 1 := by exact_mod_cast h1
  refine stripPoint_of_end h ?_
  interval_cases m
  · exact Or.inl (Subtype.ext (by simpa using hx))
  · exact Or.inr (Subtype.ext (by simpa using hx))

/-- Two parameters that differ by an integer give the same point of an edge. -/
theorem stripPoint_of_eq_add_int (h : Fin 4) {x x' : I} {m : ℤ} (hx : (x : ℝ) = x' + m) :
    torusRose.stripPoint h x 0 = torusRose.stripPoint h x' 0 := by
  have h0 : (-1 : ℝ) ≤ m := by linarith [x.2.1, x'.2.2]
  have h1 : (m : ℝ) ≤ 1 := by linarith [x.2.2, x'.2.1]
  have h2 : -1 ≤ m := by exact_mod_cast h0
  have h3 : m ≤ 1 := by exact_mod_cast h1
  interval_cases m
  · rw [stripPoint_of_int h (x := x) (m := 0), stripPoint_of_int h (x := x') (m := 1)] <;>
      push_cast at hx ⊢ <;> linarith [x.2.1, x'.2.2]
  · rw [show x = x' from Subtype.ext (by simpa using hx)]
  · rw [stripPoint_of_int h (x := x) (m := 1), stripPoint_of_int h (x := x') (m := 0)] <;>
      push_cast at hx ⊢ <;> linarith [x.2.2, x'.2.1]

/-- Points of the first two sides give the same point of the torus only when they are the same point
of the graph. -/
theorem stripPoint_eq_of_torusPoint_eq (b b' : Bool) {x x' : I}
    (hz : torusPoint (squareSide (if b then 1 else 0) x) =
      torusPoint (squareSide (if b' then 1 else 0) x')) :
    torusRose.stripPoint (if b then 1 else 0 : Fin 4) x 0 =
      torusRose.stripPoint (if b' then 1 else 0 : Fin 4) x' 0 := by
  obtain ⟨⟨m, h1⟩, n, h2⟩ := torusPoint_eq_iff.1 hz
  cases b <;> cases b'
  · have h : (x : ℝ) - 1 / 2 = x' - 1 / 2 + m := h1
    exact stripPoint_of_eq_add_int _ (m := m) (by linarith)
  · have h : (x : ℝ) - 1 / 2 = 1 / 2 + m := h1
    have h' : (-1 / 2 : ℝ) = x' - 1 / 2 + n := h2
    rw [stripPoint_of_int _ (x := x) (m := m + 1) (by push_cast; linarith),
      stripPoint_of_int _ (x := x') (m := -n) (by push_cast; linarith)]
  · have h : (1 / 2 : ℝ) = x' - 1 / 2 + m := h1
    have h' : (x : ℝ) - 1 / 2 = -1 / 2 + n := h2
    rw [stripPoint_of_int _ (x := x) (m := n) (by linarith),
      stripPoint_of_int _ (x := x') (m := 1 - m) (by push_cast; linarith)]
  · have h : (x : ℝ) - 1 / 2 = x' - 1 / 2 + n := h2
    exact stripPoint_of_eq_add_int _ (m := n) (by linarith)

theorem injective_toTorus : Function.Injective toTorus := by
  rintro ⟨h, x, y⟩ ⟨h', x', y'⟩ hz
  change torusRose.stripPoint h x y = torusRose.stripPoint h' x' y'
  have hz' : torusPoint (squarePoint h x y) = torusPoint (squarePoint h' x' y') := hz
  obtain rfl : y = y' := by
    have h1 := max_norm_squarePoint h x y
    rw [hz', max_norm_squarePoint] at h1
    exact Subtype.ext (by linarith)
  rcases y.2.1.eq_or_lt with hy | hy
  · obtain rfl : y = 0 := Subtype.ext hy.symm
    obtain ⟨b, u, hu⟩ := exists_stripPoint_eq h x
    obtain ⟨b', u', hu'⟩ := exists_stripPoint_eq h' x'
    rw [hu, hu']
    have hz'' : toTorus (torusRose.stripPoint h x 0) = toTorus (torusRose.stripPoint h' x' 0) := hz
    rw [hu, hu', toTorus_stripPoint, toTorus_stripPoint] at hz''
    exact stripPoint_eq_of_torusPoint_eq b b' (by simpa [squarePoint] using hz'')
  · obtain ⟨⟨m, h1⟩, n, h2⟩ := torusPoint_eq_iff.1 hz'
    have hm := eq_zero_of_abs_lt (abs_squarePoint_lt h x hy).1 (abs_squarePoint_lt h' x' hy).1 h1
    have hn := eq_zero_of_abs_lt (abs_squarePoint_lt h x hy).2 (abs_squarePoint_lt h' x' hy).2 h2
    have hs : squarePoint h x y = squarePoint h' x' y :=
      Prod.ext (by simpa [hm] using h1) (by simpa [hn] using h2)
    exact stripPoint_eq_of_squareSide_eq y
      (smul_right_injective (ℝ × ℝ) (sub_pos.2 y.2.2).ne' hs)

/-- Every point of the square except its centre lies above one of its sides. -/
theorem exists_squarePoint {p : ℝ × ℝ} (h1 : |p.1| ≤ 1 / 2) (h2 : |p.2| ≤ 1 / 2) (h0 : p ≠ 0) :
    ∃ (h : Fin 4) (x : I) (y : Ico (0 : ℝ) 1), squarePoint h x y = p := by
  obtain ⟨u, v⟩ := p
  have key {a b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 2) (hab : |a| ≤ b) : ∃ (x : I) (y : Ico (0 : ℝ) 1),
      (1 - (y : ℝ)) * (1 / 2) = b ∧ (1 - (y : ℝ)) * (x - 1 / 2) = a := by
    rw [abs_le] at hab
    refine ⟨⟨a / (2 * b) + 1 / 2, ?_, ?_⟩, ⟨1 - 2 * b, by linarith, by linarith⟩, by ring, ?_⟩
    · have : -1 / 2 ≤ a / (2 * b) := (le_div_iff₀ (by linarith)).2 (by linarith)
      linarith
    · have : a / (2 * b) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith
    · change (1 - (1 - 2 * b)) * (a / (2 * b) + 1 / 2 - 1 / 2) = a
      field_simp
      ring
  rcases le_total |u| |v| with h | h
  · rcases lt_or_ge v 0 with hv | hv
    · rw [abs_of_neg hv] at h h2
      obtain ⟨x, y, hy, hx⟩ := key (by linarith) h2 h
      exact ⟨0, x, y, Prod.ext hx (show (1 - (y : ℝ)) * (-1 / 2) = v by linarith)⟩
    · rw [abs_of_nonneg hv] at h h2
      have hv' : 0 < v := hv.lt_of_ne fun h' => h0 (by
        rw [← h', abs_nonpos_iff] at h
        rw [h, ← h']
        rfl)
      obtain ⟨x, y, hy, hx⟩ := key hv' h2 ((abs_neg u).trans_le h)
      exact ⟨2, x, y, Prod.ext (show (1 - (y : ℝ)) * (1 / 2 - x) = u by linarith) hy⟩
  · rcases lt_or_ge u 0 with hu | hu
    · rw [abs_of_neg hu] at h h1
      obtain ⟨x, y, hy, hx⟩ := key (by linarith) h1 ((abs_neg v).trans_le h)
      exact ⟨3, x, y, Prod.ext (show (1 - (y : ℝ)) * (-1 / 2) = u by linarith)
        (show (1 - (y : ℝ)) * (1 / 2 - x) = v by linarith)⟩
    · rw [abs_of_nonneg hu] at h h1
      have hu' : 0 < u := hu.lt_of_ne fun h' => h0 (by
        rw [← h', abs_nonpos_iff] at h
        rw [h, ← h']
        rfl)
      obtain ⟨x, y, hy, hx⟩ := key hu' h1 h
      exact ⟨1, x, y, Prod.ext hy hx⟩

/-- The map of the thickened fat graph to the torus without the origin. -/
def toPunctured (z : torusRose.surface) : ({0}ᶜ : Set (UnitAddCircle × UnitAddCircle)) :=
  ⟨toTorus z, toTorus_ne_zero z⟩

theorem surjective_toPunctured : Function.Surjective toPunctured := by
  rintro ⟨z, hz⟩
  obtain ⟨p, h1, h2, rfl⟩ := exists_torusPoint z
  obtain ⟨h, x, y, rfl⟩ := exists_squarePoint h1 h2 (by rintro rfl; exact hz rfl)
  exact ⟨torusRose.stripPoint h x y, rfl⟩

theorem isClosedMap_toPunctured : IsClosedMap toPunctured := by
  intro C hC
  have hi : Topology.IsInducing fun p : I × Ico (0 : ℝ) 1 => ((p.1, p.2) : I × ℝ) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  choose K hK hKC using fun h : Fin 4 => hi.isClosed_iff.1
    (hC.preimage (continuous_stripPoint (Γ := torusRose) h))
  have hF (h : Fin 4) : Continuous fun p : I × ℝ => torusPoint (squarePoint h p.1 p.2) :=
    continuous_torusPoint.comp <| (by fun_prop : Continuous fun p : I × ℝ => 1 - p.2).smul
      ((continuous_squareSide h).comp (by fun_prop))
  refine isClosed_induced_iff.2 ⟨⋃ h, (fun p : I × ℝ => torusPoint (squarePoint h p.1 p.2)) ''
    (K h ∩ univ ×ˢ Icc 0 1), isClosed_iUnion_of_finite fun h => ?_, ?_⟩
  · exact (((isCompact_univ.prod isCompact_Icc).inter_left (hK h)).image (hF h)).isClosed
  · ext z
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨h, ⟨x, y⟩, ⟨hp, -, hy⟩, hz⟩
      have hy1 : y ≠ 1 := by
        rintro rfl
        exact z.2 (hz.symm.trans (by simp [squarePoint, torusPoint]))
      have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1, hy.2.lt_of_ne hy1⟩
      have hC' : (x, (⟨y, hy'⟩ : Ico (0 : ℝ) 1)) ∈
          (fun p : I × Ico (0 : ℝ) 1 => torusRose.stripPoint h p.1 p.2) ⁻¹' C := hKC h ▸ hp
      exact ⟨_, hC', Subtype.ext hz⟩
    · rintro ⟨⟨h, x, y⟩, hC', rfl⟩
      have hp : (x, y) ∈ (fun p : I × Ico (0 : ℝ) 1 => ((p.1, p.2) : I × ℝ)) ⁻¹' K h :=
        (hKC h).symm ▸ hC'
      exact ⟨h, (x, y), ⟨hp, trivial, y.2.1, y.2.2.le⟩, rfl⟩

/-- The thickened fat graph is the torus without the origin. -/
def homeomorph : torusRose.surface ≃ₜ ({0}ᶜ : Set (UnitAddCircle × UnitAddCircle)) :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨continuous_toTorus.subtype_mk _,
    isClosedMap_toPunctured, fun _ _ h => injective_toTorus (congrArg Subtype.val h),
    surjective_toPunctured⟩).homeomorph

theorem homeomorph_stripPoint (h : Fin 4) (x : I) (y : Ico (0 : ℝ) 1) :
    (homeomorph (torusRose.stripPoint h x y) : UnitAddCircle × UnitAddCircle) =
      torusPoint (squarePoint h x y) :=
  rfl

end torusRose

/-- The thickened fat graph is the complement of a finite set of points in the torus. -/
def torusHomeomorph : torusRose.surface ≃ₜ
    ((({0} : Finset (UnitAddCircle × UnitAddCircle)) : Set (UnitAddCircle × UnitAddCircle))ᶜ :
      Set (UnitAddCircle × UnitAddCircle)) :=
  torusRose.homeomorph.trans (.setCongr (by simp))

end Published5
