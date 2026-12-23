/-
The quarter turn of the punctured torus.
-/
import Canon.Lemmas.Published5.MovingLoops

/-!
# The quarter turn of the punctured torus

The quarter turn of the torus fixes the origin and takes the loops `a` and `b` of the fat graph
`torusRose` to `b` and `a⁻¹`.  When the vertex is moved once around `b`, the edge paths become `b`
and `b a⁻¹ b⁻¹`.

## Main definitions

* `Published5.torusQuarterTurn`: the quarter turn of the torus.
* `Published5.torusQuarterTurn.turnGraph`: the map of the thickened graph that it induces.
* `Published5.torusQuarterTurn.draggedPath`: the edge paths after the vertex has been moved.
* `Published5.torusQuarterTurn.drag`: the loops on the way.

## Main results

* `Published5.torusQuarterTurn.homotopic`: the quarter turn is homotopic to a map along these paths
  on the complement of the origin.
-/

noncomputable section

open Set unitInterval

namespace Published5

/-- The quarter turn of the torus. -/
def torusQuarterTurn : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace torusQuarterTurn

theorem apply_zero : torusQuarterTurn 0 = 0 := by
  ext <;> simp [torusQuarterTurn]

/-- The quarter turn takes every side of the square to the next one. -/
theorem apply_squareSide (h : Fin 4) (x : ℝ) :
    torusQuarterTurn (torusPoint (squareSide h x)) = torusPoint (squareSide (h + 1) x) := by
  have key (p : ℝ × ℝ) : torusQuarterTurn (torusPoint p) = torusPoint (-p.2, p.1) := rfl
  rw [key]
  refine congrArg torusPoint ?_
  fin_cases h
  · change (-(-1 / 2 : ℝ), x - 1 / 2) = (1 / 2, x - 1 / 2)
    norm_num
  · change (-(x - 1 / 2), (1 / 2 : ℝ)) = (1 / 2 - x, 1 / 2)
    norm_num
  · change (-(1 / 2 : ℝ), 1 / 2 - x) = (-1 / 2, 1 / 2 - x)
    norm_num
  · change (-(1 / 2 - x), (-1 / 2 : ℝ)) = (x - 1 / 2, -1 / 2)
    norm_num

/-- The quarter turn of the torus without the origin. -/
def punctured : C(({0}ᶜ : Set (UnitAddCircle × UnitAddCircle)),
    ({0}ᶜ : Set (UnitAddCircle × UnitAddCircle))) where
  toFun z := ⟨torusQuarterTurn z, fun h =>
    z.2 (torusQuarterTurn.injective (h.trans apply_zero.symm))⟩
  continuous_toFun := (torusQuarterTurn.continuous.comp continuous_subtype_val).subtype_mk _

/-- The quarter turn of the thickened graph. -/
def turnGraph : C(torusRose.surface, torusRose.surface) where
  toFun z := torusRose.homeomorph.symm (punctured (torusRose.homeomorph z))
  continuous_toFun := by fun_prop

theorem turnGraph_stripPoint (h : Fin 4) (x : I) :
    turnGraph (torusRose.stripPoint h x 0) = torusRose.stripPoint (h + 1) x 0 := by
  refine torusRose.homeomorph.injective (Subtype.ext ?_)
  refine (congrArg Subtype.val (torusRose.homeomorph.apply_symm_apply _)).trans ?_
  have e (h : Fin 4) : squarePoint h x (0 : Ico (0 : ℝ) 1) = squareSide h x := by
    simp [squarePoint]
  rw [torusRose.homeomorph_stripPoint, e, ← apply_squareSide, ← e]
  rfl

/-- The edge paths of the quarter turn after the vertex has been moved once around `b`. -/
def draggedPath (h : Fin 4) : List (Fin 4) := ![[1], [1, 2, 3], [3], [1, 0, 3]] h

/-- The image of the side `a` of the square when the vertex has been moved along a part of `b`. -/
def dragA (s x : ℝ) : ℝ × ℝ := (1 / 2, x - s - 1 / 2)

/-- The image of the side `b` of the square when the vertex has been moved along a part of `b`. -/
def dragB (s x : ℝ) : ℝ × ℝ :=
  (1 / 2 - max 0 (min ((1 + 2 * s) * x - s) 1),
    min ((1 + 2 * s) * x) s - max 0 ((1 + 2 * s) * x - s - 1) - s - 1 / 2)

/-- The half is not an integer. -/
theorem half_ne {m : ℤ} (h : (1 / 2 : ℝ) = m) : False := by
  have h1 : (2 * m : ℤ) = 1 := by
    have : (2 * m : ℝ) = 1 := by linarith
    exact_mod_cast this
  lia

/-- The loops on the way from the images of the sides of the square to the edge paths. -/
def drag : MovingLoops where
  a := dragA
  b := dragB
  continuous_a := by
    unfold dragA
    fun_prop
  continuous_b := by
    unfold dragB
    fun_prop
  a_ne s _ x _ h := by
    obtain ⟨⟨m, hm⟩, -⟩ := torusPoint_eq_iff.1 (show torusPoint (dragA s x) = torusPoint 0 from h)
    exact half_ne (m := m) (by simpa [dragA] using hm)
  b_ne s _ x _ h := by
    obtain ⟨⟨m, hm⟩, n, hn⟩ :=
      torusPoint_eq_iff.1 (show torusPoint (dragB s x) = torusPoint 0 from h)
    simp only [dragB, Prod.fst_zero, Prod.snd_zero, zero_add] at hm hn
    rcases le_total ((1 + 2 * s) * x - s) 0 with h0 | h0
    · rw [min_eq_left (by linarith), max_eq_left h0, sub_zero] at hm
      exact half_ne hm
    · rcases le_total ((1 + 2 * s) * x - s) 1 with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hn
        exact half_ne (m := -n) (by push_cast; linarith)
      · rw [min_eq_right h1, max_eq_right zero_le_one] at hm
        exact half_ne (m := -m) (by push_cast; linarith)
  a_one s _ := torusPoint_eq_iff.2 ⟨⟨0, by simp [dragA]⟩, 1, by simp [dragA]; ring⟩
  b_zero s hs := by
    have h0 : dragB s 0 = dragA s 0 := by
      simp only [dragA, dragB, mul_zero, zero_sub]
      rw [min_eq_left (by linarith [hs.1]), max_eq_left (by linarith [hs.1]), min_eq_left hs.1,
        max_eq_left (by linarith [hs.1]), sub_zero, sub_zero, zero_sub]
    rw [h0]
  b_one s hs := by
    refine torusPoint_eq_iff.2 ⟨⟨-1, ?_⟩, 0, ?_⟩
    · simp only [dragA, dragB, mul_one]
      rw [min_eq_right (by linarith [hs.1]), max_eq_right zero_le_one]
      norm_num
    · simp only [dragA, dragB, mul_one]
      rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.1])]
      push_cast
      ring

/-- At the end the side `a` runs along `b`. -/
theorem follows_dragA : Follows (dragA 1) [1] := by
  intro i s hs x h
  obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
  have h' : x = s := by simpa using h
  refine torusPoint_eq_iff.2 ?_
  change (∃ m : ℤ, (1 / 2 : ℝ) = 1 / 2 + m) ∧ ∃ n : ℤ, x - 1 - 1 / 2 = s - 1 / 2 + n
  exact ⟨⟨0, by simp⟩, -1, by rw [h']; push_cast; ring⟩

/-- At the end the side `b` runs along `b a⁻¹ b⁻¹`. -/
theorem follows_dragB : Follows (dragB 1) [1, 2, 3] := by
  intro i s hs x h
  obtain ⟨h0, h1⟩ := hs
  refine torusPoint_eq_iff.2 ?_
  have e : dragB 1 x = (1 / 2 - max 0 (min (3 * x - 1) 1),
      min (3 * x) 1 - max 0 (3 * x - 1 - 1) - 1 - 1 / 2) := by
    norm_num [dragB]
  rw [e]
  fin_cases i
  · have h' : 3 * x = s := by simpa using h
    change (∃ m : ℤ, 1 / 2 - max 0 (min (3 * x - 1) 1) = 1 / 2 + m) ∧
      ∃ n : ℤ, min (3 * x) 1 - max 0 (3 * x - 1 - 1) - 1 - 1 / 2 = s - 1 / 2 + n
    rw [h', min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left h1,
      max_eq_left (by linarith)]
    exact ⟨⟨0, by simp⟩, -1, by push_cast; ring⟩
  · have h' : 3 * x = 1 + s := by simpa using h
    change (∃ m : ℤ, 1 / 2 - max 0 (min (3 * x - 1) 1) = 1 / 2 - s + m) ∧
      ∃ n : ℤ, min (3 * x) 1 - max 0 (3 * x - 1 - 1) - 1 - 1 / 2 = 1 / 2 + n
    rw [h', min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith)]
    exact ⟨⟨0, by push_cast; ring⟩, -1, by norm_num⟩
  · have h' : 3 * x = 2 + s := by simpa using h
    change (∃ m : ℤ, 1 / 2 - max 0 (min (3 * x - 1) 1) = -1 / 2 + m) ∧
      ∃ n : ℤ, min (3 * x) 1 - max 0 (3 * x - 1 - 1) - 1 - 1 / 2 = 1 / 2 - s + n
    rw [h', min_eq_right (by linarith), max_eq_right zero_le_one, min_eq_right (by linarith),
      max_eq_right (by linarith)]
    exact ⟨⟨0, by norm_num⟩, -1, by push_cast; ring⟩

/-- The map of the thickened graph that takes every half-edge along its edge path. -/
theorem drag_last_stripPoint (h : Fin 4) (i : Fin (draggedPath h).length) (x s : I)
    (hx : (draggedPath h).length * (x : ℝ) = i + s) :
    drag.last (torusRose.stripPoint h x 0) = torusRose.stripPoint (draggedPath h)[i] s 0 :=
  drag.last_stripPoint (g := draggedPath) (by decide) follows_dragA follows_dragB h i x s hx

/-- The quarter turn is homotopic to this map on the complement of the origin. -/
theorem homotopic : (punctured.comp (toContinuousMap torusRose.homeomorph)).Homotopic
    ((toContinuousMap torusRose.homeomorph).comp drag.last) :=
  drag.homotopic punctured fun h x => by
    have hA (x : ℝ) : torusPoint (dragA 0 x) = torusPoint (squareSide 1 x) := by
      refine congrArg torusPoint ?_
      simp [dragA, squareSide]
    have hB {x : ℝ} (hx : x ∈ I) : torusPoint (dragB 0 x) = torusPoint (squareSide 2 x) := by
      refine torusPoint_eq_iff.2 ⟨⟨0, ?_⟩, -1, ?_⟩
      · change 1 / 2 - max 0 (min ((1 + 2 * 0) * x - 0) 1) = 1 / 2 - x + _
        simp [hx.1, hx.2]
      · change min ((1 + 2 * 0) * x) 0 - max 0 ((1 + 2 * 0) * x - 0 - 1) - 0 - 1 / 2 = 1 / 2 + _
        rw [min_eq_right (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
        norm_num
    have hx' : 1 - (x : ℝ) ∈ I := ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
    have key : torusPoint (drag.point h 0 x) = torusPoint (squareSide (h + 1) x) := by
      fin_cases h
      · exact hA x
      · exact hB x.2
      · exact (hA (1 - x)).trans (torusPoint_squareSide_add_two 3 x)
      · exact (hB hx').trans (torusPoint_squareSide_add_two 0 x)
    rw [key, ← apply_squareSide]
    exact congrArg torusQuarterTurn (by simp [torusRose.homeomorph_stripPoint, squarePoint])

end torusQuarterTurn

end Published5
