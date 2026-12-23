/-
The linear automorphism of the punctured torus with the matrix `[2, 1; 1, 1]`.
-/
import Canon.Lemmas.Published5.MovingLoops

/-!
# A pseudo-Anosov homeomorphism of the punctured torus

The linear automorphism of the torus with the matrix `[2, 1; 1, 1]` fixes the origin.  On the
complement of the origin it is homotopic to a map that takes the two loops `a` and `b` of the fat
graph `torusRose` along the edge paths `a a b` and `a b`.

## Main definitions

* `Published5.catMap`: the automorphism of the torus.
* `Published5.catGraphMap`: the edge paths.
* `Published5.catMap.alongPaths`: the map of the thickened graph along the edge paths.

## Main results

* `Published5.catMap.homotopic`: the automorphism is homotopic to this map on the complement of the
  origin.
-/

noncomputable section

open Set unitInterval

namespace Published5

/-- The linear automorphism of the torus with the matrix `[2, 1; 1, 1]`. -/
def catMap : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle where
  toFun p := (p.1 + p.1 + p.2, p.1 + p.2)
  invFun p := (p.1 - p.2, p.2 + p.2 - p.1)
  left_inv p := by
    ext
    · simp
    · simp
      abel
  right_inv p := by
    ext
    · simp
      abel
    · simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The graph map that takes the loops `a` and `b` to `a a b` and `a b`. -/
def catGraphMap (h : Fin 4) : List (Fin 4) := ![[0, 0, 1], [0, 1], [3, 2, 2], [3, 2]] h

namespace catMap

/-- The points of the plane on the way from the image of the side `a` of the square to the edge path
`a a b`, at the time `s`. -/
def slideA (s x : ℝ) : ℝ × ℝ :=
  ((1 - s) * (2 * x - 3 / 2) + s * (min (3 * x) 2 - 3 / 2),
    (1 - s) * (x - 1) + s * (max (3 * x - 2) 0 - 1 / 2))

/-- The points of the plane on the way from the image of the side `b` of the square to the edge path
`a b`, at the time `s`. -/
def slideB (s x : ℝ) : ℝ × ℝ :=
  ((1 - s) * (x + 1 / 2) + s * (min (2 * x) 1 + 1 / 2),
    (1 - s) * x + s * (max (2 * x - 1) 0 + 1 / 2))

/-- An integer that lies between two consecutive ones does not exist. -/
theorem not_between {m k : ℤ} (h1 : (k : ℝ) < m) (h2 : (m : ℝ) < k + 1) : False := by
  have h3 : k < m := by exact_mod_cast h1
  have h4 : m < k + 1 := by exact_mod_cast h2
  lia

/-- On the way from the image of the side `a` to its edge path no point is integral. -/
theorem torusPoint_slideA_ne {s x : ℝ} (hs : s ∈ I) (hx : x ∈ I) :
    torusPoint (slideA s x) ≠ 0 := by
  intro h0
  obtain ⟨⟨m, hm⟩, n, hn⟩ :=
    torusPoint_eq_iff.1 (show torusPoint (slideA s x) = torusPoint 0 from h0)
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hx0, hx1⟩ := hx
  simp only [slideA, Prod.fst_zero, Prod.snd_zero, zero_add] at hm hn
  have h1 : 0 ≤ (1 - s) * x := mul_nonneg (by linarith) hx0
  have h2 : 0 ≤ (1 - s) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  rcases le_total (3 * x) 2 with h | h
  · rw [min_eq_left h] at hm
    rw [max_eq_right (by linarith)] at hn
    rcases hs0.eq_or_lt with rfl | hs0
    · rcases hx0.eq_or_lt with rfl | hx0
      · exact not_between (m := m) (k := -2) (by push_cast; linarith) (by push_cast; linarith)
      · exact not_between (m := n) (k := -1) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_between (m := n) (k := -1) (by push_cast; linarith) (by push_cast; nlinarith)
  · rw [min_eq_right h] at hm
    rw [max_eq_left (by linarith)] at hn
    have h3 : (1 - s) * (1 - x) ≤ 1 / 3 := by nlinarith
    have h4 : m = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
        linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
        linarith
    subst h4
    have h5 : (1 - s) * (1 - x) = 1 / 4 := by push_cast at hm; linarith
    have h6 : 1 / 4 ≤ 1 - x := by nlinarith
    exact not_between (m := n) (k := -1) (by push_cast; nlinarith) (by push_cast; nlinarith)

/-- On the way from the image of the side `b` to its edge path no point is integral. -/
theorem torusPoint_slideB_ne {s x : ℝ} (hs : s ∈ I) (hx : x ∈ I) :
    torusPoint (slideB s x) ≠ 0 := by
  intro h0
  obtain ⟨⟨m, hm⟩, n, hn⟩ :=
    torusPoint_eq_iff.1 (show torusPoint (slideB s x) = torusPoint 0 from h0)
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hx0, hx1⟩ := hx
  simp only [slideB, Prod.fst_zero, Prod.snd_zero, zero_add] at hm hn
  have h1 : 0 ≤ (1 - s) * x := mul_nonneg (by linarith) hx0
  have h2 : 0 ≤ (1 - s) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  rcases le_total (2 * x) 1 with h | h
  · rw [min_eq_left h] at hm
    rw [max_eq_right (by linarith)] at hn
    rcases hs0.eq_or_lt with rfl | hs0
    · rcases hx0.eq_or_lt with rfl | hx0
      · exact not_between (m := m) (k := 0) (by push_cast; linarith) (by push_cast; linarith)
      · exact not_between (m := n) (k := 0) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_between (m := n) (k := 0) (by push_cast; linarith) (by push_cast; nlinarith)
  · rw [min_eq_right h] at hm
    rw [max_eq_left (by linarith)] at hn
    rcases hs0.eq_or_lt with rfl | hs0
    · rcases h.eq_or_lt with h | h
      · exact not_between (m := n) (k := 0) (by push_cast; linarith) (by push_cast; linarith)
      · exact not_between (m := m) (k := 1) (by push_cast; linarith) (by push_cast; linarith)
    · exact not_between (m := m) (k := 1) (by push_cast; nlinarith) (by push_cast; nlinarith)

/-- The loops that move from the images of the sides of the square to their edge paths. -/
def slide : MovingLoops where
  a := slideA
  b := slideB
  continuous_a := by
    unfold slideA
    fun_prop
  continuous_b := by
    unfold slideB
    fun_prop
  a_ne _ hs _ hx := torusPoint_slideA_ne hs hx
  b_ne _ hs _ hx := torusPoint_slideB_ne hs hx
  a_one s _ := torusPoint_eq_iff.2 ⟨⟨2, by norm_num [slideA]; ring⟩, 1, by norm_num [slideA]; ring⟩
  b_zero s _ := torusPoint_eq_iff.2 ⟨⟨2, by norm_num [slideA, slideB]; ring⟩, 1, by
    norm_num [slideA, slideB]; ring⟩
  b_one s _ := torusPoint_eq_iff.2 ⟨⟨3, by norm_num [slideA, slideB]; ring⟩, 2, by
    norm_num [slideA, slideB]; ring⟩

theorem catMap_torusPoint (p : ℝ × ℝ) :
    catMap (torusPoint p) = torusPoint (p.1 + p.1 + p.2, p.1 + p.2) :=
  rfl

/-- The loops begin at the images of the sides. -/
theorem torusPoint_slide_zero (h : Fin 4) (x : ℝ) :
    torusPoint (slide.point h 0 x) = catMap (torusPoint (squareSide h x)) := by
  have hA (x : ℝ) : torusPoint (slideA 0 x) = catMap (torusPoint (squareSide 0 x)) := by
    refine (congrArg torusPoint (Prod.ext ?_ ?_)).trans (catMap_torusPoint _).symm
    · change (1 - 0) * (2 * x - 3 / 2) + 0 * _ = x - 1 / 2 + (x - 1 / 2) + -1 / 2
      ring
    · change (1 - 0) * (x - 1) + 0 * _ = x - 1 / 2 + -1 / 2
      ring
  have hB (x : ℝ) : torusPoint (slideB 0 x) = catMap (torusPoint (squareSide 1 x)) := by
    refine (congrArg torusPoint (Prod.ext ?_ ?_)).trans (catMap_torusPoint _).symm
    · change (1 - 0) * (x + 1 / 2) + 0 * _ = 1 / 2 + 1 / 2 + (x - 1 / 2)
      ring
    · change (1 - 0) * x + 0 * _ = 1 / 2 + (x - 1 / 2)
      ring
  fin_cases h
  · exact hA x
  · exact hB x
  · exact (hA (1 - x)).trans (congrArg catMap (torusPoint_squareSide_add_two 2 x))
  · exact (hB (1 - x)).trans (congrArg catMap (torusPoint_squareSide_add_two 3 x))

/-- The side `a` runs along `a a b` at the end. -/
theorem follows_slideA : Follows (slideA 1) [0, 0, 1] := by
  intro i s hs x h
  obtain ⟨h0, h1⟩ := hs
  refine torusPoint_eq_iff.2 ?_
  fin_cases i
  · have h' : 3 * x = s := by simpa using h
    change (∃ m : ℤ, (1 - 1) * _ + 1 * (min (3 * x) 2 - 3 / 2) = s - 1 / 2 + m) ∧
      ∃ n : ℤ, (1 - 1) * _ + 1 * (max (3 * x - 2) 0 - 1 / 2) = -1 / 2 + n
    rw [min_eq_left (by linarith), max_eq_right (by linarith), h']
    exact ⟨⟨-1, by push_cast; ring⟩, 0, by push_cast; ring⟩
  · have h' : 3 * x = 1 + s := by simpa using h
    change (∃ m : ℤ, (1 - 1) * _ + 1 * (min (3 * x) 2 - 3 / 2) = s - 1 / 2 + m) ∧
      ∃ n : ℤ, (1 - 1) * _ + 1 * (max (3 * x - 2) 0 - 1 / 2) = -1 / 2 + n
    rw [min_eq_left (by linarith), max_eq_right (by linarith), h']
    exact ⟨⟨0, by push_cast; ring⟩, 0, by push_cast; ring⟩
  · have h' : 3 * x = 2 + s := by simpa using h
    change (∃ m : ℤ, (1 - 1) * _ + 1 * (min (3 * x) 2 - 3 / 2) = 1 / 2 + m) ∧
      ∃ n : ℤ, (1 - 1) * _ + 1 * (max (3 * x - 2) 0 - 1 / 2) = s - 1 / 2 + n
    rw [min_eq_right (by linarith), max_eq_left (by linarith), h']
    exact ⟨⟨0, by push_cast; ring⟩, 0, by push_cast; ring⟩

/-- The side `b` runs along `a b` at the end. -/
theorem follows_slideB : Follows (slideB 1) [0, 1] := by
  intro i s hs x h
  obtain ⟨h0, h1⟩ := hs
  refine torusPoint_eq_iff.2 ?_
  fin_cases i
  · have h' : 2 * x = s := by simpa using h
    change (∃ m : ℤ, (1 - 1) * _ + 1 * (min (2 * x) 1 + 1 / 2) = s - 1 / 2 + m) ∧
      ∃ n : ℤ, (1 - 1) * _ + 1 * (max (2 * x - 1) 0 + 1 / 2) = -1 / 2 + n
    rw [min_eq_left (by linarith), max_eq_right (by linarith), h']
    exact ⟨⟨1, by push_cast; ring⟩, 1, by push_cast; ring⟩
  · have h' : 2 * x = 1 + s := by simpa using h
    change (∃ m : ℤ, (1 - 1) * _ + 1 * (min (2 * x) 1 + 1 / 2) = 1 / 2 + m) ∧
      ∃ n : ℤ, (1 - 1) * _ + 1 * (max (2 * x - 1) 0 + 1 / 2) = s - 1 / 2 + n
    rw [min_eq_right (by linarith), max_eq_left (by linarith), h']
    exact ⟨⟨1, by push_cast; ring⟩, 1, by push_cast; ring⟩

theorem catMap_zero : catMap 0 = 0 := by
  ext <;> simp [catMap]

/-- The automorphism of the torus without the origin. -/
def punctured : C(({0}ᶜ : Set (UnitAddCircle × UnitAddCircle)),
    ({0}ᶜ : Set (UnitAddCircle × UnitAddCircle))) where
  toFun z := ⟨catMap z, fun h => z.2 (catMap.injective (h.trans catMap_zero.symm))⟩
  continuous_toFun := (catMap.continuous.comp continuous_subtype_val).subtype_mk _

/-- The map of the thickened graph that takes every half-edge along its edge path. -/
def alongPaths : C(torusRose.surface, torusRose.surface) := slide.last

/-- The map takes every half-edge with constant speed along its edge path. -/
theorem alongPaths_stripPoint (h : Fin 4) (i : Fin (catGraphMap h).length) (x s : I)
    (hx : (catGraphMap h).length * (x : ℝ) = i + s) :
    alongPaths (torusRose.stripPoint h x 0) = torusRose.stripPoint (catGraphMap h)[i] s 0 :=
  slide.last_stripPoint (g := catGraphMap) (by decide) follows_slideA follows_slideB h i x s hx

/-- The homotopy from the automorphism to the map along the edge paths. -/
theorem homotopic : (punctured.comp (toContinuousMap torusRose.homeomorph)).Homotopic
    ((toContinuousMap torusRose.homeomorph).comp alongPaths) :=
  slide.homotopic punctured fun h x => by
    refine .trans ?_ (torusPoint_slide_zero h x).symm
    exact congrArg catMap (by simp [torusRose.homeomorph_stripPoint, squarePoint])

end catMap

end Published5
