/-
A solid torus cut into tetrahedra.
-/
import Canon.Lemmas.CombinatorialMap.ThetaCellulation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A solid torus cut into tetrahedra

A solid torus is made of `N` cylinders. The base of a cylinder is the square of the points `(x, y)`
with `|x| + |y| ≤ 1`, pushed out to the round disc, and its height `z` runs from `-1` to `1`. On the
next cylinder the coordinates have been turned by a quarter.

The coordinate planes cut the cylinder into eight octants. Each of them is cut into five tetrahedra.
They belong to the barycentric subdivision of a ball with four faces: the bottom, the top and two
hexagons on the side, each round an end of the axis of `x`. At the ends of the axis of `y` the
hexagons meet in an edge that goes from the bottom to the top.

## Main definitions

* `FurtherNotions.BoundaryStrings.TorusLattice.placeAt`: the point with given coordinates in a cylinder.
* `FurtherNotions.BoundaryStrings.TorusLattice.Cell`: the tetrahedra of a cylinder.
* `FurtherNotions.BoundaryStrings.TorusLattice.coords`: the coordinates of a point of a tetrahedron.

## Main results

* `FurtherNotions.BoundaryStrings.TorusLattice.placeAt_eq_placeAt`: when two places agree.
* `FurtherNotions.BoundaryStrings.TorusLattice.eq_of_coords_eq`: when two points of tetrahedra agree.
-/

namespace FurtherNotions.BoundaryStrings.TorusLattice

/-! ### The square and the disc -/

section Round

open Complex

/-- The sum of the sizes of the two coordinates. -/
def taxi (v : ℂ) : ℝ := |v.re| + |v.im|

/-- It is homogeneous. -/
theorem taxi_smul (r : ℝ) (v : ℂ) : taxi (r • v) = |r| * taxi v := by
  simp [taxi, abs_mul, mul_add]

/-- It is positive away from zero. -/
theorem taxi_pos {v : ℂ} (hv : v ≠ 0) : 0 < taxi v :=
  (norm_pos_iff.2 hv).trans_le (Complex.norm_le_abs_re_add_abs_im v)

/-- The square is pushed out radially onto the disc. -/
noncomputable def round (v : ℂ) : ℂ := (taxi v / ‖v‖ : ℝ) • v

/-- The disc is pushed in radially onto the square. -/
noncomputable def square (v : ℂ) : ℂ := (‖v‖ / taxi v : ℝ) • v

/-- The boundary of the square goes to the circle. -/
theorem norm_round (v : ℂ) : ‖round v‖ = taxi v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [round, taxi]
  · have := taxi_pos hv
    rw [round, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

/-- A quarter turn of the square is one of the disc. -/
theorem round_neg_I_mul (v : ℂ) : round (-I * v) = -I * round v := by
  have h : taxi (-I * v) = taxi v := by simp [taxi, add_comm]
  rw [round, round, h, norm_mul, norm_neg, norm_I, one_mul, mul_smul_comm]

/-- Every point of the disc comes from the square. -/
theorem round_square (v : ℂ) : round (square v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [round, square]
  · have h := taxi_pos hv
    have h' := norm_pos_iff.2 hv
    rw [round, square, taxi_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ v
    field_simp

/-- Different points of the square go to different points of the disc. -/
theorem square_round (v : ℂ) : square (round v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [round, square]
  · have h := taxi_pos hv
    have h' := norm_pos_iff.2 hv
    rw [square, round, taxi_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ v
    field_simp

/-- Pushing out is continuous. -/
theorem continuous_round : Continuous round := by
  rw [continuous_iff_continuousAt]
  intro v
  have ht : Continuous taxi := (continuous_re.abs).add continuous_im.abs
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : round 0 = 0 := by simp [round]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun v => (norm_round v).le) ?_
    simpa [taxi] using ht.tendsto 0
  · exact (ht.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hv)).smul
      continuousAt_id

end Round

/-! ### The cylinders -/

section Place

open Complex

variable {N : ℕ} [NeZero N]

/-- The point with the coordinates `p` in the cylinder `b`, whose base is turned by a quarter on the
way from the bottom to the top. -/
noncomputable def placeAt (b : ZMod N) (p : Fin 3 → ℝ) : ℂ × Circle :=
  (round (p 0 + p 1 * I) * Circle.exp (-(Real.pi / 4) * (1 + p 2)),
    ZMod.toCircle b * Circle.exp (Real.pi / N * (1 + p 2)))

/-- The place depends continuously on the coordinates. -/
theorem continuous_placeAt (b : ZMod N) : Continuous (placeAt b) := by
  have h := continuous_round
  unfold placeAt
  fun_prop

/-- The distance of a place from the core of the solid torus. -/
theorem norm_placeAt (b : ZMod N) (p : Fin 3 → ℝ) : ‖(placeAt b p).1‖ = |p 0| + |p 1| := by
  rw [placeAt, norm_mul, Circle.norm_coe, mul_one, norm_round]
  simp [taxi]

/-- The angle of the bottom of a cylinder. -/
theorem toCircle_intCast_eq (j : ℤ) :
    ZMod.toCircle (j : ZMod N) = Circle.exp (2 * Real.pi * j / N) := by
  refine Circle.ext ?_
  rw [ZMod.toCircle_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The top of a cylinder is the bottom of the next one, with the coordinates turned. -/
theorem placeAt_add_one {b : ZMod N} {p : Fin 3 → ℝ} (h : p 2 = 1) :
    placeAt (b + 1) ![p 1, -p 0, -1] = placeAt b p := by
  refine Prod.ext ?_ ?_
  · have h₁ : round (p 1 + (-p 0 : ℝ) * I) = -I * round (p 0 + p 1 * I) := by
      rw [← round_neg_I_mul]
      congr 1
      push_cast
      linear_combination (p 1 : ℂ) * I_mul_I
    have h₂ : (Circle.exp (-(Real.pi / 4) * (1 + 1)) : ℂ) = -I := by
      rw [Circle.coe_exp, show ((-(Real.pi / 4) * (1 + 1) : ℝ) : ℂ) * I = -(Real.pi / 2 * I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    simp only [placeAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h]
    rw [h₁, h₂]
    simp
    ring
  · have h₁ : ZMod.toCircle (1 : ZMod N) = Circle.exp (Real.pi / N * (1 + 1)) := by
      have := toCircle_intCast_eq (N := N) 1
      rw [Int.cast_one] at this
      rw [this]
      congr 1
      push_cast
      ring
    simp [placeAt, AddChar.map_add_eq_mul, h₁, h]

/-- At one height the first coordinate of a place determines the point. -/
theorem eq_of_placeAt_fst_eq {b c : ZMod N} {p q : Fin 3 → ℝ} (h2 : p 2 = q 2)
    (h : (placeAt b p).1 = (placeAt c q).1) : p = q := by
  simp only [placeAt, h2] at h
  have h := congrArg square (mul_right_cancel₀ (Circle.coe_ne_zero _) h)
  rw [square_round, square_round] at h
  funext i
  fin_cases i
  exacts [by simpa using congrArg re h, by simpa using congrArg im h, h2]

/-- Two places agree only if the points are the same or one of them is on the top of a cylinder and
the other one is the same point on the bottom of the next. -/
theorem placeAt_eq_placeAt {b c : ZMod N} {p q : Fin 3 → ℝ} (hp : |p 2| ≤ 1) (hq : |q 2| ≤ 1)
    (h : placeAt b p = placeAt c q) : (b = c ∧ p = q) ∨
      (c = b + 1 ∧ p 2 = 1 ∧ q = ![p 1, -p 0, -1]) ∨
        (b = c + 1 ∧ q 2 = 1 ∧ p = ![q 1, -q 0, -1]) := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.1 hp
  obtain ⟨hq₁, hq₂⟩ := abs_le.1 hq
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p 2 - q 2 = 2 * (l - m + k * N : ℤ) := by
    have h := congrArg Prod.snd h
    simp only [placeAt, toCircle_intCast_eq, ← Circle.exp_add, Circle.exp_eq_exp] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    push_cast
    field_simp at hk
    linarith
  set d : ℤ := l - m + k * N
  have hd : (l : ZMod N) = m + d := by simp [d]
  have hd₁ : -1 ≤ d := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ d)
  have hd₂ : d ≤ 1 := by exact_mod_cast (by linarith : (d : ℝ) ≤ 1)
  obtain h0 | h0 | h0 : d = 0 ∨ d = 1 ∨ d = -1 := by omega
  · rw [h0] at hd hk
    exact Or.inl ⟨by simp [hd], eq_of_placeAt_fst_eq (by simpa [sub_eq_zero] using hk)
      (congrArg Prod.fst h)⟩
  · rw [h0] at hd hk
    push_cast at hk hd
    have hp1 : p 2 = 1 := by linarith
    exact Or.inr (Or.inl ⟨hd, hp1, eq_of_placeAt_fst_eq (by simp; linarith)
      (congrArg Prod.fst (h.symm.trans (placeAt_add_one hp1).symm))⟩)
  · rw [h0] at hd hk
    push_cast at hk hd
    have hq1 : q 2 = 1 := by linarith
    exact Or.inr (Or.inr ⟨by rw [hd]; ring, hq1, eq_of_placeAt_fst_eq (by simp; linarith)
      (congrArg Prod.fst (h.trans (placeAt_add_one hq1).symm))⟩)

/-- The cylinders cover the solid torus. -/
theorem exists_placeAt_eq {z : ℂ} (hz : ‖z‖ ≤ 1) (u : Circle) : ∃ (b : ZMod N) (p : Fin 3 → ℝ),
    |p 0| + |p 1| ≤ 1 ∧ |p 2| ≤ 1 ∧ placeAt b p = (z, u) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  let x : ℝ := θ * N / (2 * Real.pi)
  let w : Circle := Circle.exp (-(Real.pi / 4) * (1 + (2 * Int.fract x - 1)))
  have hv : round (square (z * w⁻¹)) = z * w⁻¹ := round_square _
  have hf := (Int.fract_lt_one x).le
  refine ⟨(⌊x⌋ : ℤ), ![(square (z * w⁻¹)).re, (square (z * w⁻¹)).im, 2 * Int.fract x - 1],
    ?_, abs_le.2 ⟨by simp, by simp; linarith⟩, Prod.ext ?_ ?_⟩
  · change taxi (square (z * w⁻¹)) ≤ 1
    rwa [← norm_round, hv, norm_mul, Circle.norm_coe, mul_one]
  · have h : (((square (z * w⁻¹)).re : ℂ) + (square (z * w⁻¹)).im * I) = square (z * w⁻¹) :=
      re_add_im _
    simp only [placeAt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h, hv]
    exact inv_mul_cancel_right₀ (Circle.coe_ne_zero w) z
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    simp only [placeAt, toCircle_intCast_eq, ← Circle.exp_add]
    congr 1
    have : θ = 2 * Real.pi * x / N := by
      simp only [x]
      field_simp
    rw [this]
    simp only [Matrix.cons_val]
    linear_combination (2 * Real.pi / N) * Int.floor_add_fract x

end Place

/-! ### The tetrahedra of a cylinder -/

open CombinatorialMapB.ThetaSphere

/-- The sizes of the three coordinates of a point in the tetrahedron `k` of an octant. The first two
tetrahedra lie on the bottom or the top, the others on a hexagon. -/
noncomputable def size (k : Fin 5) (t : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![![t 0 + t 1 / 2, t 1 / 2, t 0 + t 1 + t 2], ![t 1 / 2, t 0 + t 1 / 2, t 0 + t 1 + t 2],
    ![t 0 + t 1 / 2 + t 2, t 1 / 2, t 0 + t 1], ![t 1 / 2 + t 2, t 0 + t 1 / 2, t 0 + t 1],
    ![t 2, t 0 + t 1, t 0]] k

/-- Sizes are not negative. -/
theorem size_nonneg (k : Fin 5) {t : Fin 4 → ℝ} (ht : ∀ i, 0 ≤ t i) (i : Fin 3) :
    0 ≤ size k t i := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  fin_cases i <;> fin_cases k <;> simp [size] <;> positivity

/-- The sizes determine the barycentric coordinates. -/
theorem eq_of_size_eq {k l : Fin 5} {s t : Fin 4 → ℝ} (hs : s ∈ stdSimplex ℝ (Fin 4))
    (ht : t ∈ stdSimplex ℝ (Fin 4)) (h : size k s = size l t) : s = t := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  obtain ⟨hs, hs1⟩ := hs
  obtain ⟨ht, ht1⟩ := ht
  have hs0 := hs 0
  have hs1' := hs 1
  have hs2 := hs 2
  have ht0 := ht 0
  have ht1' := ht 1
  have ht2 := ht 2
  rw [Fin.sum_univ_four] at hs1 ht1
  clear hs ht h
  have key : s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2 ∧ s 3 = t 3 := by
    fin_cases k <;> fin_cases l <;> simp [size] at h0 h1 h2 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  funext i
  fin_cases i
  exacts [key.1, key.2.1, key.2.2.1, key.2.2.2]

/-- The five tetrahedra cover the octant. -/
theorem exists_size_eq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hxy : x + y ≤ 1)
    (hz1 : z ≤ 1) : ∃ k, ∃ t ∈ stdSimplex ℝ (Fin 4), size k t = ![x, y, z] := by
  have key (k : Fin 5) (t0 t1 t2 t3 : ℝ) (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
      (h : t0 + t1 + t2 + t3 = 1) (hk : size k ![t0, t1, t2, t3] = ![x, y, z]) :
      ∃ k, ∃ t ∈ stdSimplex ℝ (Fin 4), size k t = ![x, y, z] :=
    ⟨k, ![t0, t1, t2, t3], ⟨fun i => by fin_cases i; exacts [h0, h1, h2, h3],
      by rw [Fin.sum_univ_four]; exact h⟩, hk⟩
  have hvec {a b c : ℝ} (ha : a = x) (hb : b = y) (hc : c = z) : ![a, b, c] = ![x, y, z] := by
    rw [ha, hb, hc]
  rcases le_total (x + y) z with h | h
  · rcases le_total y x with h' | h'
    · exact key 0 (x - y) (2 * y) (z - (x + y)) (1 - z) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) (hvec (by simp) (by simp) (by simp; ring))
    · exact key 1 (y - x) (2 * x) (z - (x + y)) (1 - z) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) (hvec (by simp) (by simp) (by simp; ring))
  · rcases le_total z y with h' | h'
    · exact key 4 z (y - z) x (1 - (x + y)) (by linarith) (by linarith) (by linarith)
        (by linarith) (by ring) (hvec (by simp) (by simp) (by simp))
    · rcases le_total (2 * y) z with h'' | h''
      · exact key 2 (z - 2 * y) (2 * y) (x + y - z) (1 - (x + y)) (by linarith) (by linarith)
          (by linarith) (by linarith) (by ring) (hvec (by simp; ring) (by simp) (by simp))
      · exact key 3 (2 * y - z) (2 * (z - y)) (x + y - z) (1 - (x + y)) (by linarith) (by linarith)
          (by linarith) (by linarith) (by ring) (hvec (by simp) (by simp; ring) (by simp; ring))

/-- The tetrahedra of a cylinder: the octant, given by the coordinates that are negative, and the
number in this octant. -/
abbrev Cell : Type := Bool × Bool × Bool × Fin 5

/-- The coordinates of a point of a tetrahedron. -/
noncomputable def coords : Cell → (Fin 4 → ℝ) → Fin 3 → ℝ
  | (a, b, c, k), t => ![(bif a then -1 else 1) * size k t 0, (bif b then -1 else 1) * size k t 1,
    (bif c then -1 else 1) * size k t 2]

/-- The coordinates depend continuously on the point. -/
theorem continuous_coords (c : Cell) : Continuous (coords c) := by
  obtain ⟨a, b, c, k⟩ := c
  refine continuous_pi fun i => ?_
  fin_cases i <;> fin_cases k <;> simp [coords, size] <;> fun_prop

/-- The tetrahedra lie in the cylinder. -/
theorem abs_coords_le (c : Cell) {t : Fin 4 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 4)) :
    |coords c t 0| + |coords c t 1| ≤ 1 ∧ |coords c t 2| ≤ 1 := by
  obtain ⟨x, y, z, k⟩ := c
  have habs (a : Bool) {r : ℝ} (hr : 0 ≤ r) : |(bif a then -1 else 1) * r| = r := by
    cases a <;> simp [abs_of_nonneg hr]
  have h0 := ht.1 0
  have h1 := ht.1 1
  have h2 := ht.1 2
  have h3 := ht.1 3
  have hsum := ht.2
  rw [Fin.sum_univ_four] at hsum
  have hs := size_nonneg k ht.1
  change |(bif x then -1 else 1) * size k t 0| + |(bif y then -1 else 1) * size k t 1| ≤ 1 ∧
    |(bif z then -1 else 1) * size k t 2| ≤ 1
  rw [habs x (hs 0), habs y (hs 1), habs z (hs 2)]
  clear hs
  fin_cases k <;> simp [size] <;> constructor <;> linarith

/-- The tetrahedra cover the cylinder. -/
theorem exists_coords_eq {p : Fin 3 → ℝ} (hp : |p 0| + |p 1| ≤ 1) (hp2 : |p 2| ≤ 1) :
    ∃ c, ∃ t ∈ stdSimplex ℝ (Fin 4), coords c t = p := by
  have hsign (x : ℝ) : ∃ a : Bool, (bif a then -1 else 1) * |x| = x := by
    obtain ⟨a, t, ht, h⟩ := exists_sign x
    refine ⟨a, ?_⟩
    rw [← h, abs_mul, abs_of_nonneg ht]
    cases a <;> simp
  obtain ⟨a, ha⟩ := hsign (p 0)
  obtain ⟨b, hb⟩ := hsign (p 1)
  obtain ⟨c, hc⟩ := hsign (p 2)
  obtain ⟨k, t, ht, h⟩ := exists_size_eq (abs_nonneg _) (abs_nonneg _) (abs_nonneg (p 2)) hp hp2
  refine ⟨(a, b, c, k), t, ht, funext fun i => ?_⟩
  rw [coords, h]
  fin_cases i
  exacts [ha, hb, hc]

/-- The tetrahedron across the facet opposite to the vertex `i`, in the same cylinder. -/
def turn (i : Fin 3) : Cell → Cell
  | (a, b, c, k) => ![(a, b, xor c (k = 4), ![1, 0, 3, 2, 4] k),
    (xor a (k = 1), xor b (k = 0 ∨ k = 2), c, ![0, 1, 2, 4, 3] k),
    (xor a (k = 4), b, c, ![2, 3, 0, 1, 4] k)] i

/-- On the common facet the coordinates agree. -/
theorem coords_turn {i : Fin 3} {t : Fin 4 → ℝ} (ht : t i.castSucc = 0) (c : Cell) :
    coords (turn i c) t = coords c t := by
  obtain ⟨a, b, c, k⟩ := c
  fin_cases i <;> simp at ht <;> fin_cases k <;> simp [turn, coords, size, ht]

/-- The tetrahedron across the bottom or the top, and how many cylinders further it is. -/
def glue : Cell → ℤ × Cell
  | (a, b, false, k) => (1, b, !a, true, ![1, 0, 2, 3, 4] k)
  | (a, b, true, k) => (-1, !b, a, false, ![1, 0, 2, 3, 4] k)

/-- The coordinates of the points on the top of a cylinder in the next one. -/
theorem coords_glue {c : Cell} (hc : c.2.2.2 ≤ 1) (hc' : c.2.2.1 = false) {t : Fin 4 → ℝ}
    (ht : t ∈ stdSimplex ℝ (Fin 4)) (h3 : t 3 = 0) :
    coords c t 2 = 1 ∧ coords (glue c).2 t = ![coords c t 1, -coords c t 0, -1] := by
  have hsum := ht.2
  rw [Fin.sum_univ_four, h3, add_zero] at hsum
  obtain ⟨x, y, _ | _, k⟩ := c
  · constructor
    · fin_cases k <;> simp at hc <;> simpa [coords, size] using hsum
    · funext i
      fin_cases i <;> fin_cases k <;> cases x <;> simp at hc <;> simp [coords, size, glue, hsum]
  · exact Bool.noConfusion hc'

/-- On the common facet of two cylinders the places agree. -/
theorem placeAt_glue {N : ℕ} [NeZero N] (b : ZMod N) {c : Cell} (hc : c.2.2.2 ≤ 1)
    {t : Fin 4 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 4)) (h3 : t 3 = 0) :
    placeAt (b + ((glue c).1 : ZMod N)) (coords (glue c).2 t) = placeAt b (coords c t) := by
  have key (b : ZMod N) (c : Cell) (hc : c.2.2.2 ≤ 1) (hc' : c.2.2.1 = false) :
      placeAt (b + 1) (coords (glue c).2 t) = placeAt b (coords c t) := by
    obtain ⟨h₁, h₂⟩ := coords_glue hc hc' ht h3
    rw [← placeAt_add_one h₁, h₂]
  obtain ⟨x, y, _ | _, k⟩ := c
  · simpa [glue] using key b (x, y, false, k) hc rfl
  · obtain ⟨h₁, h₂⟩ := (by decide : ∀ (x y : Bool) (k : Fin 5), k ≤ 1 →
      (glue (x, y, true, k)).2.2.2.2 ≤ 1 ∧ (glue (glue (x, y, true, k)).2).2 = (x, y, true, k))
        x y k hc
    have h := key (b - 1) (glue (x, y, true, k)).2 h₁ rfl
    rw [sub_add_cancel, h₂] at h
    rw [h]
    simp [glue, sub_eq_add_neg]

/-- The points on the top of a cylinder lie in tetrahedra there. -/
theorem exists_coords_eq_of_top {c : Cell} {t : Fin 4 → ℝ} (ht : t ∈ stdSimplex ℝ (Fin 4))
    (h : coords c t 2 = 1) :
    t 3 = 0 ∧ ∃ d : Cell, d.2.2.2 ≤ 1 ∧ d.2.2.1 = false ∧ coords d t = coords c t := by
  obtain ⟨x, y, z, k⟩ := c
  have h0 := ht.1 0
  have h1 := ht.1 1
  have h2 := ht.1 2
  have h3 := ht.1 3
  have hsum := ht.2
  rw [Fin.sum_univ_four] at hsum
  have h₀ : (0 : Fin 5) ≤ 1 := by decide
  have h₁ : (1 : Fin 5) ≤ 1 := le_rfl
  cases z
  · fin_cases k <;> simp [coords, size] at h
    · exact ⟨by linarith, (x, y, false, 0), h₀, rfl, rfl⟩
    · exact ⟨by linarith, (x, y, false, 1), h₁, rfl, rfl⟩
    · exact ⟨by linarith, turn 2 (x, y, false, 2), h₀, rfl, coords_turn (by simp; linarith) _⟩
    · exact ⟨by linarith, turn 2 (x, y, false, 3), h₁, rfl, coords_turn (by simp; linarith) _⟩
    · exact ⟨by linarith, turn 2 (turn 1 (x, y, false, 4)), h₁, rfl,
        (coords_turn (by simp; linarith) _).trans (coords_turn (by simp; linarith) _)⟩
  · have h := size_nonneg k ht.1 2
    simp [coords] at *
    linarith

/-- Ways from one tetrahedron of an octant to another. -/
def way : Fin 5 → Fin 5 → List (Fin 3) :=
  ![![[], [0], [2], [2, 0], [2, 0, 1]], ![[0], [], [2, 0], [2], [2, 1]],
    ![[2], [0, 2], [], [0], [0, 1]], ![[0, 2], [2], [0], [], [1]],
    ![[1, 0, 2], [1, 2], [1, 0], [1], []]]

/-- Ways from a tetrahedron to its mirror image in a coordinate plane. -/
def mirrorWay : Fin 3 → Fin 5 → List (Fin 3) :=
  ![![[0, 1, 0], [1], [2, 0, 1, 0, 2], [2, 1, 2], [2]],
    ![[1], [0, 1, 0], [1], [0, 1, 0], [1, 0, 1, 0, 1]],
    ![[2, 0, 1, 0, 1, 0, 2], [2, 1, 0, 1, 2], [0, 1, 0, 1, 0], [1, 0, 1], [0]]]

/-- Where the ways lead. -/
theorem foldl_way (a b c : Bool) : ∀ k l,
    (way k l).foldl (fun x i => turn i x) (a, b, c, k) = (a, b, c, l) := by
  revert a b c
  decide

/-- Where the ways to the mirror images lead. -/
theorem foldl_mirrorWay (a b c : Bool) : ∀ i k,
    (mirrorWay i k).foldl (fun x i => turn i x) (a, b, c, k) =
      (xor a (i = 0), xor b (i = 1), xor c (i = 2), k) := by
  revert a b c
  decide

/-- A point of two tetrahedra of an octant is on all facets that the way between them crosses. -/
theorem eq_zero_of_mem_way {k l : Fin 5} {s : Fin 4 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : size k s = size l s) : ∀ i ∈ way k l, s i.castSucc = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  clear hs h
  fin_cases k <;> fin_cases l <;> simp [size] at h0 h1 h2 <;> simp [way] <;>
    (repeat' apply And.intro) <;> linarith

/-- A point in a coordinate plane is on all facets that the way to the mirror image crosses. -/
theorem eq_zero_of_mem_mirrorWay {i : Fin 3} {k : Fin 5} {s : Fin 4 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : size k s i = 0) : ∀ j ∈ mirrorWay i k, s j.castSucc = 0 := by
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  clear hs
  fin_cases i <;> fin_cases k <;> simp [size] at h <;> simp [mirrorWay] <;>
    (repeat' apply And.intro) <;> linarith

/-- Points of tetrahedra with the same coordinates are identified by whatever does not change across
the facets on which they lie. -/
theorem eq_of_coords_eq {A : Type*} {c d : Cell} {s t : Fin 4 → ℝ} (hs : s ∈ stdSimplex ℝ (Fin 4))
    (ht : t ∈ stdSimplex ℝ (Fin 4)) (h : coords c s = coords d t) :
    s = t ∧ ∀ φ : Cell → A, (∀ i c, s (Fin.castSucc i) = 0 → φ (turn i c) = φ c) → φ c = φ d := by
  obtain ⟨a, b, c, k⟩ := c
  obtain ⟨a', b', c', l⟩ := d
  have e (i) := size_nonneg k hs.1 i
  have e' (i) := size_nonneg l ht.1 i
  obtain ⟨h0, ha⟩ := eq_of_sign_eq (e 0) (e' 0) (congrFun h 0)
  obtain ⟨h1, hb⟩ := eq_of_sign_eq (e 1) (e' 1) (congrFun h 1)
  obtain ⟨h2, hc⟩ := eq_of_sign_eq (e 2) (e' 2) (congrFun h 2)
  have hsize : size k s = size l t := funext fun i => by fin_cases i; exacts [h0, h1, h2]
  obtain rfl := eq_of_size_eq hs ht hsize
  refine ⟨rfl, fun φ hφ => ?_⟩
  have hfold (w : List (Fin 3)) (hw : ∀ i ∈ w, s i.castSucc = 0) :
      ∀ c, φ (w.foldl (fun x i => turn i x) c) = φ c := by
    induction w with
    | nil => exact fun c => rfl
    | cons i w ih =>
      exact fun c => (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) _).trans
        (hφ i c (hw i List.mem_cons_self))
  have hmirror (i) (h : size l s i = 0) (a b c) :
      φ (a, b, c, l) = φ (xor a (i = 0), xor b (i = 1), xor c (i = 2), l) := by
    rw [← foldl_mirrorWay]
    exact (hfold _ (eq_zero_of_mem_mirrorWay hs.1 h) _).symm
  have hway := hfold _ (eq_zero_of_mem_way hs.1 hsize) (a, b, c, k)
  rw [foldl_way] at hway
  rw [← hway]
  have h₀ : φ (a, b, c, l) = φ (a', b, c, l) := by
    rcases ha with rfl | ⟨rfl, hz⟩
    exacts [rfl, by simpa using hmirror 0 (h0 ▸ hz) a b c]
  have h₁ : φ (a', b, c, l) = φ (a', b', c, l) := by
    rcases hb with rfl | ⟨rfl, hz⟩
    exacts [rfl, by simpa using hmirror 1 (h1 ▸ hz) a' b c]
  have h₂ : φ (a', b', c, l) = φ (a', b', c', l) := by
    rcases hc with rfl | ⟨rfl, hz⟩
    exacts [rfl, by simpa using hmirror 2 (h2 ▸ hz) a' b' c]
  exact h₀.trans (h₁.trans h₂)

end FurtherNotions.BoundaryStrings.TorusLattice
