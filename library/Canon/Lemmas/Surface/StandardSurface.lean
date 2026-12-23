/-
Elementary geometry of the standard closed surface of genus `g`.
-/
import Canon.Surface.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The standard surface of genus `g`: holes, compactness

`Surface.standard g` is the set of points `(x, y, z)` of `ℝ³` with
`z² = (1 - x² - y²) · ∏ᵢ ((x - cᵢ)² + y² - r²)`.  This file names the data of that equation and
proves the facts about it that do not depend on any further construction.

* `Surface.standardCentre g i`, `Surface.standardRadius g`: the centre `cᵢ` and the radius `r` of
  the `i`-th hole; `Surface.standardHole g i x u = (x - cᵢ)² + u - r²`, to be read at `u = y²`.
* `Surface.StandardEq g x y z`: the equation of the surface in coordinates.
* The closed holes lie in the open unit disc and are pairwise disjoint
  (`disc_pos_of_standardHole_nonpos`, `standardHole_pos_of_standardHole_nonpos`).
* On the surface, `(x, y)` lies in the closed unit disc and outside every open hole
  (`StandardEq.disc_nonneg`, `StandardEq.standardHole_nonneg`).
* `Surface.isClosed_standard`, `Surface.isCompact_standard`: the surface is closed and bounded in
  `ℝ³`, hence compact.
-/

open scoped BigOperators

namespace Surface

/-- The centre `cᵢ = -1 + (2 i + 1) / g` of the `i`-th hole of the standard surface of
genus `g`. -/
noncomputable def standardCentre (g : ℕ) (i : Fin g) : ℝ := -1 + (2 * (i : ℝ) + 1) / g

/-- The common radius `r = 1 / (3 g)` of the holes of the standard surface of genus `g`. -/
noncomputable def standardRadius (g : ℕ) : ℝ := 1 / (3 * (g : ℝ))

/-- The function `(x - cᵢ)² + u - r²` of `x` and `u`; at `u = y²` it is positive outside the
closed `i`-th hole, zero on its boundary circle and negative inside. -/
noncomputable def standardHole (g : ℕ) (i : Fin g) (x u : ℝ) : ℝ :=
  (x - standardCentre g i) ^ 2 + u - standardRadius g ^ 2

/-- The equation of the standard surface of genus `g` in the coordinates `x`, `y`, `z`. -/
def StandardEq (g : ℕ) (x y z : ℝ) : Prop :=
  z ^ 2 = (1 - x ^ 2 - y ^ 2) * ∏ i : Fin g, standardHole g i x (y ^ 2)

/-- A point of `ℝ³` lies on the standard surface exactly when its coordinates satisfy the
equation `StandardEq`. -/
theorem mem_standard_iff_standardEq {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard g ↔ StandardEq g (q 0) (q 1) (q 2) :=
  Iff.rfl

/-- If there is a hole at all, the genus is positive as a real number. -/
theorem cast_pos_of_fin {g : ℕ} (i : Fin g) : 0 < (g : ℝ) := by
  have := i.pos
  exact_mod_cast this

/-- The radius of the holes is positive (when there is a hole). -/
theorem standardRadius_pos {g : ℕ} (i : Fin g) : 0 < standardRadius g := by
  have hg := cast_pos_of_fin i
  unfold standardRadius
  positivity

/-- Every closed hole lies in the open unit disc: `|cᵢ| + r < 1`. -/
theorem abs_standardCentre_add_standardRadius_lt {g : ℕ} (i : Fin g) :
    |standardCentre g i| + standardRadius g < 1 := by
  have hg := cast_pos_of_fin i
  have hi : (i : ℝ) + 1 ≤ g := by
    have := i.isLt
    exact_mod_cast this
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have h1 : standardCentre g i = (2 * (i : ℝ) + 1 - g) / g := by
    unfold standardCentre; field_simp; ring
  have h2 : standardRadius g = 1 / 3 / g := by
    unfold standardRadius; field_simp
  have h3 : |2 * (i : ℝ) + 1 - g| ≤ g - 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [h1, h2, abs_div, abs_of_pos hg, ← add_div, div_lt_one hg]
  linarith

/-- The centres of two distinct holes are at least six radii apart. -/
theorem six_mul_standardRadius_le_abs_standardCentre_sub {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    6 * standardRadius g ≤ |standardCentre g i - standardCentre g j| := by
  have hg := cast_pos_of_fin i
  have hr := standardRadius_pos i
  have e : standardCentre g i - standardCentre g j =
      6 * standardRadius g * ((i : ℝ) - (j : ℝ)) := by
    unfold standardCentre standardRadius; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 6 * standardRadius g)]
  have : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro h0
      apply hij
      ext
      omega
    have := Int.one_le_abs hne
    have h' : ((1 : ℤ) : ℝ) ≤ ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℝ) := by
      exact_mod_cast this
    simpa using h'
  nlinarith

/-- A point of a closed hole lies in the open unit disc (with `u` in the place of `y²`). -/
theorem disc_pos_of_standardHole_nonpos {g : ℕ} (i : Fin g) {x u : ℝ} (hu : 0 ≤ u)
    (h : standardHole g i x u ≤ 0) : 0 < 1 - x ^ 2 - u := by
  have hr := standardRadius_pos i
  have hc := abs_standardCentre_add_standardRadius_lt i
  unfold standardHole at h
  set c := standardCentre g i
  set r := standardRadius g
  have h1 : (x - c) ^ 2 ≤ r ^ 2 := by linarith
  have h2 : |x - c| ≤ r := abs_le_of_sq_le_sq h1 hr.le
  have h3 : c * (x - c) ≤ |c| * r := by
    calc c * (x - c) ≤ |c * (x - c)| := le_abs_self _
      _ = |c| * |x - c| := abs_mul _ _
      _ ≤ |c| * r := by gcongr
  have h4 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
  have h5 : 0 ≤ |c| := abs_nonneg c
  nlinarith

/-- Distinct closed holes are disjoint: a point of the closed `i`-th hole lies strictly outside
the `j`-th one. -/
theorem standardHole_pos_of_standardHole_nonpos {g : ℕ} {i j : Fin g} (hij : i ≠ j) {x u : ℝ}
    (hu : 0 ≤ u) (h : standardHole g i x u ≤ 0) : 0 < standardHole g j x u := by
  have hr := standardRadius_pos i
  unfold standardHole at h ⊢
  have h1 : (x - standardCentre g i) ^ 2 ≤ standardRadius g ^ 2 := by linarith
  have h2 : |x - standardCentre g i| ≤ standardRadius g := abs_le_of_sq_le_sq h1 hr.le
  have h3 := six_mul_standardRadius_le_abs_standardCentre_sub hij
  have h4 : standardRadius g < |x - standardCentre g j| := by
    have : |standardCentre g i - standardCentre g j| ≤
        |x - standardCentre g i| + |x - standardCentre g j| := by
      have := abs_sub_le (standardCentre g i) x (standardCentre g j)
      rwa [abs_sub_comm (standardCentre g i) x] at this
    linarith
  have h5 : standardRadius g ^ 2 < (x - standardCentre g j) ^ 2 := by
    rw [← sq_abs (x - standardCentre g j)]
    exact pow_lt_pow_left₀ h4 hr.le (by norm_num)
  linarith

/-- If `v ≥ 0` equals `(1 - x² - u) · ∏ᵢ ((x - cᵢ)² + u - r²)` with `u ≥ 0`, then every factor
is nonnegative: the product of the hole factors is positive outside the unit disc, and at most
one hole factor can be negative. -/
theorem disc_nonneg_and_standardHole_nonneg {g : ℕ} {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : v = (1 - x ^ 2 - u) * ∏ i : Fin g, standardHole g i x u) :
    0 ≤ 1 - x ^ 2 - u ∧ ∀ i : Fin g, 0 ≤ standardHole g i x u := by
  have key : ∀ j : Fin g, 0 ≤ standardHole g j x u := by
    intro j
    by_contra hj
    rw [not_le] at hj
    have hd := disc_pos_of_standardHole_nonpos j hu hj.le
    have hprod : ∏ i : Fin g, standardHole g i x u < 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      apply mul_neg_of_neg_of_pos hj
      apply Finset.prod_pos
      intro i hi
      exact standardHole_pos_of_standardHole_nonpos (Finset.ne_of_mem_erase hi).symm hu hj.le
    nlinarith
  refine ⟨?_, key⟩
  by_contra hd
  rw [not_le] at hd
  have hprod : 0 < ∏ i : Fin g, standardHole g i x u := by
    apply Finset.prod_pos
    intro i _
    by_contra hi
    rw [not_lt] at hi
    linarith [disc_pos_of_standardHole_nonpos i hu hi]
  nlinarith

/-- On the standard surface, `(x, y)` lies in the closed unit disc. -/
theorem StandardEq.disc_nonneg {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) :
    0 ≤ 1 - x ^ 2 - y ^ 2 :=
  (disc_nonneg_and_standardHole_nonneg (sq_nonneg y) (sq_nonneg z) h).1

/-- On the standard surface, `(x, y)` lies outside every open hole. -/
theorem StandardEq.standardHole_nonneg {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z)
    (i : Fin g) : 0 ≤ standardHole g i x (y ^ 2) :=
  (disc_nonneg_and_standardHole_nonneg (sq_nonneg y) (sq_nonneg z) h).2 i

/-- On the standard surface the product of the hole factors is nonnegative. -/
theorem StandardEq.prod_nonneg {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) :
    0 ≤ ∏ i : Fin g, standardHole g i x (y ^ 2) :=
  Finset.prod_nonneg fun i _ => h.standardHole_nonneg i

/-- On the standard surface the first coordinate lies in `[-1, 1]`. -/
theorem StandardEq.sq_le_one {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) : x ^ 2 ≤ 1 := by
  have := h.disc_nonneg
  nlinarith [sq_nonneg y]

/-- Outside the open unit disc the product of the hole factors is positive. -/
theorem prod_standardHole_pos_of_disc_nonpos {g : ℕ} {x u : ℝ} (hu : 0 ≤ u)
    (h : 1 - x ^ 2 - u ≤ 0) : 0 < ∏ i : Fin g, standardHole g i x u := by
  apply Finset.prod_pos
  intro i _
  by_contra hi
  rw [not_lt] at hi
  have := disc_pos_of_standardHole_nonpos i hu hi
  linarith

/-- The hole factor is affine in `u` with slope one. -/
theorem standardHole_add {g : ℕ} (i : Fin g) (x u d : ℝ) :
    standardHole g i x (u + d) = standardHole g i x u + d := by
  unfold standardHole; ring

/-- In the closed unit disc every hole factor is at most `5`. -/
theorem standardHole_le_five {g : ℕ} (i : Fin g) {x u : ℝ} (hx : x ^ 2 ≤ 1) (hu : u ≤ 1) :
    standardHole g i x u ≤ 5 := by
  have hr := standardRadius_pos i
  have hc := abs_standardCentre_add_standardRadius_lt i
  have hc1 : |standardCentre g i| ≤ 1 := by linarith
  have hx1 : |x| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
  have h1 : |x - standardCentre g i| ≤ 2 := by
    calc |x - standardCentre g i| ≤ |x| + |standardCentre g i| := abs_sub _ _
      _ ≤ 2 := by linarith
  have h2 : (x - standardCentre g i) ^ 2 ≤ 2 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold standardHole
  nlinarith [sq_nonneg (standardRadius g)]

/-- The standard surface of genus `g` is a closed subset of `ℝ³`. -/
theorem isClosed_standard (g : ℕ) : IsClosed (standard g) := by
  have : standard g = {q : EuclideanSpace ℝ (Fin 3) | q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
      ∏ i : Fin g, ((q 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q 1 ^ 2 -
        (1 / (3 * (g : ℝ))) ^ 2)} := rfl
  rw [this]
  apply isClosed_eq <;> fun_prop

/-- The standard surface of genus `g` is compact: it is closed, and it lies in the ball of
radius `1 + 5 ^ g` about the origin. -/
theorem isCompact_standard (g : ℕ) : IsCompact (standard g) := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_standard g)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 + 5 ^ g, fun q hq => ?_⟩
  have h : StandardEq g (q 0) (q 1) (q 2) := hq
  have hmu := h.disc_nonneg
  have hx := h.sq_le_one
  have hy : q 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 0)]
  have hprod : ∏ i : Fin g, standardHole g i (q 0) (q 1 ^ 2) ≤ 5 ^ g := by
    calc ∏ i : Fin g, standardHole g i (q 0) (q 1 ^ 2) ≤ ∏ _i : Fin g, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => h.standardHole_nonneg i)
            (fun i _ => standardHole_le_five i hx hy)
      _ = 5 ^ g := by simp
  have hz : q 2 ^ 2 ≤ 5 ^ g := by
    have h' : q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) * ∏ i : Fin g, standardHole g i (q 0) (q 1 ^ 2) :=
      h
    have hmu1 : 1 - q 0 ^ 2 - q 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    rw [h']
    calc (1 - q 0 ^ 2 - q 1 ^ 2) * ∏ i : Fin g, standardHole g i (q 0) (q 1 ^ 2)
        ≤ 1 * 5 ^ g := mul_le_mul hmu1 hprod h.prod_nonneg zero_le_one
      _ = 5 ^ g := one_mul _
  have h5 : (0 : ℝ) ≤ 5 ^ g := by positivity
  have hn : ‖q‖ ^ 2 ≤ (1 + 5 ^ g) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith
  exact abs_le_of_sq_le_sq' hn (by positivity) |>.2

end Surface
