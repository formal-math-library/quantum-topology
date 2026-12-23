/-
Inversion in a sphere, as a source of explicit charts of balls and spheres.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# Inversion and charts of the closed unit ball

For a unit vector `p` of a real inner product space, the inversion `x ↦ -p + 2 (x + p) / ‖x + p‖²`
in the sphere of radius `√2` about `-p` is an involution of the complement of `-p`.  It exchanges
the closed unit ball (minus `-p`) with the closed half-space `0 ≤ ⟪y, p⟫`, the unit sphere with the
bounding hyperplane, and it preserves every linear subspace through `p`.  In `ℝⁿ` with
`p = e₀` this yields explicit charts of the closed unit ball at its boundary points, used by the
tests of `Canon/TopManifold`.  Nothing here refers to the notions of `Canon/TopManifold`.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace TopManifold

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Inversion of a real inner product space in the sphere of radius `√2` about `-p`.  At `-p`
itself the formula returns `-p`. -/
noncomputable def inversion (p x : F) : F := -p + (2 / ‖x + p‖ ^ 2) • (x + p)

omit [InnerProductSpace ℝ F] in
/-- For `x ≠ -p` the vector `x + p` has non-zero norm. -/
theorem norm_add_ne_zero_of_ne_neg {p x : F} (hx : x ≠ -p) : ‖x + p‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  intro h
  exact hx (eq_neg_of_add_eq_zero_left h)

/-- The inversion moves `x + p` to a positive multiple of itself. -/
theorem inversion_add (p x : F) : inversion p x + p = (2 / ‖x + p‖ ^ 2) • (x + p) := by
  simp [inversion]

/-- The inversion multiplies the distance to `-p` by `2 / ‖x + p‖²`. -/
theorem norm_inversion_add_sq {p x : F} (hx : x ≠ -p) :
    ‖inversion p x + p‖ ^ 2 = 4 / ‖x + p‖ ^ 2 := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  rw [inversion_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The inversion maps the complement of `-p` to itself. -/
theorem inversion_ne {p x : F} (hx : x ≠ -p) : inversion p x ≠ -p := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  intro h
  have h1 : ‖inversion p x + p‖ ^ 2 = 0 := by simp [h]
  rw [norm_inversion_add_sq hx] at h1
  have : (4 : ℝ) / ‖x + p‖ ^ 2 ≠ 0 := by positivity
  exact this h1

/-- The inversion is an involution of the complement of `-p`. -/
theorem inversion_inversion {p x : F} (hx : x ≠ -p) : inversion p (inversion p x) = x := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  have h1 := norm_inversion_add_sq hx
  unfold inversion at h1 ⊢
  rw [h1]
  have : (-p + (2 / ‖x + p‖ ^ 2) • (x + p) + p) = (2 / ‖x + p‖ ^ 2) • (x + p) := by abel
  rw [this, smul_smul]
  have h2 : (2 / (4 / ‖x + p‖ ^ 2) * (2 / ‖x + p‖ ^ 2) : ℝ) = 1 := by
    field_simp
    ring
  rw [h2, one_smul]
  abel

/-- The height of the inverted point over the hyperplane orthogonal to the unit vector `p`. -/
theorem inner_inversion {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    ⟪inversion p x, p⟫ = (1 - ‖x‖ ^ 2) / ‖x + p‖ ^ 2 := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  have h1 : ‖x + p‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, p⟫ + 1 := by
    rw [norm_add_sq_real, hp]; ring
  unfold inversion
  rw [inner_add_left, inner_neg_left, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
    hp]
  simp only [RCLike.conj_to_real]
  field_simp
  rw [h1]; ring

/-- The inversion carries the closed unit ball into the closed half-space `0 ≤ ⟪y, p⟫`, and
nothing else. -/
theorem inner_inversion_nonneg_iff {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    0 ≤ ⟪inversion p x, p⟫ ↔ ‖x‖ ≤ 1 := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  have h2 : (0 : ℝ) < ‖x + p‖ ^ 2 := by positivity
  rw [inner_inversion hp hx, le_div_iff₀ h2, zero_mul, sub_nonneg]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    nlinarith [norm_nonneg x]

/-- The inversion carries the open unit ball into the open half-space `0 < ⟪y, p⟫`, and nothing
else. -/
theorem inner_inversion_pos_iff {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    0 < ⟪inversion p x, p⟫ ↔ ‖x‖ < 1 := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  have h2 : (0 : ℝ) < ‖x + p‖ ^ 2 := by positivity
  rw [inner_inversion hp hx, lt_div_iff₀ h2, zero_mul, sub_pos]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    nlinarith [norm_nonneg x]

/-- The inversion carries the unit sphere into the hyperplane orthogonal to `p`, and nothing
else. -/
theorem inner_inversion_eq_zero_iff {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    ⟪inversion p x, p⟫ = 0 ↔ ‖x‖ = 1 := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  rw [inner_inversion hp hx, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · nlinarith [norm_nonneg x]
    · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.1 h) h0
  · intro h
    left
    rw [h]; ring

/-- The inversion carries the closed half-space `0 ≤ ⟪y, p⟫` into the closed unit ball, and
nothing else. -/
theorem norm_inversion_le_one_iff {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    ‖inversion p x‖ ≤ 1 ↔ 0 ≤ ⟪x, p⟫ := by
  rw [← inner_inversion_nonneg_iff hp (inversion_ne hx), inversion_inversion hx]

/-- The inversion carries the open half-space `0 < ⟪y, p⟫` into the open unit ball, and nothing
else. -/
theorem norm_inversion_lt_one_iff {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    ‖inversion p x‖ < 1 ↔ 0 < ⟪x, p⟫ := by
  rw [← inner_inversion_pos_iff hp (inversion_ne hx), inversion_inversion hx]

/-- The inversion carries the hyperplane orthogonal to `p` into the unit sphere, and nothing
else. -/
theorem norm_inversion_eq_one_iff {p x : F} (hp : ‖p‖ = 1) (hx : x ≠ -p) :
    ‖inversion p x‖ = 1 ↔ ⟪x, p⟫ = 0 := by
  rw [← inner_inversion_eq_zero_iff hp (inversion_ne hx), inversion_inversion hx]

/-- The inversion is continuous away from `-p`. -/
theorem continuousOn_inversion (p : F) : ContinuousOn (inversion p) {x | x ≠ -p} := by
  unfold inversion
  refine continuousOn_const.add (ContinuousOn.smul ?_ (by fun_prop))
  refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
  intro x hx
  have h0 := norm_add_ne_zero_of_ne_neg (p := p) hx
  positivity

/-- The inversion as a partial homeomorphism of the space, defined away from `-p`. -/
noncomputable def inversionChart (p : F) : OpenPartialHomeomorph F F where
  toFun := inversion p
  invFun := inversion p
  source := {x | x ≠ -p}
  target := {x | x ≠ -p}
  map_source' _ hx := inversion_ne hx
  map_target' _ hx := inversion_ne hx
  left_inv' _ hx := inversion_inversion hx
  right_inv' _ hx := inversion_inversion hx
  open_source := isOpen_ne
  open_target := isOpen_ne
  continuousOn_toFun := continuousOn_inversion p
  continuousOn_invFun := continuousOn_inversion p

/-- `inversionChart p` is defined away from `-p`. -/
theorem inversionChart_source (p : F) : (inversionChart p).source = {x | x ≠ -p} := rfl

/-- `inversionChart p` takes its values away from `-p`. -/
theorem inversionChart_target (p : F) : (inversionChart p).target = {x | x ≠ -p} := rfl

/-- `inversionChart p` is the inversion. -/
theorem inversionChart_apply (p x : F) : inversionChart p x = inversion p x := rfl

end InnerProductSpace

section Euclidean

variable {n : ℕ} [NeZero n]

/-- The first vector `e₀` of the standard basis of `ℝⁿ`. -/
noncomputable def basisZero (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

/-- `e₀` is a unit vector. -/
theorem norm_basisZero : ‖basisZero n‖ = 1 := by simp [basisZero]

/-- The inner product with `e₀` is the coordinate of index `0`. -/
theorem inner_basisZero (y : EuclideanSpace ℝ (Fin n)) : ⟪y, basisZero n⟫ = y 0 := by
  rw [basisZero, EuclideanSpace.inner_single_right]; simp

/-- The coordinate of index `0` of `e₀` is `1`. -/
theorem basisZero_zero : basisZero n 0 = 1 := by simp [basisZero]

/-- The other coordinates of `e₀` vanish. -/
theorem basisZero_of_ne {j : Fin n} (hj : j ≠ 0) : basisZero n j = 0 := by simp [basisZero, hj]

/-- A vector whose coordinate of index `0` is non-negative is not `-e₀`. -/
theorem ne_neg_basisZero_of_nonneg {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) :
    y ≠ -basisZero n := by
  intro h
  rw [h] at hy
  simp [basisZero] at hy
  linarith

/-- The coordinate of index `0` of the inverted point. -/
theorem inversion_basisZero_zero {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ -basisZero n) :
    inversion (basisZero n) x 0 = (1 - ‖x‖ ^ 2) / ‖x + basisZero n‖ ^ 2 := by
  rw [← inner_basisZero, inner_inversion norm_basisZero hx]

/-- The inversion about `-e₀` rescales the coordinates of index `≠ 0`. -/
theorem inversion_basisZero_of_ne (x : EuclideanSpace ℝ (Fin n)) {j : Fin n} (hj : j ≠ 0) :
    inversion (basisZero n) x j = 2 / ‖x + basisZero n‖ ^ 2 * x j := by
  simp [inversion, basisZero, hj]

/-- The inversion about `-e₀` preserves each coordinate hyperplane `x j = 0`, `j ≠ 0`. -/
theorem inversion_basisZero_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ -basisZero n)
    {j : Fin n} (hj : j ≠ 0) : inversion (basisZero n) x j = 0 ↔ x j = 0 := by
  have h0 := norm_add_ne_zero_of_ne_neg hx
  rw [inversion_basisZero_of_ne x hj, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (by positivity)
    · exact h
  · intro h
    exact Or.inr h

/-- The chart of the closed unit ball of `ℝⁿ`, defined away from `-e₀`, onto the closed
half-space: the inversion about `-e₀`. -/
noncomputable def closedBallChart (n : ℕ) [NeZero n] :
    OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (EuclideanHalfSpace n) :=
  subtypeChart (p := fun x => x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (q := fun y : EuclideanSpace ℝ (Fin n) => 0 ≤ y 0)
    (inversion (basisZero n)) (inversion (basisZero n)) {x | x ≠ -basisZero n} univ
    ⟨0, by simp⟩ ⟨0, by simp⟩ isOpen_ne isOpen_univ
    (fun x hx hxU => by
      refine ⟨?_, mem_univ _⟩
      rw [← inner_basisZero, inner_inversion_nonneg_iff norm_basisZero hxU]
      simpa using hx)
    (fun y hy _ => by
      have hy' := ne_neg_basisZero_of_nonneg hy
      refine ⟨?_, inversion_ne hy'⟩
      rw [mem_closedBall, dist_zero_right, norm_inversion_le_one_iff norm_basisZero hy',
        inner_basisZero]
      exact hy)
    (fun x _ hxU => inversion_inversion hxU)
    (fun y hy _ => inversion_inversion (ne_neg_basisZero_of_nonneg hy))
    ((continuousOn_inversion _).mono inter_subset_right)
    ((continuousOn_inversion _).mono (fun y hy => ne_neg_basisZero_of_nonneg hy.1))

/-- `closedBallChart n` is defined away from `-e₀`. -/
theorem closedBallChart_source :
    (closedBallChart n).source = {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
      (x : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n} :=
  rfl

/-- `closedBallChart n` is onto the closed half-space. -/
theorem closedBallChart_target : (closedBallChart n).target = univ :=
  rfl

/-- `closedBallChart n` is the inversion about `-e₀`. -/
theorem closedBallChart_apply {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n) :
    (closedBallChart n x).1 = inversion (basisZero n) x :=
  subtypeChart_apply (p := fun x => x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (q := fun y : EuclideanSpace ℝ (Fin n) => 0 ≤ y 0) hx

/-- `closedBallChart n` takes exactly the unit sphere to the bounding hyperplane. -/
theorem closedBallChart_apply_zero_eq_zero_iff {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n) :
    (closedBallChart n x).1 0 = 0 ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [closedBallChart_apply hx, ← inner_basisZero, inner_inversion_eq_zero_iff norm_basisZero hx]

/-- `closedBallChart n` preserves each coordinate hyperplane `x j = 0`, `j ≠ 0`. -/
theorem closedBallChart_apply_eq_zero_iff {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n) {j : Fin n} (hj : j ≠ 0) :
    (closedBallChart n x).1 j = 0 ↔ (x : EuclideanSpace ℝ (Fin n)) j = 0 := by
  rw [closedBallChart_apply hx, inversion_basisZero_eq_zero_iff hx hj]

/-- The antipodal map of the closed unit ball of `ℝⁿ`. -/
noncomputable def closedBallNeg (n : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).subtype (by simp)

omit [NeZero n] in
/-- The antipodal map of the closed unit ball negates vectors. -/
theorem closedBallNeg_apply (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (closedBallNeg n x : EuclideanSpace ℝ (Fin n)) = -x :=
  rfl

/-- Every point of the unit sphere has a chart of the closed unit ball of `ℝⁿ` onto an open subset
of the closed half-space that takes it to the bounding hyperplane and preserves each coordinate
hyperplane `x j = 0`, `j ≠ 0`. -/
theorem exists_closedBall_halfSpaceChart
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1) :
    ∃ Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (EuclideanHalfSpace n),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧ ∀ y ∈ Φ.source, ∀ j : Fin n, j ≠ 0 →
        ((Φ y).1 j = 0 ↔ (y : EuclideanSpace ℝ (Fin n)) j = 0) := by
  by_cases h : (x : EuclideanSpace ℝ (Fin n)) = -basisZero n
  · have hneg : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        (y : EuclideanSpace ℝ (Fin n)) ≠ basisZero n →
        (closedBallNeg n y : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n := by
      intro y hy h'
      rw [closedBallNeg_apply] at h'
      exact hy (neg_injective h')
    have hx' : (x : EuclideanSpace ℝ (Fin n)) ≠ basisZero n := by
      rw [h]
      intro h'
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h'
      simp [basisZero] at this
      linarith
    refine ⟨(closedBallNeg n).transOpenPartialHomeomorph (closedBallChart n), ?_, ?_, ?_⟩
    · exact hneg x hx'
    · change (closedBallChart n (closedBallNeg n x)).1 0 = 0
      rw [closedBallChart_apply_zero_eq_zero_iff (hneg x hx'), closedBallNeg_apply, norm_neg]
      exact hx
    · intro y hy j hj
      have hy' : (closedBallNeg n y : EuclideanSpace ℝ (Fin n)) ≠ -basisZero n := hy
      change (closedBallChart n (closedBallNeg n y)).1 j = 0 ↔ _
      rw [closedBallChart_apply_eq_zero_iff hy' hj, closedBallNeg_apply]
      simp
  · refine ⟨closedBallChart n, h, ?_, ?_⟩
    · rw [closedBallChart_apply_zero_eq_zero_iff h]
      exact hx
    · intro y hy j hj
      exact closedBallChart_apply_eq_zero_iff hy hj

/-- Every point of the unit sphere of `ℝⁿ` has a chart of `ℝⁿ` that takes it to the hyperplane
`y₀ = 0`, takes the closed unit ball to the half-space `0 ≤ y₀` and preserves each coordinate
hyperplane `x j = 0`, `j ≠ 0`. -/
theorem exists_euclideanSpace_ballChart (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      x ∈ Φ.source ∧ Φ x 0 = 0 ∧ ∀ y ∈ Φ.source, (0 ≤ Φ y 0 ↔ ‖y‖ ≤ 1) ∧
        ∀ j : Fin n, j ≠ 0 → (Φ y j = 0 ↔ y j = 0) := by
  by_cases h : x = -basisZero n
  · have hx' : -x ≠ -basisZero n := by
      rw [h, neg_neg]
      intro h'
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h'
      simp [basisZero] at this
      linarith
    refine ⟨(Homeomorph.neg (EuclideanSpace ℝ (Fin n))).transOpenPartialHomeomorph
      (inversionChart (basisZero n)), hx', ?_, ?_⟩
    · change inversion (basisZero n) (-x) 0 = 0
      rw [← inner_basisZero, inner_inversion_eq_zero_iff norm_basisZero hx', norm_neg]
      exact hx
    · intro y hy
      have hy' : -y ≠ -basisZero n := hy
      refine ⟨?_, fun j hj => ?_⟩
      · change 0 ≤ inversion (basisZero n) (-y) 0 ↔ _
        rw [← inner_basisZero, inner_inversion_nonneg_iff norm_basisZero hy', norm_neg]
      · change inversion (basisZero n) (-y) j = 0 ↔ _
        rw [inversion_basisZero_eq_zero_iff hy' hj]
        simp
  · refine ⟨inversionChart (basisZero n), h, ?_, ?_⟩
    · change inversion (basisZero n) x 0 = 0
      rw [← inner_basisZero, inner_inversion_eq_zero_iff norm_basisZero h]
      exact hx
    · intro y hy
      have hy' : y ≠ -basisZero n := hy
      refine ⟨?_, fun j hj => ?_⟩
      · change 0 ≤ inversion (basisZero n) y 0 ↔ _
        rw [← inner_basisZero, inner_inversion_nonneg_iff norm_basisZero hy']
      · change inversion (basisZero n) y j = 0 ↔ _
        rw [inversion_basisZero_eq_zero_iff hy' hj]

end Euclidean

/-- The inclusion of the open unit ball, as a chart of the closed unit ball of `ℝⁿ`. -/
noncomputable def closedBallInteriorChart (n : ℕ) :
    OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (EuclideanSpace ℝ (Fin n)) :=
  subtypeChartTo (p := fun x => x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    id id (ball 0 1) (ball 0 1) ⟨0, by simp⟩ isOpen_ball isOpen_ball
    (fun _ _ hx => hx) (fun _ hy => ⟨ball_subset_closedBall hy, hy⟩)
    (fun _ _ _ => rfl) (fun _ _ => rfl) continuousOn_id continuousOn_id

/-- `closedBallInteriorChart n` is defined on the open unit ball. -/
theorem closedBallInteriorChart_source (n : ℕ) :
    (closedBallInteriorChart n).source = {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1} := by
  ext x
  change (x : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 ↔ _
  simp

/-- `closedBallInteriorChart n` is onto the open unit ball. -/
theorem closedBallInteriorChart_target (n : ℕ) :
    (closedBallInteriorChart n).target = ball 0 1 :=
  rfl

/-- `closedBallInteriorChart n` is the inclusion. -/
theorem closedBallInteriorChart_apply (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    closedBallInteriorChart n x = x :=
  rfl

/-- The inclusion of the open half-space, as a chart of the closed half-space of `ℝⁿ`. -/
noncomputable def halfSpaceInteriorChart (n : ℕ) [NeZero n] :
    OpenPartialHomeomorph (EuclideanHalfSpace n) (EuclideanSpace ℝ (Fin n)) :=
  subtypeChartTo (p := fun y : EuclideanSpace ℝ (Fin n) => 0 ≤ y 0) id id
    {y | 0 < y 0} {y | 0 < y 0} ⟨0, by simp⟩
    (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt continuous_const (by fun_prop))
    (fun _ _ h => h) (fun _ hy => ⟨le_of_lt hy, hy⟩)
    (fun _ _ _ => rfl) (fun _ _ => rfl) continuousOn_id continuousOn_id

/-- `halfSpaceInteriorChart n` is defined on the open half-space. -/
theorem halfSpaceInteriorChart_source (n : ℕ) [NeZero n] :
    (halfSpaceInteriorChart n).source = {y : EuclideanHalfSpace n | 0 < y.1 0} :=
  rfl

/-- `halfSpaceInteriorChart n` is onto the open half-space. -/
theorem halfSpaceInteriorChart_target (n : ℕ) [NeZero n] :
    (halfSpaceInteriorChart n).target = {y : EuclideanSpace ℝ (Fin n) | 0 < y 0} :=
  rfl

/-- `halfSpaceInteriorChart n` is the inclusion. -/
theorem halfSpaceInteriorChart_apply (n : ℕ) [NeZero n] (y : EuclideanHalfSpace n) :
    halfSpaceInteriorChart n y = y.1 :=
  rfl

/-- An open subset of `ℝⁿ` inside the closed half-space `0 ≤ y₀` lies in the open half-space. -/
theorem pos_of_isOpen_of_subset_halfSpace {n : ℕ} [NeZero n]
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hsub : ∀ v ∈ O, 0 ≤ v 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ O) : 0 < v 0 := by
  refine lt_of_le_of_ne (hsub v hv) (fun h0 => ?_)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO v hv
  have hmem : v - (ε / 2) • basisZero n ∈ ball v ε := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_basisZero, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have := hsub _ (hball hmem)
  simp [← h0, basisZero_zero] at this
  linarith

end TopManifold
