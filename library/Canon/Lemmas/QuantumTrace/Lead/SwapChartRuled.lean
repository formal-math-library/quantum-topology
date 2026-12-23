/-
The estimates under which the ruled map between two arcs of the plane is a chart of the
half-square.
-/
import Canon.Lemmas.QuantumTrace.Lead.RuledMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The ruled map is a chart of the half-square when it is thin

Let two arcs `s ↦ (u₀ s, u₁ s)` and `s ↦ (v₀ s, v₁ s)` of the plane start on the line of the
points with second coordinate `0` and leave it with the positive speeds `a'` and `b'`, and let
`φ` be a smooth function of the line with negative derivative.  For every small `c > 0` the
ruled map `Skein.ruledMap φ u₀ u₁ v₀ v₁ (c / a') (c / b')` is injective on the half-square
`[0, 4] × [-4, 4]`, its Jacobian is positive there, its second coordinate at `x` is close to
`c * x 0` and its first coordinate close to `φ (x 1)`.

The estimates are collected in the predicate `Skein.IsRuledBound`; they hold for small `c` by
`Skein.exists_isRuledBound`.

## Main definitions

* `Skein.IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m`: the estimates on the two arcs, read with the
  speeds `ca` and `cb`, and on `φ`.

## Main statements

* `Skein.IsRuledBound.injOn`: the ruled map is injective on the half-square.
* `Skein.IsRuledBound.jacobian_pos`: its Jacobian is positive on the half-square.
* `Skein.IsRuledBound.abs_apply_one_sub_le`, `Skein.IsRuledBound.abs_apply_zero_sub_le`: its
  two coordinates.
* `Skein.exists_isRuledBound`: the estimates hold for all small `c`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### Three estimates on smooth functions of an interval -/

/-- Near `0`, a function which is smooth on `[0, 1]` has increments close to those of its
linearisation at `0`: with `a'` its derivative at `0` and `θ > 0`, on some interval `[0, s₀]` the
derivative stays within `θ` of `a'`, and `u s - u s'` within `θ |s - s'|` of `a' (s - s')`. -/
theorem exists_pos_forall_abs_sub_sub_le {u : ℝ → ℝ} {a' θ : ℝ}
    (hu : ContDiffOn ℝ ∞ u (Icc 0 1)) (hua : HasDerivWithinAt u a' (Icc 0 1) 0) (hθ : 0 < θ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ (∀ s ∈ Icc 0 s₀, |derivWithin u (Icc 0 1) s - a'| ≤ θ) ∧
      ∀ s ∈ Icc 0 s₀, ∀ s' ∈ Icc 0 s₀, |u s - u s' - a' * (s - s')| ≤ θ * |s - s'| := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu.continuousOn_derivWithin huniq (by simp)
  have hd0 : derivWithin u (Icc 0 1) 0 = a' := hua.derivWithin (huniq 0 h0)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (derivWithin u (Icc 0 1) s) (Icc 0 1) s :=
    fun s hs => ((hu.differentiableOn (by simp)) s hs).hasDerivWithinAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hcont 0 h0) θ hθ
  have hs₀ : 0 < min δ 1 / 2 := by positivity
  have hs₀1 : min δ 1 / 2 ≤ 1 := by
    have := min_le_right δ 1
    linarith
  have hsub : Icc (0 : ℝ) (min δ 1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs₀1
  have hbound : ∀ s ∈ Icc (0 : ℝ) (min δ 1 / 2), |derivWithin u (Icc 0 1) s - a'| ≤ θ := by
    intro s hs
    have h1 : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      have := min_le_left δ 1
      linarith [hs.2]
    have h2 := hδ' (hsub hs) h1
    rw [Real.dist_eq, hd0] at h2
    exact h2.le
  refine ⟨min δ 1 / 2, hs₀, hs₀1, hbound, fun s hs s' hs' => ?_⟩
  have hf : ∀ x ∈ Icc (0 : ℝ) (min δ 1 / 2),
      HasDerivWithinAt (fun y => u y - a' * y) (derivWithin u (Icc 0 1) x - a')
        (Icc (0 : ℝ) (min δ 1 / 2)) x := by
    intro x hx
    have h1 := (hder x (hsub hx)).mono hsub
    have h2 : HasDerivWithinAt (fun y : ℝ => a' * y) a' (Icc (0 : ℝ) (min δ 1 / 2)) x := by
      simpa using (hasDerivWithinAt_id x _).const_mul a'
    exact h1.sub h2
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun x hx => by rw [Real.norm_eq_abs]; exact hbound x hx) (convex_Icc _ _) hs' hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  have e : u s - a' * s - (u s' - a' * s') = u s - u s' - a' * (s - s') := by ring
  rwa [e] at key

/-- A function which is smooth on `[0, 1]` is Lipschitz there. -/
theorem exists_forall_abs_sub_le_mul {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (Icc 0 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ s ∈ Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) s| ≤ L) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |u s - u s'| ≤ L * |s - s'| := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu.continuousOn_derivWithin huniq (by simp)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (derivWithin u (Icc 0 1) s) (Icc 0 1) s :=
    fun s hs => ((hu.differentiableOn (by simp)) s hs).hasDerivWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun s hs => by simpa [Real.norm_eq_abs] using hC s hs, fun s hs s' hs' => ?_⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hC (convex_Icc _ _) hs' hs
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at key

/-- A smooth function with negative derivative decreases at a definite rate on `[-4, 4]`. -/
theorem exists_pos_forall_mul_abs_sub_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, deriv φ t < 0) :
    ∃ m : ℝ, 0 < m ∧ (∀ t ∈ Icc (-4 : ℝ) 4, deriv φ t ≤ -m) ∧
      ∀ s ∈ Icc (-4 : ℝ) 4, ∀ t ∈ Icc (-4 : ℝ) 4, m * |s - t| ≤ |φ s - φ t| := by
  have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-4 : ℝ) ≤ 4))
    hcont.continuousOn
  have hm : ∀ t ∈ Icc (-4 : ℝ) 4, deriv φ t ≤ deriv φ t₀ := fun t ht => isMaxOn_iff.1 hmax t ht
  have hanti : AntitoneOn (fun x => φ x + -deriv φ t₀ * x) (Icc (-4 : ℝ) 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ fun x hx => ?_
    · exact (hdiff.continuous.add (continuous_const.mul continuous_id)).continuousOn
    · exact ((hdiff.add (differentiable_id.const_mul _))).differentiableOn
    · have hx' : x ∈ Icc (-4 : ℝ) 4 := interior_subset hx
      have h1 : HasDerivAt (fun x => φ x + -deriv φ t₀ * x) (deriv φ x + -deriv φ t₀ * 1) x :=
        (hdiff x).hasDerivAt.add ((hasDerivAt_id x).const_mul (-deriv φ t₀))
      rw [h1.deriv]
      linarith [hm x hx']
  have hle : ∀ s ∈ Icc (-4 : ℝ) 4, ∀ t ∈ Icc (-4 : ℝ) 4, s ≤ t →
      -deriv φ t₀ * (t - s) ≤ φ s - φ t := by
    intro s hs t ht hst
    have := hanti hs ht hst
    simp only at this
    linarith
  refine ⟨-deriv φ t₀, by linarith [hφ' t₀], fun t ht => by linarith [hm t ht],
    fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hst
  · have h1 := hle s hs t ht hst
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)]
    exact le_trans (by linarith) (le_abs_self _)
  · have h1 := hle t ht s hs hst
    rw [abs_of_nonneg (by linarith : 0 ≤ s - t), abs_sub_comm]
    exact le_trans h1 (le_abs_self _)

/-! ### The estimates -/

/-- The weights of the ruled map are bounded. -/
theorem abs_ruledWeights_le (y : ℝ) : |(1 - y) / 2| + |(1 + y) / 2| ≤ 1 + |y| := by
  have h1 : |(1 - y) / 2| ≤ (1 + |y|) / 2 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self y, neg_abs_le y]
  have h2 : |(1 + y) / 2| ≤ (1 + |y|) / 2 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self y, neg_abs_le y]
  linarith

/-- A combination of two numbers of absolute value at most `M` has absolute value at most `M`
times the sum of the absolute values of the weights. -/
theorem abs_mul_add_mul_le {p q A B M : ℝ} (hA : |A| ≤ M) (hB : |B| ≤ M) :
    |p * A + q * B| ≤ (|p| + |q|) * M := by
  calc |p * A + q * B| ≤ |p * A| + |q * B| := abs_add_le _ _
    _ = |p| * |A| + |q| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ |p| * M + |q| * M := by gcongr
    _ = (|p| + |q|) * M := by ring

/-- The estimates under which the ruled map between the arcs `s ↦ (u₀ s, u₁ s)` and
`s ↦ (v₀ s, v₁ s)`, read with the speeds `ca` and `cb`, is a chart of the half-square
`[0, 4] × [-4, 4]`: both arcs start on the line of the points with second coordinate `0`; their
second coordinates, read with these speeds on `[0, 4]`, have increments and derivatives within
`c / 20` of those of `t ↦ c * t`; their first coordinates have increments and derivatives at
most `Λ`; the function `φ` decreases on `[-4, 4]` at the rate `m` at least; and `8 * Λ < m`. -/
structure IsRuledBound (φ u₀ u₁ v₀ v₁ : ℝ → ℝ) (ca cb c Λ m : ℝ) : Prop where
  c_pos : 0 < c
  Λ_nonneg : 0 ≤ Λ
  lt : 8 * Λ < m
  u₁_zero : u₁ 0 = 0
  v₁_zero : v₁ 0 = 0
  inc_u₁ : ∀ t ∈ Icc (0 : ℝ) 4, ∀ t' ∈ Icc (0 : ℝ) 4,
    |u₁ (ca * t) - u₁ (ca * t') - c * (t - t')| ≤ c / 20 * |t - t'|
  inc_v₁ : ∀ t ∈ Icc (0 : ℝ) 4, ∀ t' ∈ Icc (0 : ℝ) 4,
    |v₁ (cb * t) - v₁ (cb * t') - c * (t - t')| ≤ c / 20 * |t - t'|
  inc_u₀ : ∀ t ∈ Icc (0 : ℝ) 4, ∀ t' ∈ Icc (0 : ℝ) 4,
    |u₀ (ca * t) - u₀ (ca * t')| ≤ Λ * |t - t'|
  inc_v₀ : ∀ t ∈ Icc (0 : ℝ) 4, ∀ t' ∈ Icc (0 : ℝ) 4,
    |v₀ (cb * t) - v₀ (cb * t')| ≤ Λ * |t - t'|
  inc_φ : ∀ s ∈ Icc (-4 : ℝ) 4, ∀ t ∈ Icc (-4 : ℝ) 4, m * |s - t| ≤ |φ s - φ t|
  der_u₁ : ∀ t ∈ Icc (0 : ℝ) 4, |ca * derivWithin u₁ (Icc 0 1) (ca * t) - c| ≤ c / 20
  der_v₁ : ∀ t ∈ Icc (0 : ℝ) 4, |cb * derivWithin v₁ (Icc 0 1) (cb * t) - c| ≤ c / 20
  der_u₀ : ∀ t ∈ Icc (0 : ℝ) 4, |ca * derivWithin u₀ (Icc 0 1) (ca * t)| ≤ Λ
  der_v₀ : ∀ t ∈ Icc (0 : ℝ) 4, |cb * derivWithin v₀ (Icc 0 1) (cb * t)| ≤ Λ
  der_φ : ∀ s ∈ Icc (-4 : ℝ) 4, deriv φ s ≤ -m

namespace IsRuledBound

variable {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} {ca cb c Λ m : ℝ}

/-- The second coordinate of the first arc, read with its speed, is close to `c * t`. -/
theorem abs_u₁_sub_le (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 4) : |u₁ (ca * t) - c * t| ≤ c / 20 * t := by
  have := h.inc_u₁ t ht 0 ⟨le_rfl, by norm_num⟩
  rwa [mul_zero, h.u₁_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at this

/-- The second coordinate of the second arc, read with its speed, is close to `c * t`. -/
theorem abs_v₁_sub_le (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 4) : |v₁ (cb * t) - c * t| ≤ c / 20 * t := by
  have := h.inc_v₁ t ht 0 ⟨le_rfl, by norm_num⟩
  rwa [mul_zero, h.v₁_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at this

/-- The first coordinate of the first arc, read with its speed, moves slowly. -/
theorem abs_u₀_sub_le (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 4) : |u₀ (ca * t) - u₀ 0| ≤ 4 * Λ := by
  have := h.inc_u₀ t ht 0 ⟨le_rfl, by norm_num⟩
  rw [mul_zero, sub_zero, abs_of_nonneg ht.1] at this
  exact this.trans (by nlinarith [h.Λ_nonneg, ht.2])

/-- The first coordinate of the second arc, read with its speed, moves slowly. -/
theorem abs_v₀_sub_le (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 4) : |v₀ (cb * t) - v₀ 0| ≤ 4 * Λ := by
  have := h.inc_v₀ t ht 0 ⟨le_rfl, by norm_num⟩
  rw [mul_zero, sub_zero, abs_of_nonneg ht.1] at this
  exact this.trans (by nlinarith [h.Λ_nonneg, ht.2])

/-- The weights of the ruled map on the half-square have absolute values of sum at most `5`. -/
theorem abs_weights_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    |(1 - x 1) / 2| + |(1 + x 1) / 2| ≤ 5 :=
  (abs_ruledWeights_le _).trans (by linarith [hx.2.2])

/-- **The depth of the ruled map.**  The second coordinate of the ruled map at a point `x` of
the half-square is close to `c * x 0`. -/
theorem abs_apply_one_sub_le (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    |ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 - c * x 0| ≤ (1 + |x 1|) * (c / 20 * x 0) := by
  have ht : x 0 ∈ Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.1⟩
  have e : ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 - c * x 0 =
      (1 - x 1) / 2 * (u₁ (ca * x 0) - c * x 0) + (1 + x 1) / 2 * (v₁ (cb * x 0) - c * x 0) := by
    rw [ruledMap_apply_one]
    ring
  rw [e]
  refine (abs_mul_add_mul_le (h.abs_u₁_sub_le ht) (h.abs_v₁_sub_le ht)).trans ?_
  exact mul_le_mul_of_nonneg_right (abs_ruledWeights_le _)
    (mul_nonneg (by linarith [h.c_pos]) hx.1)

/-- The first coordinate of the ruled map at a point `x` of the half-square is close to
`φ (x 1)`. -/
theorem abs_apply_zero_sub_le (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    |ruledMap φ u₀ u₁ v₀ v₁ ca cb x 0 - φ (x 1)| ≤ 20 * Λ := by
  have ht : x 0 ∈ Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.1⟩
  have e : ruledMap φ u₀ u₁ v₀ v₁ ca cb x 0 - φ (x 1) =
      (1 - x 1) / 2 * (u₀ (ca * x 0) - u₀ 0) + (1 + x 1) / 2 * (v₀ (cb * x 0) - v₀ 0) := by
    rw [ruledMap_apply_zero]
    ring
  rw [e]
  refine (abs_mul_add_mul_le (h.abs_u₀_sub_le ht) (h.abs_v₀_sub_le ht)).trans ?_
  calc (|(1 - x 1) / 2| + |(1 + x 1) / 2|) * (4 * Λ) ≤ 5 * (4 * Λ) :=
        mul_le_mul_of_nonneg_right (abs_weights_le hx) (by linarith [h.Λ_nonneg])
    _ = 20 * Λ := by ring

/-- **The ruled map is injective on the half-square.** -/
theorem injOn (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) :
    InjOn (ruledMap φ u₀ u₁ v₀ v₁ ca cb) swapSquare := by
  intro x hx y hy hxy
  have hxt : x 0 ∈ Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.1⟩
  have hyt : y 0 ∈ Icc (0 : ℝ) 4 := ⟨hy.1, hy.2.1⟩
  have hx1 : |x 1| ≤ 4 := hx.2.2
  have hy1 : |y 1| ≤ 4 := hy.2.2
  have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hxy
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hxy
  simp only [ruledMap_apply_zero, ruledMap_apply_one] at e0 e1
  have hc := h.c_pos
  have hΛ := h.Λ_nonneg
  have hw := abs_weights_le hx
  have hX0 := abs_nonneg (x 0 - y 0)
  have hX1 := abs_nonneg (x 1 - y 1)
  -- the first coordinates are as close as the second ones
  have hX : |x 0 - y 0| ≤ 4 / 15 * |x 1 - y 1| := by
    have hA := h.inc_u₁ (x 0) hxt (y 0) hyt
    have hB := h.inc_v₁ (x 0) hxt (y 0) hyt
    have hCu := h.abs_u₁_sub_le hyt
    have hCv := h.abs_v₁_sub_le hyt
    have key : c * (x 0 - y 0) =
        (x 1 - y 1) / 2 * ((u₁ (ca * y 0) - c * y 0) - (v₁ (cb * y 0) - c * y 0)) -
          ((1 - x 1) / 2 * (u₁ (ca * x 0) - u₁ (ca * y 0) - c * (x 0 - y 0)) +
            (1 + x 1) / 2 * (v₁ (cb * x 0) - v₁ (cb * y 0) - c * (x 0 - y 0))) := by
      linear_combination e1
    have h1 : |(x 1 - y 1) / 2 * ((u₁ (ca * y 0) - c * y 0) - (v₁ (cb * y 0) - c * y 0))| ≤
        c / 5 * |x 1 - y 1| := by
      rw [abs_mul, abs_div, abs_two]
      have h2 : |(u₁ (ca * y 0) - c * y 0) - (v₁ (cb * y 0) - c * y 0)| ≤ 2 * (c / 5) := by
        refine (abs_sub _ _).trans ?_
        have := mul_nonneg hc.le (sub_nonneg.2 hyt.2)
        linarith
      calc |x 1 - y 1| / 2 * |(u₁ (ca * y 0) - c * y 0) - (v₁ (cb * y 0) - c * y 0)|
          ≤ |x 1 - y 1| / 2 * (2 * (c / 5)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c / 5 * |x 1 - y 1| := by ring
    have h2 : |(1 - x 1) / 2 * (u₁ (ca * x 0) - u₁ (ca * y 0) - c * (x 0 - y 0)) +
        (1 + x 1) / 2 * (v₁ (cb * x 0) - v₁ (cb * y 0) - c * (x 0 - y 0))| ≤
          c / 4 * |x 0 - y 0| := by
      refine (abs_mul_add_mul_le hA hB).trans ?_
      calc (|(1 - x 1) / 2| + |(1 + x 1) / 2|) * (c / 20 * |x 0 - y 0|)
          ≤ 5 * (c / 20 * |x 0 - y 0|) := mul_le_mul_of_nonneg_right hw (by positivity)
        _ = c / 4 * |x 0 - y 0| := by ring
    have h3 : c * |x 0 - y 0| ≤ c / 5 * |x 1 - y 1| + c / 4 * |x 0 - y 0| := by
      rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, key]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    exact le_of_mul_le_mul_left (by linarith) hc
  -- hence the second coordinates are equal
  have hY : |x 1 - y 1| = 0 := by
    have hP := h.inc_u₀ (x 0) hxt (y 0) hyt
    have hQ := h.inc_v₀ (x 0) hxt (y 0) hyt
    have hPy := h.abs_u₀_sub_le hyt
    have hQy := h.abs_v₀_sub_le hyt
    have key : φ (x 1) - φ (y 1) =
        (x 1 - y 1) / 2 * ((u₀ (ca * y 0) - u₀ 0) - (v₀ (cb * y 0) - v₀ 0)) -
          ((1 - x 1) / 2 * (u₀ (ca * x 0) - u₀ (ca * y 0)) +
            (1 + x 1) / 2 * (v₀ (cb * x 0) - v₀ (cb * y 0))) := by
      linear_combination e0
    have h1 : |(x 1 - y 1) / 2 * ((u₀ (ca * y 0) - u₀ 0) - (v₀ (cb * y 0) - v₀ 0))| ≤
        4 * Λ * |x 1 - y 1| := by
      rw [abs_mul, abs_div, abs_two]
      have h2 : |(u₀ (ca * y 0) - u₀ 0) - (v₀ (cb * y 0) - v₀ 0)| ≤ 8 * Λ :=
        (abs_sub _ _).trans (by linarith)
      calc |x 1 - y 1| / 2 * |(u₀ (ca * y 0) - u₀ 0) - (v₀ (cb * y 0) - v₀ 0)|
          ≤ |x 1 - y 1| / 2 * (8 * Λ) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * Λ * |x 1 - y 1| := by ring
    have h2 : |(1 - x 1) / 2 * (u₀ (ca * x 0) - u₀ (ca * y 0)) +
        (1 + x 1) / 2 * (v₀ (cb * x 0) - v₀ (cb * y 0))| ≤ 5 * Λ * |x 0 - y 0| := by
      refine (abs_mul_add_mul_le hP hQ).trans ?_
      calc (|(1 - x 1) / 2| + |(1 + x 1) / 2|) * (Λ * |x 0 - y 0|)
          ≤ 5 * (Λ * |x 0 - y 0|) := mul_le_mul_of_nonneg_right hw (by positivity)
        _ = 5 * Λ * |x 0 - y 0| := by ring
    have h3 : m * |x 1 - y 1| ≤ 4 * Λ * |x 1 - y 1| + 5 * Λ * |x 0 - y 0| := by
      refine (h.inc_φ _ (abs_le.1 hx1) _ (abs_le.1 hy1)).trans ?_
      rw [key]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    by_contra hne
    have h5 : 0 < |x 1 - y 1| := lt_of_le_of_ne hX1 (Ne.symm hne)
    have h6 := mul_pos (sub_pos.2 h.lt) h5
    have h7 := mul_nonneg hΛ (sub_nonneg.2 hX)
    have h8 := mul_nonneg hΛ hX1
    linarith
  have hX0' : |x 0 - y 0| = 0 := le_antisymm (by rw [hY, mul_zero] at hX; exact hX) hX0
  ext i
  fin_cases i
  · exact sub_eq_zero.1 (abs_eq_zero.1 hX0')
  · exact sub_eq_zero.1 (abs_eq_zero.1 hY)

/-- **The Jacobian of the ruled map is positive on the half-square.**  The expression is the
determinant of the derivative of the ruled map, with the derivatives of the arcs within
`[0, 1]`. -/
theorem jacobian_pos (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ swapSquare) :
    0 < ((1 - x 1) / 2 * (ca * derivWithin u₀ (Icc 0 1) (ca * x 0)) +
            (1 + x 1) / 2 * (cb * derivWithin v₀ (Icc 0 1) (cb * x 0))) *
          ((v₁ (cb * x 0) - u₁ (ca * x 0)) / 2) -
        (deriv φ (x 1) - (u₀ (ca * x 0) - u₀ 0) / 2 + (v₀ (cb * x 0) - v₀ 0) / 2) *
          ((1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0)) +
            (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0))) := by
  have ht : x 0 ∈ Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.1⟩
  have hx1 : |x 1| ≤ 4 := hx.2.2
  have hc := h.c_pos
  have hΛ := h.Λ_nonneg
  have hw := abs_weights_le hx
  -- the four partial derivatives
  have hα₀ : |(1 - x 1) / 2 * (ca * derivWithin u₀ (Icc 0 1) (ca * x 0)) +
      (1 + x 1) / 2 * (cb * derivWithin v₀ (Icc 0 1) (cb * x 0))| ≤ 5 * Λ :=
    (abs_mul_add_mul_le (h.der_u₀ _ ht) (h.der_v₀ _ ht)).trans
      (mul_le_mul_of_nonneg_right hw hΛ)
  have hβ₁ : |(v₁ (cb * x 0) - u₁ (ca * x 0)) / 2| ≤ c / 5 := by
    have e : (v₁ (cb * x 0) - u₁ (ca * x 0)) / 2 =
        (v₁ (cb * x 0) - c * x 0) / 2 - (u₁ (ca * x 0) - c * x 0) / 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two]
    have h1 := h.abs_u₁_sub_le ht
    have h2 := h.abs_v₁_sub_le ht
    have h3 := mul_nonneg hc.le (sub_nonneg.2 ht.2)
    linarith
  have hβ₀ : deriv φ (x 1) - (u₀ (ca * x 0) - u₀ 0) / 2 + (v₀ (cb * x 0) - v₀ 0) / 2 ≤
      -(m - 4 * Λ) := by
    have h0 := h.der_φ (x 1) (abs_le.1 hx1)
    have h1 := abs_le.1 (h.abs_u₀_sub_le ht)
    have h2 := abs_le.1 (h.abs_v₀_sub_le ht)
    linarith
  have hα₁ : |(1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0)) +
      (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0)) - c| ≤ c / 4 := by
    have e : (1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0)) +
        (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0)) - c =
        (1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0) - c) +
          (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0) - c) := by ring
    rw [e]
    refine (abs_mul_add_mul_le (h.der_u₁ _ ht) (h.der_v₁ _ ht)).trans ?_
    calc (|(1 - x 1) / 2| + |(1 + x 1) / 2|) * (c / 20) ≤ 5 * (c / 20) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = c / 4 := by ring
  generalize (1 - x 1) / 2 * (ca * derivWithin u₀ (Icc 0 1) (ca * x 0)) +
    (1 + x 1) / 2 * (cb * derivWithin v₀ (Icc 0 1) (cb * x 0)) = α₀ at hα₀ ⊢
  generalize (v₁ (cb * x 0) - u₁ (ca * x 0)) / 2 = β₁ at hβ₁ ⊢
  generalize deriv φ (x 1) - (u₀ (ca * x 0) - u₀ 0) / 2 + (v₀ (cb * x 0) - v₀ 0) / 2 = β₀
    at hβ₀ ⊢
  generalize (1 - x 1) / 2 * (ca * derivWithin u₁ (Icc 0 1) (ca * x 0)) +
    (1 + x 1) / 2 * (cb * derivWithin v₁ (Icc 0 1) (cb * x 0)) = α₁ at hα₁ ⊢
  have hlt := h.lt
  have h1 : |α₀ * β₁| ≤ 5 * Λ * (c / 5) := by
    rw [abs_mul]
    exact mul_le_mul hα₀ hβ₁ (abs_nonneg _) (by linarith)
  have h2 : (m - 4 * Λ) * (3 * c / 4) ≤ -β₀ * α₁ :=
    mul_le_mul (by linarith) (by linarith [(abs_le.1 hα₁).1]) (by positivity) (by linarith)
  have h3 := (abs_le.1 h1).1
  have h4 := mul_pos hc (sub_pos.2 hlt)
  have h5 := mul_nonneg hc.le hΛ
  linarith

end IsRuledBound

/-! ### The estimates hold for thin ruled maps -/

/-- **The ruled map of two arcs leaving a line is a chart of the half-square when it is thin.**
Let `s ↦ (u₀ s, u₁ s)` and `s ↦ (v₀ s, v₁ s)` be smooth on `[0, 1]`, with `u₁ 0 = v₁ 0 = 0` and
with positive derivatives `a'` and `b'` of `u₁` and `v₁` at `0`, and let `φ` be smooth with
negative derivative.  Then near `0` the depths `u₁ s` and `v₁ s` are at least `19 / 20` of
`a' * s` and `b' * s`, and for every `ε > 0` and every small `c > 0` the estimates
`Skein.IsRuledBound` hold for the speeds `c / a'` and `c / b'`, with `20 * Λ ≤ ε`, the parts of
the arcs read by the half-square lying in the range where the depths are controlled. -/
theorem exists_isRuledBound {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} {a' b' : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, deriv φ t < 0)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (Icc 0 1)) (hu₁ : ContDiffOn ℝ ∞ u₁ (Icc 0 1))
    (hv₀ : ContDiffOn ℝ ∞ v₀ (Icc 0 1)) (hv₁ : ContDiffOn ℝ ∞ v₁ (Icc 0 1))
    (hu0 : u₁ 0 = 0) (hv0 : v₁ 0 = 0) (ha : 0 < a') (hb : 0 < b')
    (hua : HasDerivWithinAt u₁ a' (Icc 0 1) 0) (hvb : HasDerivWithinAt v₁ b' (Icc 0 1) 0) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ (∀ s ∈ Icc 0 s₀, 19 / 20 * (a' * s) ≤ u₁ s) ∧
      (∀ s ∈ Icc 0 s₀, 19 / 20 * (b' * s) ≤ v₁ s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
        4 * (c / a') ≤ s₀ ∧ 4 * (c / b') ≤ s₀ ∧
        ∃ Λ m : ℝ, 20 * Λ ≤ ε ∧ IsRuledBound φ u₀ u₁ v₀ v₁ (c / a') (c / b') c Λ m := by
  obtain ⟨sa, hsa, hsa1, hda, hia⟩ :=
    exists_pos_forall_abs_sub_sub_le hu₁ hua (θ := a' / 20) (by positivity)
  obtain ⟨sb, hsb, hsb1, hdb, hib⟩ :=
    exists_pos_forall_abs_sub_sub_le hv₁ hvb (θ := b' / 20) (by positivity)
  obtain ⟨La, hLa, hdLa, hiLa⟩ := exists_forall_abs_sub_le_mul hu₀
  obtain ⟨Lb, hLb, hdLb, hiLb⟩ := exists_forall_abs_sub_le_mul hv₀
  obtain ⟨m, hm, hdm, him⟩ := exists_pos_forall_mul_abs_sub_le hφ hφ'
  have hs₀ : 0 < min sa sb := lt_min hsa hsb
  refine ⟨min sa sb, hs₀, (min_le_left _ _).trans hsa1, fun s hs => ?_, fun s hs => ?_,
    fun ε hε => ?_⟩
  · have h1 := hia s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ 0 ⟨le_rfl, hsa.le⟩
    rw [hu0, sub_zero, sub_zero, abs_of_nonneg hs.1] at h1
    have h2 := (abs_le.1 h1).1
    linarith
  · have h1 := hib s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ 0 ⟨le_rfl, hsb.le⟩
    rw [hv0, sub_zero, sub_zero, abs_of_nonneg hs.1] at h1
    have h2 := (abs_le.1 h1).1
    linarith
  -- the constant of the first coordinates
  set P : ℝ := La / a' + Lb / b' with hP
  have hP0 : 0 ≤ P := by positivity
  have hPa : La / a' ≤ P := by
    have : 0 ≤ Lb / b' := by positivity
    linarith
  have hPb : Lb / b' ≤ P := by
    have : 0 ≤ La / a' := by positivity
    linarith
  have hP1 : 0 < P + 1 := by linarith
  refine ⟨min (min (min sa sb * a' / 4) (min sa sb * b' / 4))
    (min (m / (16 * (P + 1))) (ε / (20 * (P + 1)))), by positivity, fun c hc hcc => ?_⟩
  have hc1 : c ≤ min sa sb * a' / 4 := hcc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ min sa sb * b' / 4 := hcc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ m / (16 * (P + 1)) := hcc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c ≤ ε / (20 * (P + 1)) := hcc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hca : 0 < c / a' := div_pos hc ha
  have hcb : 0 < c / b' := div_pos hc hb
  have hca4 : 4 * (c / a') ≤ min sa sb := by
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith
  have hcb4 : 4 * (c / b') ≤ min sa sb := by
    rw [← mul_div_assoc, div_le_iff₀ hb]
    linarith
  have hac : a' * (c / a') = c := by field_simp
  have hbc : b' * (c / b') = c := by field_simp
  -- the parameters read by the half-square
  have hmema : ∀ t ∈ Icc (0 : ℝ) 4, c / a' * t ∈ Icc 0 sa := fun t ht =>
    ⟨mul_nonneg hca.le ht.1, by nlinarith [ht.2, min_le_left sa sb]⟩
  have hmemb : ∀ t ∈ Icc (0 : ℝ) 4, c / b' * t ∈ Icc 0 sb := fun t ht =>
    ⟨mul_nonneg hcb.le ht.1, by nlinarith [ht.2, min_le_right sa sb]⟩
  have hmema1 : ∀ t ∈ Icc (0 : ℝ) 4, c / a' * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(hmema t ht).1, (hmema t ht).2.trans hsa1⟩
  have hmemb1 : ∀ t ∈ Icc (0 : ℝ) 4, c / b' * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(hmemb t ht).1, (hmemb t ht).2.trans hsb1⟩
  have hcP : c * (P + 1) ≤ m / 16 := by
    rw [le_div_iff₀ (by positivity)] at hc3
    linarith
  have hcP' : c * (P + 1) ≤ ε / 20 := by
    rw [le_div_iff₀ (by positivity)] at hc4
    linarith
  have hcP0 : 0 ≤ c * P := by positivity
  have hLa' : La * (c / a') ≤ c * P := by
    have : La * (c / a') = c * (La / a') := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hPa hc.le
  have hLb' : Lb * (c / b') ≤ c * P := by
    have : Lb * (c / b') = c * (Lb / b') := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hPb hc.le
  refine ⟨hca4, hcb4, c * P, m, by linarith, ⟨hc, hcP0, by linarith, hu0, hv0, ?_, ?_, ?_, ?_,
    him, ?_, ?_, ?_, ?_, hdm⟩⟩
  · intro t ht t' ht'
    have h1 := hia _ (hmema t ht) _ (hmema t' ht')
    have e1 : a' * (c / a' * t - c / a' * t') = c * (t - t') := by
      rw [← mul_sub, ← mul_assoc, hac]
    have e2 : a' / 20 * |c / a' * t - c / a' * t'| = c / 20 * |t - t'| := by
      rw [← mul_sub, abs_mul, abs_of_pos hca, ← hac]
      field_simp
    rwa [e1, e2] at h1
  · intro t ht t' ht'
    have h1 := hib _ (hmemb t ht) _ (hmemb t' ht')
    have e1 : b' * (c / b' * t - c / b' * t') = c * (t - t') := by
      rw [← mul_sub, ← mul_assoc, hbc]
    have e2 : b' / 20 * |c / b' * t - c / b' * t'| = c / 20 * |t - t'| := by
      rw [← mul_sub, abs_mul, abs_of_pos hcb, ← hbc]
      field_simp
    rwa [e1, e2] at h1
  · intro t ht t' ht'
    refine (hiLa _ (hmema1 t ht) _ (hmema1 t' ht')).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hca, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLa' (abs_nonneg _)
  · intro t ht t' ht'
    refine (hiLb _ (hmemb1 t ht) _ (hmemb1 t' ht')).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hcb, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLb' (abs_nonneg _)
  · intro t ht
    have h1 := hda _ ⟨(hmema t ht).1, (hmema t ht).2⟩
    have e : c / a' * derivWithin u₁ (Icc 0 1) (c / a' * t) - c =
        c / a' * (derivWithin u₁ (Icc 0 1) (c / a' * t) - a') := by
      rw [mul_sub, mul_comm (c / a') a', hac]
    rw [e, abs_mul, abs_of_pos hca]
    calc c / a' * |derivWithin u₁ (Icc 0 1) (c / a' * t) - a'| ≤ c / a' * (a' / 20) :=
          mul_le_mul_of_nonneg_left h1 hca.le
      _ = a' * (c / a') / 20 := by ring
      _ = c / 20 := by rw [hac]
  · intro t ht
    have h1 := hdb _ ⟨(hmemb t ht).1, (hmemb t ht).2⟩
    have e : c / b' * derivWithin v₁ (Icc 0 1) (c / b' * t) - c =
        c / b' * (derivWithin v₁ (Icc 0 1) (c / b' * t) - b') := by
      rw [mul_sub, mul_comm (c / b') b', hbc]
    rw [e, abs_mul, abs_of_pos hcb]
    calc c / b' * |derivWithin v₁ (Icc 0 1) (c / b' * t) - b'| ≤ c / b' * (b' / 20) :=
          mul_le_mul_of_nonneg_left h1 hcb.le
      _ = b' * (c / b') / 20 := by ring
      _ = c / 20 := by rw [hbc]
  · intro t ht
    rw [abs_mul, abs_of_pos hca]
    calc c / a' * |derivWithin u₀ (Icc 0 1) (c / a' * t)| ≤ c / a' * La :=
          mul_le_mul_of_nonneg_left (hdLa _ (hmema1 t ht)) hca.le
      _ = La * (c / a') := mul_comm _ _
      _ ≤ c * P := hLa'
  · intro t ht
    rw [abs_mul, abs_of_pos hcb]
    calc c / b' * |derivWithin v₀ (Icc 0 1) (c / b' * t)| ≤ c / b' * Lb :=
          mul_le_mul_of_nonneg_left (hdLb _ (hmemb1 t ht)) hcb.le
      _ = Lb * (c / b') := mul_comm _ _
      _ ≤ c * P := hLb'

end Skein
