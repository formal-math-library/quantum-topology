/-
Windows around the double points of a closed curve with transversal double points.
-/
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.PLAlexander.Plane
import Canon.Lemmas.Vassiliev.NormalForm
import Canon.Lemmas.Vassiliev.Curve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Windows around the double points of a singular curve

Let `κ` be a smooth closed curve in `ℝ³` with double points at the parameters `a l`, `b l`, such
that the projections of the two branches through a double point cross transversally, the curve
runs counterclockwise around the vertical axis at its double points, and the projection of the
curve passes through the projection of a double point only at its two parameters.  Then for
every small enough `η` the parameters have pairwise disjoint windows of half-width `4η` on which
the velocity of the curve stays in a narrow cone and the curve keeps running counterclockwise,
and the projection of the piece of half-width `2η` around `a l` stays away from the projection
of the rest of the curve outside the windows of half-width `3η`.

The covectors `x l`, `y l` are the dual pair of the horizontal parts of the two velocities at
the double point; the estimates are the continuity of the velocity, the mean value inequality
on the two branches, and the compactness of the circle away from the two parameters.

## Main result

* `Vassiliev.exists_isWindowed`: the windows exist for every small enough half-width.
-/

open scoped ContDiff Topology

namespace Vassiliev

open PolyLink

variable {k : ℕ}


/-! ## Finitely many positive bounds -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_forall_pos {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- A property that holds near `s` holds on a window around `s`. -/
theorem exists_pos_forall_of_eventually {p : ℝ → Prop} {s : ℝ} (h : ∀ᶠ t in 𝓝 s, p t) :
    ∃ r, 0 < r ∧ ∀ t, |t - s| ≤ r → p t := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε / 2, half_pos hε, fun t ht => h (by rw [Real.dist_eq]; linarith)⟩

/-! ## Distances on the circle -/

/-- Two parameters that are different points of the circle keep a positive distance from each
other modulo the period. -/
theorem exists_pos_le_abs_sub_of_not_samePt {s t : ℝ} (h : ¬ SamePt s t) :
    ∃ d, 0 < d ∧ ∀ m : ℤ, d ≤ |s - t - m * (2 * Real.pi)| := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have e : ∀ z : ℝ, s - t - z * (2 * Real.pi) = ((s - t) / (2 * Real.pi) - z) * (2 * Real.pi) := by
    intro z
    field_simp
  refine ⟨|s - t - round ((s - t) / (2 * Real.pi)) * (2 * Real.pi)|, ?_, fun m => ?_⟩
  · rw [abs_pos]
    intro h0
    exact h ⟨round ((s - t) / (2 * Real.pi)), by linarith⟩
  · rw [e, e, abs_mul _ (2 * Real.pi), abs_mul _ (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (round_le ((s - t) / (2 * Real.pi)) m) (abs_nonneg _)

/-- Finitely many parameters: those that are different points of the circle keep a common
positive distance from each other modulo the period. -/
theorem exists_pos_forall_le_abs_sub {ι : Type*} [Finite ι] (c : ι → ℝ) :
    ∃ d, 0 < d ∧ ∀ i j, ¬ SamePt (c i) (c j) →
      ∀ m : ℤ, d ≤ |c i - c j - m * (2 * Real.pi)| := by
  have h : ∀ p : ι × ι, ∃ d, 0 < d ∧ (¬ SamePt (c p.1) (c p.2) →
      ∀ m : ℤ, d ≤ |c p.1 - c p.2 - m * (2 * Real.pi)|) := by
    intro p
    by_cases hp : SamePt (c p.1) (c p.2)
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · obtain ⟨d, hd, hd'⟩ := exists_pos_le_abs_sub_of_not_samePt hp
      exact ⟨d, hd, fun _ => hd'⟩
  choose f hf hf' using h
  obtain ⟨d, hd, hd'⟩ := exists_pos_le_of_forall_pos hf
  exact ⟨d, hd, fun i j hij m => (hd' (i, j)).trans (hf' (i, j) hij m)⟩

/-- Windows around two parameters at distance more than twice the half-width are disjoint. -/
theorem not_nearMod_of_forall_le {d r s s' t : ℝ}
    (hd : ∀ m : ℤ, d ≤ |s - s' - m * (2 * Real.pi)|) (hr : 2 * r < d) (h : NearMod r s t) :
    ¬ NearMod r s' t := by
  rintro ⟨m', hm'⟩
  obtain ⟨m, hm⟩ := h
  have h1 := hd (m' - m)
  have e : s - s' - ((m' - m : ℤ) : ℝ) * (2 * Real.pi) =
      (t - s' - m' * (2 * Real.pi)) - (t - s - m * (2 * Real.pi)) := by
    push_cast
    ring
  rw [e] at h1
  have h2 := abs_sub (t - s' - m' * (2 * Real.pi)) (t - s - m * (2 * Real.pi))
  linarith

/-! ## Covectors -/

/-- Two vectors with independent horizontal parts have a dual pair of horizontal covectors. -/
theorem exists_dual_covectors {u v : R3} (h : cross2 u v ≠ 0) :
    ∃ x y : R3, dot2 x u = 1 ∧ dot2 x v = 0 ∧ dot2 y u = 0 ∧ dot2 y v = 1 ∧
      cross2 x y * cross2 u v = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, d = u 0 * v 1 - u 1 * v 0 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := hd ▸ h
  have e : cross2 u v = d := hd.symm
  refine ⟨!₂[v 1 / d, -v 0 / d, 0], !₂[-u 1 / d, u 0 / d, 0], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dot2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    rw [hd]
    ring
  · simp only [dot2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [dot2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [dot2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    rw [hd]
    ring
  · rw [e]
    simp only [cross2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    rw [hd]
    ring

/-- The horizontal inner product with a covector is Lipschitz for the sum of the absolute values
of the horizontal coordinates. -/
theorem abs_dot2_sub_le (x p q : R3) :
    |dot2 x p - dot2 x q| ≤ (|x 0| + |x 1|) * (|p 0 - q 0| + |p 1 - q 1|) := by
  have e : dot2 x p - dot2 x q = x 0 * (p 0 - q 0) + x 1 * (p 1 - q 1) := by
    simp only [dot2]
    ring
  rw [e]
  calc |x 0 * (p 0 - q 0) + x 1 * (p 1 - q 1)|
      ≤ |x 0| * |p 0 - q 0| + |x 1| * |p 1 - q 1| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ (|x 0| + |x 1|) * (|p 0 - q 0| + |p 1 - q 1|) := by
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (p 0 - q 0),
          abs_nonneg (p 1 - q 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (p 1 - q 1)),
          mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (p 0 - q 0))]

/-! ## The curve near a parameter -/

/-- The horizontal inner product of a covector with a continuous curve is continuous. -/
theorem continuous_dot2 {f : ℝ → R3} (hf : Continuous f) (x : R3) :
    Continuous fun t => dot2 x (f t) := by
  have h : ∀ j : Fin 3, Continuous fun t => f t j := fun j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hf
  exact (continuous_const.mul (h 0)).add (continuous_const.mul (h 1))

/-- The horizontal determinant of two continuous curves is continuous. -/
theorem continuous_cross2 {f g : ℝ → R3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => cross2 (f t) (g t) := by
  have h : ∀ j : Fin 3, Continuous fun t => f t j := fun j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hf
  have h' : ∀ j : Fin 3, Continuous fun t => g t j := fun j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hg
  exact ((h 0).mul (h' 1)).sub ((h 1).mul (h' 0))

/-- The horizontal inner product of a covector with a smooth curve has the inner product with
the velocity as its derivative. -/
theorem hasDerivAt_dot2 {κ : ℝ → R3} (hκ : ContDiff ℝ ∞ κ) (x : R3) (t : ℝ) :
    HasDerivAt (fun t => dot2 x (κ t)) (dot2 x (deriv κ t)) t := by
  have hd : DifferentiableAt ℝ κ t := hκ.differentiable (by simp) t
  have h : ∀ j : Fin 3, HasDerivAt (fun t => κ t j) (deriv κ t j) t := fun j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  exact ((h 0).const_mul (x 0)).add ((h 1).const_mul (x 1))

/-- Around a parameter where the velocity of a smooth curve has the coordinates `(1, 0)` with
respect to two covectors and the curve runs counterclockwise, there is a window on which the
coordinates of the velocity are within `1/8` of `(1, 0)` and the curve runs counterclockwise at
half the rate at least. -/
theorem exists_pos_window {κ : ℝ → R3} (hκ : ContDiff ℝ ∞ κ) {x y : R3} {s : ℝ}
    (hx : dot2 x (deriv κ s) = 1) (hy : dot2 y (deriv κ s) = 0)
    (hpos : 0 < cross2 (κ s) (deriv κ s)) :
    ∃ r, 0 < r ∧ ∀ t, |t - s| ≤ r → |dot2 x (deriv κ t) - 1| ≤ 1 / 8 ∧
      |dot2 y (deriv κ t)| ≤ 1 / 8 ∧
      cross2 (κ s) (deriv κ s) / 2 ≤ cross2 (κ t) (deriv κ t) := by
  have hd : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
  have h1 : ∀ᶠ t in 𝓝 s, |dot2 x (deriv κ t) - 1| < 1 / 8 :=
    ((continuous_dot2 hd x).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simp [hx])
  have h2 : ∀ᶠ t in 𝓝 s, |dot2 y (deriv κ t)| < 1 / 8 :=
    (continuous_dot2 hd y).abs.continuousAt.eventually_lt continuousAt_const (by simp [hy])
  have h3 : ∀ᶠ t in 𝓝 s, cross2 (κ s) (deriv κ s) / 2 < cross2 (κ t) (deriv κ t) :=
    continuousAt_const.eventually_lt (continuous_cross2 hκ.continuous hd).continuousAt
      (by linarith)
  obtain ⟨r, hr, h⟩ := exists_pos_forall_of_eventually (h1.and (h2.and h3))
  exact ⟨r, hr, fun t ht => ⟨(h t ht).1.le, (h t ht).2.1.le, (h t ht).2.2.le⟩⟩

/-- A function whose derivative is within `c` of `e` on a window differs from the linear function
of slope `e` by at most `c |s - t|` between two points `s`, `t` of the window. -/
theorem abs_sub_sub_mul_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {c e r s₀ : ℝ}
    (hc : ∀ t, |t - s₀| ≤ r → |f' t - e| ≤ c) {s t : ℝ} (hs : |s - s₀| ≤ r)
    (ht : |t - s₀| ≤ r) : |f s - f t - e * (s - t)| ≤ c * |s - t| := by
  have hg : ∀ u, HasDerivAt (fun u => f u - e * u) (f' u - e) u := fun u =>
    (hf u).sub (hasDerivAt_const_mul e)
  have hconv : Convex ℝ {u | |u - s₀| ≤ r} := by
    have e : {u | |u - s₀| ≤ r} = Set.Icc (s₀ - r) (s₀ + r) := by
      ext u
      simp only [Set.mem_ofPred_eq, abs_le, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [e]
    exact convex_Icc _ _
  have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := fun u => f u - e * u) (C := c)
    (fun u _ => (hg u).differentiableAt) (fun u hu => by rw [(hg u).deriv]; exact hc u hu) ht hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have e' : f s - f t - e * (s - t) = f s - e * s - (f t - e * t) := by ring
  rw [e']
  exact h

/-- The projection of a closed curve stays near the projection of `κ a` on a window around
`a`. -/
theorem exists_pos_close {κ : ℝ → R3} (hκ : Continuous κ) (a : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ r, 0 < r ∧ ∀ t, |t - a| ≤ r → |κ t 0 - κ a 0| + |κ t 1 - κ a 1| ≤ m := by
  have h : ∀ j : Fin 3, Continuous fun t => κ t j := fun j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hκ
  have h1 : ∀ᶠ t in 𝓝 a, |κ t 0 - κ a 0| + |κ t 1 - κ a 1| < m :=
    (((h 0).sub continuous_const).abs.add
      ((h 1).sub continuous_const).abs).continuousAt.eventually_lt continuousAt_const
      (by simpa using hm)
  obtain ⟨r, hr, h⟩ := exists_pos_forall_of_eventually h1
  exact ⟨r, hr, fun t ht => (h t ht).le⟩

/-- If the projection of a closed curve passes through the projection of `κ a` only at the
parameters `a` and `b`, then away from windows around these two parameters the projection keeps
a positive distance from this point. -/
theorem exists_pos_le_of_far {κ : ℝ → R3} (hκ : Continuous κ)
    (hper : ∀ t, κ (t + 2 * Real.pi) = κ t) {a b ρ : ℝ} (hρ : 0 < ρ)
    (hproj : ∀ t, SameProj (κ t) (κ a) → SamePt t a ∨ SamePt t b) :
    ∃ m, 0 < m ∧ ∀ t', (∀ n : ℤ, ρ ≤ |t' - a - n * (2 * Real.pi)|) →
      (∀ n : ℤ, ρ ≤ |t' - b - n * (2 * Real.pi)|) →
      m ≤ |κ a 0 - κ t' 0| + |κ a 1 - κ t' 1| := by
  have hc : ∀ j : Fin 3, Continuous fun t => κ t j := fun j =>
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.comp hκ
  set U : Set ℝ := {t' | (∀ n : ℤ, ρ ≤ |t' - a - n * (2 * Real.pi)|) ∧
    ∀ n : ℤ, ρ ≤ |t' - b - n * (2 * Real.pi)|} with hU
  set F : ℝ → ℝ := fun t' => |κ a 0 - κ t' 0| + |κ a 1 - κ t' 1| with hF
  have hFc : Continuous F :=
    (continuous_const.sub (hc 0)).abs.add (continuous_const.sub (hc 1)).abs
  have hUc : IsClosed U := by
    have e : U = (⋂ n : ℤ, {t' | ρ ≤ |t' - a - n * (2 * Real.pi)|}) ∩
        ⋂ n : ℤ, {t' | ρ ≤ |t' - b - n * (2 * Real.pi)|} := by
      ext t'
      simp [hU]
    rw [e]
    exact (isClosed_iInter fun n => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun n => isClosed_le continuous_const (by fun_prop))
  have hK : IsCompact (Set.Icc 0 (2 * Real.pi) ∩ U) := isCompact_Icc.inter_right hUc
  have hpos : ∀ t' ∈ U, 0 < F t' := by
    intro t' ht'
    by_contra h0
    have h1 : |κ a 0 - κ t' 0| + |κ a 1 - κ t' 1| ≤ 0 := not_lt.1 h0
    have h2 : κ a 0 - κ t' 0 = 0 := abs_eq_zero.1 (by
      linarith [abs_nonneg (κ a 0 - κ t' 0), abs_nonneg (κ a 1 - κ t' 1)])
    have h3 : κ a 1 - κ t' 1 = 0 := abs_eq_zero.1 (by
      linarith [abs_nonneg (κ a 0 - κ t' 0), abs_nonneg (κ a 1 - κ t' 1)])
    rcases hproj t' ⟨by linarith, by linarith⟩ with ⟨n, hn⟩ | ⟨n, hn⟩
    · have h4 := ht'.1 n
      rw [show t' - a - n * (2 * Real.pi) = 0 by linarith, abs_zero] at h4
      linarith
    · have h4 := ht'.2 n
      rw [show t' - b - n * (2 * Real.pi) = 0 by linarith, abs_zero] at h4
      linarith
  have hmod : ∀ t' ∈ U, toIcoMod Real.two_pi_pos 0 t' ∈ Set.Icc 0 (2 * Real.pi) ∩ U ∧
      F (toIcoMod Real.two_pi_pos 0 t') = F t' := by
    intro t' ht'
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 t'
    have h2 := samePt_toIcoMod 0 t'
    obtain ⟨j, hj⟩ := h2
    refine ⟨⟨⟨h1.1, by linarith [h1.2]⟩, fun n => ?_, fun n => ?_⟩, ?_⟩
    · have h3 := ht'.1 (n - j)
      have e : toIcoMod Real.two_pi_pos 0 t' - a - n * (2 * Real.pi) =
          t' - a - ((n - j : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [e]
      exact h3
    · have h3 := ht'.2 (n - j)
      have e : toIcoMod Real.two_pi_pos 0 t' - b - n * (2 * Real.pi) =
          t' - b - ((n - j : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [e]
      exact h3
    · simp only [hF]
      rw [SamePt.apply_eq hper ⟨j, hj⟩]
  rcases (Set.Icc 0 (2 * Real.pi) ∩ U).eq_empty_or_nonempty with hE | hE
  · refine ⟨1, one_pos, fun t' h1 h2 => ?_⟩
    have h3 := (hmod t' ⟨h1, h2⟩).1
    rw [hE] at h3
    exact absurd h3 (Set.notMem_empty _)
  · obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn hE hFc.continuousOn
    refine ⟨F t₀, hpos t₀ ht₀.2, fun t' h1 h2 => ?_⟩
    have h3 := hmod t' ⟨h1, h2⟩
    have h4 := isMinOn_iff.1 hmin _ h3.1
    rw [h3.2] at h4
    exact h4

/-! ## The windows -/

/-- **Windows around the double points.**  Let `κ` be a smooth closed curve with double points
at the parameters `a l`, `b l`, where the projections of the two branches cross with the sign
`up l` and the curve runs counterclockwise around the axis, such that the projection of the
curve passes through the projection of a double point only at its two parameters, and such
that the double points are at pairwise different angles.  Then for every small enough `η` the
curve has windows of the size `η` around its double points. -/
theorem exists_isWindowed {κ : ℝ → R3} (hκ : ContDiff ℝ ∞ κ)
    (hper : ∀ t, κ (t + 2 * Real.pi) = κ t) {a b : Fin k → ℝ} (hab : IsChordParams a b)
    (hdouble : ∀ l, κ (a l) = κ (b l))
    (hproj : ∀ l t, SameProj (κ t) (κ (a l)) → SamePt t (a l) ∨ SamePt t (b l))
    (up : Fin k → Bool)
    (hup : ∀ l, 0 < (if up l then 1 else -1 : ℝ) * cross2 (deriv κ (a l)) (deriv κ (b l)))
    (hposa : ∀ l, 0 < cross2 (κ (a l)) (deriv κ (a l)))
    (hposb : ∀ l, 0 < cross2 (κ (b l)) (deriv κ (b l)))
    (hangle : ∀ l l', l ≠ l' → cross2 (κ (a l)) (κ (a l')) ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ → ∃ (μ : ℝ) (x y : Fin k → R3),
      IsWindowed κ a b up η μ x y := by
  have hκc : Continuous κ := hκ.continuous
  have hdet : ∀ l, cross2 (deriv κ (a l)) (deriv κ (b l)) ≠ 0 := by
    intro l h0
    have h := hup l
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  -- the covectors, and the radii on which the velocities stay in their cones
  choose x y hxu hxv hyu hyv hxy using fun l => exists_dual_covectors (hdet l)
  choose ra hra hwa using fun l => exists_pos_window hκ (hxu l) (hyu l) (hposa l)
  choose rb hrb hwb using fun l => exists_pos_window hκ (hyv l) (hxv l) (hposb l)
  obtain ⟨ρa, hρa, hρa'⟩ := exists_pos_le_of_forall_pos hra
  obtain ⟨ρb, hρb, hρb'⟩ := exists_pos_le_of_forall_pos hrb
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ ρa ∧ ρ ≤ ρb :=
    ⟨min ρa ρb, lt_min hρa hρb, min_le_left _ _, min_le_right _ _⟩
  have hwa' : ∀ l t, |t - a l| ≤ ρ → |dot2 (x l) (deriv κ t) - 1| ≤ 1 / 8 ∧
      |dot2 (y l) (deriv κ t)| ≤ 1 / 8 ∧
      cross2 (κ (a l)) (deriv κ (a l)) / 2 ≤ cross2 (κ t) (deriv κ t) :=
    fun l t ht => hwa l t (ht.trans (hρ1.trans (hρa' l)))
  have hwb' : ∀ l t, |t - b l| ≤ ρ → |dot2 (y l) (deriv κ t) - 1| ≤ 1 / 8 ∧
      |dot2 (x l) (deriv κ t)| ≤ 1 / 8 ∧
      cross2 (κ (b l)) (deriv κ (b l)) / 2 ≤ cross2 (κ t) (deriv κ t) :=
    fun l t ht => hwb l t (ht.trans (hρ2.trans (hρb' l)))
  -- the distance of the projection from a double point, away from its two windows
  choose m hm hfar using fun l => exists_pos_le_of_far hκc hper hρ (hproj l)
  choose e he hclose using fun l => exists_pos_close hκc (a l) (half_pos (hm l))
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_le_of_forall_pos he
  obtain ⟨d, hd, hd'⟩ := exists_pos_forall_le_abs_sub (Sum.elim a b)
  obtain ⟨μa, hμa, hμa'⟩ := exists_pos_le_of_forall_pos fun l => half_pos (hposa l)
  obtain ⟨μb, hμb, hμb'⟩ := exists_pos_le_of_forall_pos fun l => half_pos (hposb l)
  obtain ⟨μm, hμm, hμm'⟩ := exists_pos_le_of_forall_pos fun l => half_pos (hm l)
  obtain ⟨N, hN, hNx, hNy⟩ : ∃ N : ℝ, 0 < N ∧ (∀ l, |x l 0| + |x l 1| ≤ N) ∧
      ∀ l, |y l 0| + |y l 1| ≤ N := by
    have h0 : ∀ l ∈ Finset.univ, 0 ≤ |x l 0| + |x l 1| + (|y l 0| + |y l 1|) :=
      fun l _ => by positivity
    refine ⟨1 + ∑ l, (|x l 0| + |x l 1| + (|y l 0| + |y l 1|)), ?_, fun l => ?_, fun l => ?_⟩
    · have h1 := Finset.sum_nonneg h0
      linarith
    · have h1 := Finset.single_le_sum h0 (Finset.mem_univ l)
      have h2 : 0 ≤ |y l 0| + |y l 1| := by positivity
      linarith
    · have h1 := Finset.single_le_sum h0 (Finset.mem_univ l)
      have h2 : 0 ≤ |x l 0| + |x l 1| := by positivity
      linarith
  refine ⟨min (min (ρ / 4) (Real.pi / 8)) (min (η₁ / 2) (d / 17)),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
    fun η hη hη₀ => ?_⟩
  have h1 : 4 * η ≤ ρ := by
    have h := (hη₀.trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have h2 : 8 * η ≤ Real.pi := by
    have h := (hη₀.trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have h3 : 2 * η ≤ η₁ := by
    have h := (hη₀.trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have h4 : 2 * (4 * η) < d := by
    have h := (hη₀.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  obtain ⟨μ, hμ, hμ1, hμ2, hμ3, hμ4⟩ :
      ∃ μ, 0 < μ ∧ μ ≤ μa ∧ μ ≤ μb ∧ μ ≤ μm ∧ μ ≤ 7 / 8 * η / N :=
    ⟨min (min μa μb) (min μm (7 / 8 * η / N)),
      lt_min (lt_min hμa hμb) (lt_min hμm (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨μ, x, y, ?_⟩
  refine
    { contDiff := hκ
      periodic := hper
      eta_pos := hη
      mu_pos := hμ
      eta_le := h2
      sep_aa := fun l l' hll t ht => ?_
      sep_bb := fun l l' hll t ht => ?_
      sep_ab := fun l l' t ht => ?_
      double := hdouble
      cone_a := fun l t ht => ?_
      cone_b := fun l t ht => ?_
      up_iff := fun l => ?_
      pos_a := fun l t ht => ?_
      pos_b := fun l t ht => ?_
      sep := fun l t t' ht hna hnb => ?_
      angle := hangle }
  · exact not_nearMod_of_forall_le
      (hd' (Sum.inl l) (Sum.inl l') fun h => hll (hab.1 l l' h)) h4 ht
  · exact not_nearMod_of_forall_le
      (hd' (Sum.inr l) (Sum.inr l') fun h => hll (hab.2.1 l l' h)) h4 ht
  · exact not_nearMod_of_forall_le (hd' (Sum.inl l) (Sum.inr l') (hab.2.2 l l')) h4 ht
  · exact ⟨(hwa' l t (ht.trans h1)).1, (hwa' l t (ht.trans h1)).2.1⟩
  · exact ⟨(hwb' l t (ht.trans h1)).1, (hwb' l t (ht.trans h1)).2.1⟩
  · have hσ : (if up l then 1 else -1 : ℝ) * (if up l then 1 else -1 : ℝ) = 1 := by
      split_ifs <;> norm_num
    have h := hup l
    by_contra hcon
    have h5 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h.le
    have h6 : (if up l then 1 else -1 : ℝ) * cross2 (x l) (y l) *
        ((if up l then 1 else -1 : ℝ) * cross2 (deriv κ (a l)) (deriv κ (b l))) = 1 := by
      calc _ = ((if up l then 1 else -1 : ℝ) * (if up l then 1 else -1 : ℝ)) *
            (cross2 (x l) (y l) * cross2 (deriv κ (a l)) (deriv κ (b l))) := by ring
        _ = 1 := by rw [hσ, hxy l, one_mul]
    linarith
  · exact hμ1.trans ((hμa' l).trans (hwa' l t (ht.trans h1)).2.2)
  · exact hμ2.trans ((hμb' l).trans (hwb' l t (ht.trans h1)).2.2)
  · have hX := hasDerivAt_dot2 hκ (x l)
    have hY := hasDerivAt_dot2 hκ (y l)
    have hta : |t - a l| ≤ ρ := by linarith
    -- it is enough to separate a covector on the two points
    have hND : ∀ s, κ s = κ t' → 7 / 8 * η ≤ N * (|κ t 0 - κ s 0| + |κ t 1 - κ s 1|) →
        μ ≤ |κ t 0 - κ t' 0| + |κ t 1 - κ t' 1| := by
      intro s hs h
      rw [hs] at h
      refine hμ4.trans ?_
      rw [div_le_iff₀ hN]
      linarith
    have hshift : ∀ n : ℤ, κ (t' - n * (2 * Real.pi)) = κ t' := fun n =>
      SamePt.apply_eq hper ⟨-n, by push_cast; ring⟩
    by_cases hA : ∃ n : ℤ, |t' - a l - n * (2 * Real.pi)| < ρ
    · -- the second point is on the first branch: the covector `x l` separates
      obtain ⟨n, hn⟩ := hA
      have hs1 : |t' - n * (2 * Real.pi) - a l| ≤ ρ := by
        rw [show t' - n * (2 * Real.pi) - a l = t' - a l - n * (2 * Real.pi) by ring]
        exact hn.le
      have hs2 : 3 * η < |t' - n * (2 * Real.pi) - a l| := by
        by_contra hcon
        refine hna ⟨n, ?_⟩
        rw [show t' - a l - n * (2 * Real.pi) = t' - n * (2 * Real.pi) - a l by ring]
        exact not_lt.1 hcon
      refine hND _ (hshift n) ?_
      generalize t' - n * (2 * Real.pi) = s at hs1 hs2 ⊢
      have key : |dot2 (x l) (κ t) - dot2 (x l) (κ s) - 1 * (t - s)| ≤ 1 / 8 * |t - s| :=
        abs_sub_sub_mul_le hX (fun u hu => (hwa' l u hu).1) hta hs1
      have hst : η ≤ |t - s| := by
        have h5 := abs_sub_abs_le_abs_sub (s - a l) (t - a l)
        rw [show s - a l - (t - a l) = s - t by ring, abs_sub_comm s t] at h5
        linarith
      have h6 : 7 / 8 * η ≤ |dot2 (x l) (κ t) - dot2 (x l) (κ s)| := by
        have h7 := abs_sub_abs_le_abs_sub (1 * (t - s)) (dot2 (x l) (κ t) - dot2 (x l) (κ s))
        rw [abs_sub_comm (1 * (t - s))] at h7
        rw [one_mul] at h7 key
        linarith
      have h8 := abs_dot2_sub_le (x l) (κ t) (κ s)
      have h9 : (|x l 0| + |x l 1|) * (|κ t 0 - κ s 0| + |κ t 1 - κ s 1|) ≤
          N * (|κ t 0 - κ s 0| + |κ t 1 - κ s 1|) :=
        mul_le_mul_of_nonneg_right (hNx l) (by positivity)
      linarith
    by_cases hB : ∃ n : ℤ, |t' - b l - n * (2 * Real.pi)| < ρ
    · -- the second point is on the second branch: the covector `y l` separates
      obtain ⟨n, hn⟩ := hB
      have hs1 : |t' - n * (2 * Real.pi) - b l| ≤ ρ := by
        rw [show t' - n * (2 * Real.pi) - b l = t' - b l - n * (2 * Real.pi) by ring]
        exact hn.le
      have hs2 : 3 * η < |t' - n * (2 * Real.pi) - b l| := by
        by_contra hcon
        refine hnb ⟨n, ?_⟩
        rw [show t' - b l - n * (2 * Real.pi) = t' - n * (2 * Real.pi) - b l by ring]
        exact not_lt.1 hcon
      refine hND _ (hshift n) ?_
      generalize t' - n * (2 * Real.pi) = s at hs1 hs2 ⊢
      have haa : |a l - a l| ≤ ρ := by simpa using hρ.le
      have hbb : |b l - b l| ≤ ρ := by simpa using hρ.le
      have key1 : |dot2 (y l) (κ s) - dot2 (y l) (κ (b l)) - 1 * (s - b l)| ≤
          1 / 8 * |s - b l| :=
        abs_sub_sub_mul_le hY (fun u hu => (hwb' l u hu).1) hs1 hbb
      have key2 : |dot2 (y l) (κ t) - dot2 (y l) (κ (a l)) - 0 * (t - a l)| ≤
          1 / 8 * |t - a l| :=
        abs_sub_sub_mul_le hY (fun u hu => by simpa using (hwa' l u hu).2.1) hta haa
      rw [hdouble l, zero_mul, sub_zero] at key2
      have h6 : 7 / 8 * η ≤ |dot2 (y l) (κ t) - dot2 (y l) (κ s)| := by
        have h7 := abs_sub_abs_le_abs_sub (1 * (s - b l))
          (dot2 (y l) (κ s) - dot2 (y l) (κ (b l)))
        rw [abs_sub_comm (1 * (s - b l))] at h7
        have h8 := abs_sub_abs_le_abs_sub (dot2 (y l) (κ s) - dot2 (y l) (κ (b l)))
          (dot2 (y l) (κ t) - dot2 (y l) (κ (b l)))
        rw [show dot2 (y l) (κ s) - dot2 (y l) (κ (b l)) -
          (dot2 (y l) (κ t) - dot2 (y l) (κ (b l))) =
            -(dot2 (y l) (κ t) - dot2 (y l) (κ s)) by ring, abs_neg] at h8
        rw [one_mul] at h7 key1
        linarith
      have h8 := abs_dot2_sub_le (y l) (κ t) (κ s)
      have h9 : (|y l 0| + |y l 1|) * (|κ t 0 - κ s 0| + |κ t 1 - κ s 1|) ≤
          N * (|κ t 0 - κ s 0| + |κ t 1 - κ s 1|) :=
        mul_le_mul_of_nonneg_right (hNy l) (by positivity)
      linarith
    · -- the second point is away from both branches
      push Not at hA hB
      have h5 := hfar l t' hA hB
      have h6 := hclose l t (ht.trans (h3.trans (hη₁' l)))
      have h7 := abs_sub_le (κ (a l) 0) (κ t 0) (κ t' 0)
      have h8 := abs_sub_le (κ (a l) 1) (κ t 1) (κ t' 1)
      rw [abs_sub_comm (κ (a l) 0) (κ t 0)] at h7
      rw [abs_sub_comm (κ (a l) 1) (κ t 1)] at h8
      have h9 := hμ3.trans (hμm' l)
      linarith

end Vassiliev
