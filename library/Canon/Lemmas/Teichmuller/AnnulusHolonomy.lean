/-
The core loop of the developed annulus: its lift to the strip of triangles and the holonomy.
-/
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Teichmuller.IdealAnnulus
import Canon.Teichmuller.HolonomyLift
import Canon.Teichmuller.ShearEvaluation

/-!
# The core loop of the developed annulus

The core loop of the annulus cut into two triangles (`Teichmuller.annulusLoop`) crosses the two
interior edges once each.  It lifts to the middle line of the strip of triangles, which the
development `Teichmuller.annulusDev ℓ β` sends to the imaginary axis: the axis of the dilation
`z ↦ exp ℓ * z`, the holonomy of the shift of the strip.  The developed loop runs up this axis,
from the point `exp (β / 2) i` at the time `0` to the point `exp ℓ * exp (β / 2) i` at the time
`1`, with a continuous and positive speed.  So the canonical lift of the holonomy along the loop
is the diagonal matrix with entries `exp (ℓ / 2)` and `exp (-ℓ / 2)`, whatever the parameter `β`.

In each triangle of the strip the point of the loop at the time `t` is the point of a quadratic
form `A x ^ 2 + C y ^ 2` whose coefficients are affine functions of `t`.  Its height above the
real axis is `√(A / C)`, and the derivative of `A / C` is a constant, the same in all triangles,
divided by `C ^ 2`: the speed does not jump when the loop crosses an edge.

## Main definitions and statements

* `Teichmuller.annulusLift`: the lift of the core loop to the strip of triangles;
  `Teichmuller.continuous_annulusLift`, `Teichmuller.annulusProj_annulusLift`.
* `Teichmuller.annulusRatio`: the square of the height of the developed loop;
  `Teichmuller.hasDerivAt_annulusRatio`, `Teichmuller.annulusDev_annulusLift`.
* `Teichmuller.isTangentLift_of_axis`: the tangent lift of a curve that runs up the imaginary
  axis.
* `Teichmuller.isHolonomyLift_annulusLoop`: the lift of the holonomy along the loop.
* `Teichmuller.shearEval_annulus_monomial`: the value of a monomial at numbers on the two
  interior edges.
-/

open UpperHalfPlane Topology
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

open Surface.IdealRealization

/-! ### The lift of the core loop -/

/-- A vector with non-negative coordinates of sum `1`, none of them `1`, is a point of the ideal
triangle. -/
theorem vec_mem_idealTriangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1) :
    (![a, b, c] : Fin 3 → ℝ) ∈ Surface.idealTriangle := by
  rw [Surface.mem_idealTriangle_iff]
  refine ⟨fun i => ?_, hs, fun i => ?_⟩
  · fin_cases i
    exacts [ha, hb, hc]
  · fin_cases i
    exacts [ha1, hb1, hc1]

/-- The lift of the core loop of the annulus to the strip of triangles: the middle line of the
strip, which crosses the copies `(n, 0)` and `(n, 1)` of the triangles for the times between
`n` and `n + 1`. -/
noncomputable def annulusLift (t : ℝ) : AnnulusCover :=
  if Int.fract t ≤ 1 / 2 then
    mkOfPlane _ (⌊t⌋, 0) ![1 / 2 - Int.fract t, Int.fract t, 1 / 2]
  else mkOfPlane _ (⌊t⌋, 1) ![1 / 2, Int.fract t - 1 / 2, 1 - Int.fract t]

/-- The lift of the core loop projects to the core loop. -/
theorem annulusProj_annulusLift (t : ℝ) : annulusProj (annulusLift t) = annulusLoop t := by
  unfold annulusLift annulusLoop annulusProj
  split_ifs <;> exact cyclicProj_mkOfPlane _ _ _ _

/-- The middle of the diagonal of the copies `(n, 0)` and `(n, 1)`. -/
theorem mkOfPlane_diagonal (n : ℤ) :
    mkOfPlane (cyclicSide annulusSide annulusShift) (n, 0) ![0, 1 / 2, 1 / 2] =
      mkOfPlane (cyclicSide annulusSide annulusShift) (n, 1) ![1 / 2, 0, 1 / 2] := by
  have hx : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ Surface.idealTriangle :=
    vec_mem_idealTriangle le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hy : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ Surface.idealTriangle :=
    vec_mem_idealTriangle (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [mkOfPlane_of_mem _ hx, mkOfPlane_of_mem _ hy]
  have g := mk_cyclic_eq_of_glued (side := annulusSide) annulusShift
    (f := 0) (g := 1) (k := 1) (l := 2) (by decide) (by decide) (x := ⟨_, hx⟩) (y := ⟨_, hy⟩)
    rfl rfl rfl rfl n
  have e : n + annulusShift 0 1 - annulusShift 1 2 = n := by simp [annulusShift]
  rw [e] at g
  exact g

/-- The middle of the side shared by the copies `(n, 1)` and `(n + 1, 0)`. -/
theorem mkOfPlane_crossing (n : ℤ) :
    mkOfPlane (cyclicSide annulusSide annulusShift) (n, 1) ![1 / 2, 1 / 2, 0] =
      mkOfPlane (cyclicSide annulusSide annulusShift) (n + 1, 0) ![1 / 2, 0, 1 / 2] := by
  have hx : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ Surface.idealTriangle :=
    vec_mem_idealTriangle (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hy : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ Surface.idealTriangle :=
    vec_mem_idealTriangle (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [mkOfPlane_of_mem _ hx, mkOfPlane_of_mem _ hy]
  have g := mk_cyclic_eq_of_glued (side := annulusSide) annulusShift
    (f := 1) (g := 0) (k := 0) (l := 2) (by decide) (by decide) (x := ⟨_, hx⟩) (y := ⟨_, hy⟩)
    rfl rfl rfl rfl n
  have e : n + annulusShift 1 0 - annulusShift 0 2 = n + 1 := by simp [annulusShift]
  rw [e] at g
  exact g

/-- The lift of the core loop in the copy `(n, 0)`, for the times between `n` and `n + 1 / 2`. -/
theorem annulusLift_of_le {t : ℝ} (n : ℤ) (h0 : (n : ℝ) ≤ t) (h1 : t ≤ n + 1 / 2) :
    annulusLift t = mkOfPlane _ (n, 0) ![1 / 2 - (t - n), t - n, 1 / 2] := by
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨h0, by linarith⟩
  have hfr : Int.fract t = t - n := by rw [Int.fract, hfl]
  unfold annulusLift
  rw [if_pos (by rw [hfr]; linarith), hfl, hfr]

/-- The lift of the core loop in the copy `(n, 1)`, for the times between `n + 1 / 2` and
`n + 1`. -/
theorem annulusLift_of_ge {t : ℝ} (n : ℤ) (h0 : (n : ℝ) + 1 / 2 ≤ t) (h1 : t ≤ n + 1) :
    annulusLift t = mkOfPlane _ (n, 1) ![1 / 2, t - n - 1 / 2, 1 - (t - n)] := by
  rcases h1.eq_or_lt with h1 | h1
  · -- the end of the copy `(n, 1)` is the beginning of the copy `(n + 1, 0)`
    have e := annulusLift_of_le (t := t) (n + 1) (by push_cast; linarith) (by push_cast; linarith)
    have e1 : (![1 / 2 - (t - ((n + 1 : ℤ) : ℝ)), t - ((n + 1 : ℤ) : ℝ), 1 / 2] : Fin 3 → ℝ) =
        ![1 / 2, 0, 1 / 2] := by
      rw [show t - ((n + 1 : ℤ) : ℝ) = 0 by push_cast; linarith]
      norm_num
    have e2 : (![1 / 2, t - n - 1 / 2, 1 - (t - n)] : Fin 3 → ℝ) = ![1 / 2, 1 / 2, 0] := by
      rw [show t - (n : ℝ) = 1 by linarith]
      norm_num
    rw [e, e1, e2, mkOfPlane_crossing]
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, h1⟩
    have hfr : Int.fract t = t - n := by rw [Int.fract, hfl]
    rcases h0.eq_or_lt with h0 | h0
    · -- the end of the copy `(n, 0)` is the beginning of the copy `(n, 1)`
      have e := annulusLift_of_le (t := t) n (by linarith) (by linarith)
      have e1 : (![1 / 2 - (t - n), t - n, 1 / 2] : Fin 3 → ℝ) = ![0, 1 / 2, 1 / 2] := by
        rw [show t - (n : ℝ) = 1 / 2 by linarith]
        norm_num
      have e2 : (![1 / 2, t - n - 1 / 2, 1 - (t - n)] : Fin 3 → ℝ) = ![1 / 2, 0, 1 / 2] := by
        rw [show t - (n : ℝ) = 1 / 2 by linarith]
        norm_num
      rw [e, e1, e2, mkOfPlane_diagonal]
    · unfold annulusLift
      rw [if_neg (by rw [hfr]; linarith), hfl, hfr]

/-- A vector whose three coordinates depend continuously on a parameter. -/
theorem continuous_vec3 {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous fun t => (![a t, b t, c t] : Fin 3 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [ha, hb, hc]

/-- The lift of the core loop to the strip of triangles is continuous. -/
theorem continuous_annulusLift : Continuous annulusLift := by
  let C : ℤ ⊕ ℤ → Set ℝ := Sum.elim (fun n => Set.Icc (n : ℝ) (n + 1 / 2))
    (fun n => Set.Icc ((n : ℝ) + 1 / 2) (n + 1))
  have hsub : ∀ (i : ℤ ⊕ ℤ) (u : ℝ), u ∈ C i →
      (Sum.elim id id i : ℤ) ≤ u ∧ u ≤ (Sum.elim id id i : ℤ) + 1 := by
    rintro (n | n) u hu
    · have h1 : (n : ℝ) ≤ u := hu.1
      have h2 : u ≤ n + 1 / 2 := hu.2
      exact ⟨h1, by change u ≤ (n : ℝ) + 1; linarith⟩
    · have h1 : (n : ℝ) + 1 / 2 ≤ u := hu.1
      have h2 : u ≤ n + 1 := hu.2
      exact ⟨by change (n : ℝ) ≤ u; linarith, h2⟩
  refine LocallyFinite.continuous (f := C) ?_ ?_ ?_ ?_
  · intro t
    refine ⟨Set.Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    refine (((Set.finite_Icc (⌊t⌋ - 2) (⌊t⌋ + 2)).image Sum.inl).union
      ((Set.finite_Icc (⌊t⌋ - 2) (⌊t⌋ + 2)).image Sum.inr)).subset ?_
    rintro i ⟨u, hu, hu'⟩
    obtain ⟨h1, h2⟩ := hsub i u hu
    have hfl := Int.floor_le t
    have hfl' := Int.lt_floor_add_one t
    have a : ((⌊t⌋ - 2 : ℤ) : ℝ) < ((Sum.elim id id i : ℤ) : ℝ) := by
      push_cast
      linarith [hu'.1]
    have b : ((Sum.elim id id i : ℤ) : ℝ) < ((⌊t⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [hu'.2]
    have a' : ⌊t⌋ - 2 < Sum.elim id id i := by exact_mod_cast a
    have b' : Sum.elim id id i < ⌊t⌋ + 2 := by exact_mod_cast b
    rcases i with n | n
    · exact Or.inl ⟨n, ⟨a'.le, b'.le⟩, rfl⟩
    · exact Or.inr ⟨n, ⟨a'.le, b'.le⟩, rfl⟩
  · refine Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 ?_
    have hfl := Int.floor_le t
    have hfl' := Int.lt_floor_add_one t
    have hfr : Int.fract t = t - ⌊t⌋ := rfl
    by_cases h : Int.fract t ≤ 1 / 2
    · exact ⟨Sum.inl ⌊t⌋, hfl, by linarith⟩
    · exact ⟨Sum.inr ⌊t⌋, by linarith, hfl'.le⟩
  · rintro (n | n) <;> exact isClosed_Icc
  · rintro (n | n)
    · refine ContinuousOn.congr (f := fun t : ℝ => mkOfPlane (cyclicSide annulusSide annulusShift)
        (n, 0) ![1 / 2 - (t - n), t - n, 1 / 2]) ?_ fun t ht => annulusLift_of_le n ht.1 ht.2
      exact (continuousOn_mkOfPlane _ _).comp
        (continuous_vec3 (by fun_prop) (by fun_prop) continuous_const).continuousOn
        fun t ht => annulusLoop_mem_zero (by linarith [ht.1]) (by linarith [ht.2])
    · refine ContinuousOn.congr (f := fun t : ℝ => mkOfPlane (cyclicSide annulusSide annulusShift)
        (n, 1) ![1 / 2, t - n - 1 / 2, 1 - (t - n)]) ?_ fun t ht => annulusLift_of_ge n ht.1 ht.2
      exact (continuousOn_mkOfPlane _ _).comp
        (continuous_vec3 continuous_const (by fun_prop) (by fun_prop)).continuousOn
        fun t ht => annulusLoop_mem_one (by linarith [ht.1]) (by linarith [ht.2])

/-! ### The quadratic forms along the lifted loop -/

/-- The coefficients of the quadratic forms of the points of the lifted loop in the copy
`(n, 0)`. -/
theorem annulusCoeff_annulusLift_of_le (ℓ β : ℝ) (φ : ℝ × ℝ → ℝ) {t : ℝ} (n : ℤ)
    (h0 : (n : ℝ) ≤ t) (h1 : t ≤ n + 1 / 2) :
    annulusCoeff ℓ β φ (annulusLift t) =
      (1 / 2 - (t - n)) * φ (posVec (Real.exp (ℓ / 2) ^ n)) +
        (t - n) * φ (posVec (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n)) +
        1 / 2 * φ (negVec (Real.exp (β / 2) * Real.exp (ℓ / 2) ^ n)) := by
  have hm := annulusLoop_mem_zero (s := t - n) (by linarith) (by linarith)
  rw [annulusLift_of_le n h0 h1, mkOfPlane_of_mem _ hm, annulusCoeff_mk]
  rfl

/-- The coefficients of the quadratic forms of the points of the lifted loop in the copy
`(n, 1)`. -/
theorem annulusCoeff_annulusLift_of_ge (ℓ β : ℝ) (φ : ℝ × ℝ → ℝ) {t : ℝ} (n : ℤ)
    (h0 : (n : ℝ) + 1 / 2 ≤ t) (h1 : t ≤ n + 1) :
    annulusCoeff ℓ β φ (annulusLift t) =
      1 / 2 * φ (posVec (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n)) +
        (t - n - 1 / 2) * φ (negVec (Real.exp (β / 2) *
          (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n))) +
        (1 - (t - n)) * φ (negVec (Real.exp (β / 2) * Real.exp (ℓ / 2) ^ n)) := by
  have hm := annulusLoop_mem_one (s := t - n) (by linarith) (by linarith)
  rw [annulusLift_of_ge n h0 h1, mkOfPlane_of_mem _ hm, annulusCoeff_mk]
  rfl

/-- Every time lies in the first or in the second half of a period. -/
theorem exists_int_half (t : ℝ) :
    ∃ n : ℤ, ((n : ℝ) ≤ t ∧ t ≤ n + 1 / 2) ∨ ((n : ℝ) + 1 / 2 ≤ t ∧ t ≤ n + 1) := by
  have hfl := Int.floor_le t
  have hfl' := Int.lt_floor_add_one t
  by_cases h : t ≤ ⌊t⌋ + 1 / 2
  · exact ⟨⌊t⌋, Or.inl ⟨hfl, h⟩⟩
  · exact ⟨⌊t⌋, Or.inr ⟨by linarith, hfl'.le⟩⟩

/-- The quadratic forms of the points of the lifted loop have no middle term: the loop is
developed on the imaginary axis. -/
theorem annulusCoeff_mul_annulusLift (ℓ β t : ℝ) :
    annulusCoeff ℓ β (fun v => v.1 * v.2) (annulusLift t) = 0 := by
  have hσ : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp (β / 2) ≠ 0 := (Real.exp_pos _).ne'
  obtain ⟨n, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := exists_int_half t
  · have he : Real.exp (ℓ / 2) ^ n ≠ 0 := zpow_ne_zero _ hσ
    rw [annulusCoeff_annulusLift_of_le ℓ β _ n h0 h1]
    simp only [posVec, negVec]
    field_simp
    ring
  · have he : Real.exp (ℓ / 2) ^ n ≠ 0 := zpow_ne_zero _ hσ
    rw [annulusCoeff_annulusLift_of_ge ℓ β _ n h0 h1]
    simp only [posVec, negVec]
    field_simp
    ring

/-- The last coefficient of the quadratic forms of the points of the lifted loop is positive. -/
theorem annulusCoeff_snd_annulusLift_pos (ℓ β t : ℝ) :
    0 < annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) := by
  have hσ : 0 < Real.exp (ℓ / 2) := Real.exp_pos _
  have hb : 0 < Real.exp (β / 2) := Real.exp_pos _
  obtain ⟨n, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := exists_int_half t
  · have he : 0 < Real.exp (ℓ / 2) ^ n := zpow_pos hσ _
    rw [annulusCoeff_annulusLift_of_le ℓ β _ n h0 h1]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _)))
      (mul_pos (by norm_num) (by simp only [negVec]; positivity))
  · have he : 0 < Real.exp (ℓ / 2) ^ n := zpow_pos hσ _
    rw [annulusCoeff_annulusLift_of_ge ℓ β _ n h0 h1]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (by simp only [posVec]; positivity))
        (mul_nonneg (by linarith) (sq_nonneg _))) (mul_nonneg (by linarith) (sq_nonneg _))

/-- The first coefficient of the quadratic forms of the points of the lifted loop is positive. -/
theorem annulusCoeff_fst_annulusLift_pos (ℓ β t : ℝ) :
    0 < annulusCoeff ℓ β (fun v => v.1 ^ 2) (annulusLift t) := by
  have hσ : 0 < Real.exp (ℓ / 2) := Real.exp_pos _
  have hb : 0 < Real.exp (β / 2) := Real.exp_pos _
  obtain ⟨n, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := exists_int_half t
  · have he : 0 < Real.exp (ℓ / 2) ^ n := zpow_pos hσ _
    rw [annulusCoeff_annulusLift_of_le ℓ β _ n h0 h1]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _)))
      (mul_pos (by norm_num) (by simp only [negVec, neg_sq]; positivity))
  · have he : 0 < Real.exp (ℓ / 2) ^ n := zpow_pos hσ _
    rw [annulusCoeff_annulusLift_of_ge ℓ β _ n h0 h1]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (by simp only [posVec]; positivity))
        (mul_nonneg (by linarith) (sq_nonneg _))) (mul_nonneg (by linarith) (sq_nonneg _))

/-- The square of the height of the developed loop above the real axis: the quotient of the
first and of the last coefficient of the quadratic form of its point at the time `t`. -/
noncomputable def annulusRatio (ℓ β t : ℝ) : ℝ :=
  annulusCoeff ℓ β (fun v => v.1 ^ 2) (annulusLift t) /
    annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t)

/-- The square of the height of the developed loop is positive. -/
theorem annulusRatio_pos (ℓ β t : ℝ) : 0 < annulusRatio ℓ β t :=
  div_pos (annulusCoeff_fst_annulusLift_pos ℓ β t) (annulusCoeff_snd_annulusLift_pos ℓ β t)

/-- A function which has the derivative `f' t` at every point `t` of each of the intervals
`[n, n + 1 / 2]` and `[n + 1 / 2, n + 1]`, within the interval, is differentiable with
derivative `f'`. -/
theorem hasDerivAt_of_half_periods {f f' : ℝ → ℝ}
    (h0 : ∀ (n : ℤ) (t : ℝ), (n : ℝ) ≤ t → t ≤ n + 1 / 2 →
      HasDerivWithinAt f (f' t) (Set.Icc (n : ℝ) (n + 1 / 2)) t)
    (h1 : ∀ (n : ℤ) (t : ℝ), (n : ℝ) + 1 / 2 ≤ t → t ≤ n + 1 →
      HasDerivWithinAt f (f' t) (Set.Icc ((n : ℝ) + 1 / 2) (n + 1)) t) (t : ℝ) :
    HasDerivAt f (f' t) t := by
  have hfl := Int.floor_le t
  have hfl' := Int.lt_floor_add_one t
  rcases lt_trichotomy t (⌊t⌋ + 1 / 2) with h | h | h
  · rcases hfl.lt_or_eq with h' | h'
    · exact (h0 ⌊t⌋ t hfl h.le).hasDerivAt (Icc_mem_nhds h' h)
    · -- the time `t` is an integer: it ends a period and begins the next one
      have e : ((⌊t⌋ - 1 : ℤ) : ℝ) + 1 = ⌊t⌋ := by
        push_cast
        ring
      have a := h1 (⌊t⌋ - 1) t (by push_cast; linarith) (by push_cast; linarith)
      rw [e] at a
      have u := a.union (h0 ⌊t⌋ t hfl h.le)
      rw [Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by linarith)] at u
      exact u.hasDerivAt (Icc_mem_nhds (by push_cast; linarith) (by linarith))
  · have u := (h0 ⌊t⌋ t hfl h.le).union (h1 ⌊t⌋ t h.ge hfl'.le)
    rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at u
    exact u.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  · exact (h1 ⌊t⌋ t h.le hfl'.le).hasDerivAt (Icc_mem_nhds h hfl')

/-- The derivative of the square of the height of the developed loop, in the copy `(n, 0)`. -/
theorem hasDerivWithinAt_annulusRatio_of_le (ℓ β : ℝ) (n : ℤ) {t : ℝ} (h0 : (n : ℝ) ≤ t)
    (h1 : t ≤ n + 1 / 2) :
    HasDerivWithinAt (annulusRatio ℓ β)
      ((Real.exp (ℓ / 2) ^ 2 - 1) * (1 + Real.exp (β / 2) ^ 2) *
          (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2) /
          (2 * Real.exp (β / 2) ^ 2 * Real.exp (ℓ / 2) ^ 2) /
        annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) ^ 2)
      (Set.Icc (n : ℝ) (n + 1 / 2)) t := by
  have hσ : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp (β / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp (ℓ / 2) ^ n ≠ 0 := zpow_ne_zero _ hσ
  have hCt := annulusCoeff_snd_annulusLift_pos ℓ β t
  have hA : ∀ u ∈ Set.Icc (n : ℝ) (n + 1 / 2),
      annulusCoeff ℓ β (fun v => v.1 ^ 2) (annulusLift u) =
        (1 / 2 - (u - n)) * (Real.exp (ℓ / 2) ^ n) ^ 2 +
          (u - n) * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n) ^ 2 +
          1 / 2 * (Real.exp (β / 2) * Real.exp (ℓ / 2) ^ n) ^ 2 := fun u hu => by
    rw [annulusCoeff_annulusLift_of_le ℓ β _ n hu.1 hu.2]
    simp only [posVec, negVec, neg_sq]
  have hC : ∀ u ∈ Set.Icc (n : ℝ) (n + 1 / 2),
      annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift u) =
        (1 / 2 - (u - n)) * (Real.exp (ℓ / 2) ^ n)⁻¹ ^ 2 +
          (u - n) * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n)⁻¹ ^ 2 +
          1 / 2 * (Real.exp (β / 2) * Real.exp (ℓ / 2) ^ n)⁻¹ ^ 2 := fun u hu => by
    rw [annulusCoeff_annulusLift_of_le ℓ β _ n hu.1 hu.2]
    simp only [posVec, negVec]
  generalize Real.exp (ℓ / 2) ^ n = e at he hA hC
  generalize Real.exp (ℓ / 2) = σ at hσ hA hC ⊢
  generalize Real.exp (β / 2) = b at hb hA hC ⊢
  have hd := (hasDerivAt_id' t).sub_const (n : ℝ)
  have dA : HasDerivAt (fun u : ℝ => (1 / 2 - (u - n)) * e ^ 2 + (u - n) * (σ * e) ^ 2 +
      1 / 2 * (b * e) ^ 2) ((σ * e) ^ 2 - e ^ 2) t :=
    ((((hd.const_sub (1 / 2)).mul_const (e ^ 2)).add (hd.mul_const ((σ * e) ^ 2))).add_const
      (1 / 2 * (b * e) ^ 2)).congr_deriv (by ring)
  have dC : HasDerivAt (fun u : ℝ => (1 / 2 - (u - n)) * e⁻¹ ^ 2 + (u - n) * (σ * e)⁻¹ ^ 2 +
      1 / 2 * (b * e)⁻¹ ^ 2) ((σ * e)⁻¹ ^ 2 - e⁻¹ ^ 2) t :=
    ((((hd.const_sub (1 / 2)).mul_const (e⁻¹ ^ 2)).add
      (hd.mul_const ((σ * e)⁻¹ ^ 2))).add_const (1 / 2 * (b * e)⁻¹ ^ 2)).congr_deriv (by ring)
  have hCt' := hC t ⟨h0, h1⟩
  have d := dA.fun_div dC (by rw [← hCt']; exact hCt.ne')
  have key : ((σ * e) ^ 2 - e ^ 2) * ((1 / 2 - (t - n)) * e⁻¹ ^ 2 + (t - n) * (σ * e)⁻¹ ^ 2 +
        1 / 2 * (b * e)⁻¹ ^ 2) -
      ((1 / 2 - (t - n)) * e ^ 2 + (t - n) * (σ * e) ^ 2 + 1 / 2 * (b * e) ^ 2) *
        ((σ * e)⁻¹ ^ 2 - e⁻¹ ^ 2) =
      (σ ^ 2 - 1) * (1 + b ^ 2) * (σ ^ 2 + b ^ 2) / (2 * b ^ 2 * σ ^ 2) := by
    field_simp
    ring
  rw [key, ← hCt'] at d
  exact d.hasDerivWithinAt.congr (fun u hu => by rw [annulusRatio, hA u hu, hC u hu])
    (by rw [annulusRatio, hA t ⟨h0, h1⟩, hC t ⟨h0, h1⟩])

/-- The derivative of the square of the height of the developed loop, in the copy `(n, 1)`. -/
theorem hasDerivWithinAt_annulusRatio_of_ge (ℓ β : ℝ) (n : ℤ) {t : ℝ} (h0 : (n : ℝ) + 1 / 2 ≤ t)
    (h1 : t ≤ n + 1) :
    HasDerivWithinAt (annulusRatio ℓ β)
      ((Real.exp (ℓ / 2) ^ 2 - 1) * (1 + Real.exp (β / 2) ^ 2) *
          (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2) /
          (2 * Real.exp (β / 2) ^ 2 * Real.exp (ℓ / 2) ^ 2) /
        annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) ^ 2)
      (Set.Icc ((n : ℝ) + 1 / 2) (n + 1)) t := by
  have hσ : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp (β / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he : Real.exp (ℓ / 2) ^ n ≠ 0 := zpow_ne_zero _ hσ
  have hCt := annulusCoeff_snd_annulusLift_pos ℓ β t
  have hA : ∀ u ∈ Set.Icc ((n : ℝ) + 1 / 2) (n + 1),
      annulusCoeff ℓ β (fun v => v.1 ^ 2) (annulusLift u) =
        1 / 2 * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n) ^ 2 +
          (u - n - 1 / 2) * (Real.exp (β / 2) * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n)) ^ 2 +
          (1 - (u - n)) * (Real.exp (β / 2) * Real.exp (ℓ / 2) ^ n) ^ 2 := fun u hu => by
    rw [annulusCoeff_annulusLift_of_ge ℓ β _ n hu.1 hu.2]
    simp only [posVec, negVec, neg_sq]
  have hC : ∀ u ∈ Set.Icc ((n : ℝ) + 1 / 2) (n + 1),
      annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift u) =
        1 / 2 * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n)⁻¹ ^ 2 +
          (u - n - 1 / 2) *
            (Real.exp (β / 2) * (Real.exp (ℓ / 2) * Real.exp (ℓ / 2) ^ n))⁻¹ ^ 2 +
          (1 - (u - n)) * (Real.exp (β / 2) * Real.exp (ℓ / 2) ^ n)⁻¹ ^ 2 := fun u hu => by
    rw [annulusCoeff_annulusLift_of_ge ℓ β _ n hu.1 hu.2]
    simp only [posVec, negVec]
  generalize Real.exp (ℓ / 2) ^ n = e at he hA hC
  generalize Real.exp (ℓ / 2) = σ at hσ hA hC ⊢
  generalize Real.exp (β / 2) = b at hb hA hC ⊢
  have hd := (hasDerivAt_id' t).sub_const (n : ℝ)
  have dA : HasDerivAt (fun u : ℝ => 1 / 2 * (σ * e) ^ 2 + (u - n - 1 / 2) * (b * (σ * e)) ^ 2 +
      (1 - (u - n)) * (b * e) ^ 2) ((b * (σ * e)) ^ 2 - (b * e) ^ 2) t :=
    ((((hd.sub_const (1 / 2)).mul_const ((b * (σ * e)) ^ 2)).const_add
      (1 / 2 * (σ * e) ^ 2)).add ((hd.const_sub 1).mul_const ((b * e) ^ 2))).congr_deriv (by ring)
  have dC : HasDerivAt (fun u : ℝ => 1 / 2 * (σ * e)⁻¹ ^ 2 +
      (u - n - 1 / 2) * (b * (σ * e))⁻¹ ^ 2 + (1 - (u - n)) * (b * e)⁻¹ ^ 2)
      ((b * (σ * e))⁻¹ ^ 2 - (b * e)⁻¹ ^ 2) t :=
    ((((hd.sub_const (1 / 2)).mul_const ((b * (σ * e))⁻¹ ^ 2)).const_add
      (1 / 2 * (σ * e)⁻¹ ^ 2)).add ((hd.const_sub 1).mul_const ((b * e)⁻¹ ^ 2))).congr_deriv
      (by ring)
  have hCt' := hC t ⟨h0, h1⟩
  have d := dA.fun_div dC (by rw [← hCt']; exact hCt.ne')
  have key : ((b * (σ * e)) ^ 2 - (b * e) ^ 2) * (1 / 2 * (σ * e)⁻¹ ^ 2 +
        (t - n - 1 / 2) * (b * (σ * e))⁻¹ ^ 2 + (1 - (t - n)) * (b * e)⁻¹ ^ 2) -
      (1 / 2 * (σ * e) ^ 2 + (t - n - 1 / 2) * (b * (σ * e)) ^ 2 + (1 - (t - n)) * (b * e) ^ 2) *
        ((b * (σ * e))⁻¹ ^ 2 - (b * e)⁻¹ ^ 2) =
      (σ ^ 2 - 1) * (1 + b ^ 2) * (σ ^ 2 + b ^ 2) / (2 * b ^ 2 * σ ^ 2) := by
    field_simp
    ring
  rw [key, ← hCt'] at d
  exact d.hasDerivWithinAt.congr (fun u hu => by rw [annulusRatio, hA u hu, hC u hu])
    (by rw [annulusRatio, hA t ⟨h0, h1⟩, hC t ⟨h0, h1⟩])

/-- The square of the height of the developed loop is differentiable, and its derivative is a
constant divided by the square of the last coefficient of the quadratic form. -/
theorem hasDerivAt_annulusRatio (ℓ β t : ℝ) :
    HasDerivAt (annulusRatio ℓ β)
      ((Real.exp (ℓ / 2) ^ 2 - 1) * (1 + Real.exp (β / 2) ^ 2) *
          (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2) /
          (2 * Real.exp (β / 2) ^ 2 * Real.exp (ℓ / 2) ^ 2) /
        annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) ^ 2) t :=
  hasDerivAt_of_half_periods (f' := fun t => (Real.exp (ℓ / 2) ^ 2 - 1) *
    (1 + Real.exp (β / 2) ^ 2) * (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2) /
      (2 * Real.exp (β / 2) ^ 2 * Real.exp (ℓ / 2) ^ 2) /
        annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) ^ 2)
    (fun n _ h0 h1 => hasDerivWithinAt_annulusRatio_of_le ℓ β n h0 h1)
    (fun n _ h0 h1 => hasDerivWithinAt_annulusRatio_of_ge ℓ β n h0 h1) t

/-- The development of the strip sends the lift of the core loop to the imaginary axis: the
point at the time `t` is `√ρ i`, where `ρ` is `Teichmuller.annulusRatio` at the time `t`. -/
theorem annulusDev_annulusLift {ℓ : ℝ} (hℓ : 0 < ℓ) (β t : ℝ) :
    (annulusDev ℓ β (annulusLift t) : ℂ) = (Real.sqrt (annulusRatio ℓ β t) : ℂ) * Complex.I := by
  have hA := annulusCoeff_fst_annulusLift_pos ℓ β t
  have hC := annulusCoeff_snd_annulusLift_pos ℓ β t
  rw [annulusDev_eq_kleinPoint hℓ, annulusCoeff_mul_annulusLift, annulusRatio]
  generalize annulusCoeff ℓ β (fun v => v.1 ^ 2) (annulusLift t) = A at hA
  generalize annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) = C at hC
  have e : A / C = A * C / C ^ 2 := by
    field_simp
  apply Complex.ext
  · simp [kleinPoint]
  · rw [e, Real.sqrt_div (mul_nonneg hA.le hC.le), Real.sqrt_sq hC.le]
    simp [kleinPoint]

/-- The square of the height of the developed loop at the time `0`. -/
theorem annulusRatio_zero (ℓ β : ℝ) : annulusRatio ℓ β 0 = Real.exp (β / 2) ^ 2 := by
  have hb : Real.exp (β / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb' : 0 < 1 + Real.exp (β / 2) ^ 2 := by positivity
  rw [annulusRatio, annulusCoeff_annulusLift_of_le ℓ β _ 0 (by simp) (by norm_num),
    annulusCoeff_annulusLift_of_le ℓ β _ 0 (by simp) (by norm_num)]
  simp only [posVec, negVec, zpow_zero, Int.cast_zero, sub_zero, neg_sq, mul_one, zero_mul,
    add_zero, one_pow, inv_one]
  field_simp
  ring

/-- The square of the height of the developed loop at the time `1`. -/
theorem annulusRatio_one (ℓ β : ℝ) :
    annulusRatio ℓ β 1 = (Real.exp (ℓ / 2) ^ 2 * Real.exp (β / 2)) ^ 2 := by
  have hσ : Real.exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp (β / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hb' : 0 < 1 + Real.exp (β / 2) ^ 2 := by positivity
  rw [annulusRatio, annulusCoeff_annulusLift_of_le ℓ β _ 1 (by simp) (by norm_num),
    annulusCoeff_annulusLift_of_le ℓ β _ 1 (by simp) (by norm_num)]
  simp only [posVec, negVec, zpow_one, Int.cast_one, sub_self, sub_zero, neg_sq, zero_mul,
    add_zero]
  field_simp
  ring

/-! ### The holonomy along the core loop -/

/-- A curve that runs up the imaginary axis, the point at the time `t` being `φ t i` for a
function `φ` with positive derivative: following its direction from the time `0` to the time `1`
gives the diagonal matrix of the dilation `z ↦ (φ 1 / φ 0) z`. -/
theorem isTangentLift_of_axis {c : ℝ → ℍ} {φ φ' : ℝ → ℝ}
    (hc : ∀ t, (c t : ℂ) = (φ t : ℂ) * Complex.I) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, 0 < φ' t) : IsTangentLift c (dil (Real.log (φ 1 / φ 0) / 2)) := by
  have hpos : ∀ t, 0 < φ t := fun t => by
    have h := (c t).coe_im_pos
    rw [hc t] at h
    simpa using h
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hexp : ∀ t, Real.exp (2 * (Real.log (φ t / φ 0) / 2)) = φ t / φ 0 := fun t => by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log (div_pos (hpos t) (hpos 0))]
  refine ⟨fun t => dil (Real.log (φ t / φ 0) / 2), ?_, ?_, rfl,
    fun t _ => ⟨?_, φ t / φ 0 * φ' 0 / φ' t, ?_, ?_⟩⟩
  · exact continuous_dil.comp
      (((hcont.div_const _).log fun t => (div_pos (hpos t) (hpos 0)).ne').div_const _)
  · simp [div_self (hpos 0).ne', dil_zero]
  · apply UpperHalfPlane.ext
    have h0 : ((φ 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos 0).ne'
    rw [dil_smul_coe, hexp, hc, hc]
    push_cast
    field_simp
  · exact div_pos (mul_pos (div_pos (hpos t) (hpos 0)) (hφ' 0)) (hφ' t)
  · have h1 : HasDerivAt (fun s => ((dil (Real.log (φ t / φ 0) / 2) • c s : ℍ) : ℂ))
        (((φ t / φ 0 : ℝ) : ℂ) * ((φ' 0 : ℂ) * Complex.I)) 0 := by
      have e : (fun s => ((dil (Real.log (φ t / φ 0) / 2) • c s : ℍ) : ℂ)) =
          fun s => ((φ t / φ 0 : ℝ) : ℂ) * ((φ s : ℂ) * Complex.I) := by
        funext s
        rw [dil_smul_coe, hexp, hc]
      rw [e]
      exact (((hφ 0).ofReal_comp).mul_const Complex.I).const_mul _
    have h2 : HasDerivAt (fun s => (c s : ℂ)) ((φ' t : ℂ) * Complex.I) t := by
      rw [funext hc]
      exact ((hφ t).ofReal_comp).mul_const Complex.I
    have h' : ((φ' t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hφ' t).ne'
    rw [h1.deriv, h2.deriv]
    push_cast
    field_simp

/-- For `ℓ > 0`, the canonical lift of the holonomy of the developed annulus along its core
loop is the diagonal matrix with entries `exp (ℓ / 2)` and `exp (-ℓ / 2)`, whatever the
parameter `β`: the lift of the loop is developed onto the imaginary axis, the axis of the
dilation `z ↦ exp ℓ * z`, which it follows upwards. -/
theorem isHolonomyLift_annulusLoop {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    IsHolonomyLift annulusProj (annulusDev ℓ β) annulusLoop (dil (ℓ / 2)) := by
  have hσ : 1 < Real.exp (ℓ / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hb : 0 < Real.exp (β / 2) := Real.exp_pos _
  have hw : 0 < (Real.exp (ℓ / 2) ^ 2 - 1) * (1 + Real.exp (β / 2) ^ 2) *
      (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2) /
        (2 * Real.exp (β / 2) ^ 2 * Real.exp (ℓ / 2) ^ 2) := by
    have h1 : 0 < Real.exp (ℓ / 2) ^ 2 - 1 := by nlinarith
    positivity
  have hρ := hasDerivAt_annulusRatio ℓ β
  generalize (Real.exp (ℓ / 2) ^ 2 - 1) * (1 + Real.exp (β / 2) ^ 2) *
      (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2) /
        (2 * Real.exp (β / 2) ^ 2 * Real.exp (ℓ / 2) ^ 2) = w at hw hρ
  have hC := annulusCoeff_snd_annulusLift_pos ℓ β
  have hCc : Continuous fun t => annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) :=
    (continuous_annulusCoeff ℓ β _).comp continuous_annulusLift
  have hρc : Continuous (annulusRatio ℓ β) :=
    continuous_iff_continuousAt.2 fun t => (hρ t).continuousAt
  -- the height of the developed loop and its derivative
  obtain ⟨φ, hφe⟩ : ∃ φ : ℝ → ℝ, φ = fun t => Real.sqrt (annulusRatio ℓ β t) := ⟨_, rfl⟩
  obtain ⟨φ', hφ'e⟩ : ∃ φ' : ℝ → ℝ, φ' = fun t =>
      w / annulusCoeff ℓ β (fun v => v.2 ^ 2) (annulusLift t) ^ 2 /
        (2 * Real.sqrt (annulusRatio ℓ β t)) := ⟨_, rfl⟩
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t => by
    rw [hφe, hφ'e]
    exact (hρ t).sqrt (annulusRatio_pos ℓ β t).ne'
  have hφ'pos : ∀ t, 0 < φ' t := fun t => by
    rw [hφ'e]
    exact div_pos (div_pos hw (pow_pos (hC t) 2))
      (mul_pos two_pos (Real.sqrt_pos.2 (annulusRatio_pos ℓ β t)))
  have hφ'c : Continuous φ' := by
    rw [hφ'e]
    exact (continuous_const.div (hCc.pow 2) fun t => (pow_pos (hC t) 2).ne').div
      (continuous_const.mul hρc.sqrt)
      fun t => (mul_pos two_pos (Real.sqrt_pos.2 (annulusRatio_pos ℓ β t))).ne'
  have hc : ∀ t, (annulusDev ℓ β (annulusLift t) : ℂ) = (φ t : ℂ) * Complex.I := fun t => by
    rw [hφe]
    exact annulusDev_annulusLift hℓ β t
  have hd : ∀ t, HasDerivAt (fun s => (annulusDev ℓ β (annulusLift s) : ℂ))
      ((φ' t : ℂ) * Complex.I) t := fun t => by
    rw [funext hc]
    exact ((hφ t).ofReal_comp).mul_const Complex.I
  have hM : dil (ℓ / 2) = dil (Real.log (φ 1 / φ 0) / 2) := by
    have e : φ 1 / φ 0 = Real.exp ℓ := by
      rw [hφe]
      change Real.sqrt (annulusRatio ℓ β 1) / Real.sqrt (annulusRatio ℓ β 0) = Real.exp ℓ
      rw [annulusRatio_zero, annulusRatio_one, Real.sqrt_sq (by positivity),
        Real.sqrt_sq hb.le, mul_div_assoc, div_self hb.ne', mul_one, sq, ← Real.exp_add,
        add_halves]
    rw [e, Real.log_exp]
  refine ⟨isDevelopment_annulusDev hℓ β, periodic_annulusLoop, annulusLift,
    continuous_annulusLift, annulusProj_annulusLift, ?_, fun t => ?_, ?_⟩
  · rw [funext hc]
    have hφ1 : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.2
      ⟨fun t => (hφ t).differentiableAt, by
        rw [show deriv φ = φ' from funext fun t => (hφ t).deriv]
        exact hφ'c⟩
    exact (Complex.ofRealCLM.contDiff.comp hφ1).mul contDiff_const
  · rw [(hd t).deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hφ'pos t).ne') Complex.I_ne_zero
  · rw [hM]
    exact isTangentLift_of_axis hc hφ hφ'pos

/-! ### Evaluation at the shear coordinates of the annulus -/

/-- The value of a monomial in the generators of the two interior edges of the annulus, at the
numbers `a ^ 2` and `b ^ 2` on these edges and `1` on the two boundary edges. -/
theorem shearEval_annulus_monomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m n : ℤ) :
    shearEval 1 annulusTriangulation.side ![a ^ 2, b ^ 2, 1, 1]
        (Skein.ChekhovFock.monomial 1 _ ![m, n, 0, 0]) = (a : ℂ) ^ m * (b : ℂ) ^ n := by
  rw [Skein.ChekhovFock.monomial_eq_e]
  unfold shearEval
  rw [← Skein.QuantumTorus.basis_apply, Module.Basis.constr_basis, Fin.prod_univ_four]
  simp [Real.sqrt_sq ha, Real.sqrt_sq hb]

end Teichmuller
