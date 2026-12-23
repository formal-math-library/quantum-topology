/-
The fold: the zeros of a one-parameter family of plane maps near a nondegenerate singular zero.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve

/-!
# The fold

Along a generic isotopy of a link the double points of the projection are born and die in pairs
at the times when two branches of the projection become tangent, and singly at the times when
the projection has a cusp.  Both events are instances of one local statement about a map
`Φ (u, a, b)` into a plane, read as a family of maps of `(a, b)` depending on the time `u`:
near a zero at which the derivative in `(a, b)` is singular, and which is nondegenerate, the
family has no zero on one side of the critical time and exactly two on the other side.

For two branches `p (u, ·)` and `q (u, ·)` one takes `Φ (u, a, b) = p (u, a) - q (u, b)`; for a
cusp of one branch `Φ` is a divided difference.

The plane is any real normed space `E` of dimension two, with an alternating continuous bilinear
form `ω` in the role of the determinant.

## Main definitions

* `Reidemeister.Smooth.foldDet`: the area spanned by the partial derivatives of `Φ` in `b` and
  in `a`, which vanishes where the derivative in `(a, b)` is singular.

## Main results

* `Reidemeister.Smooth.exists_fold_scalar`: the fold in one variable.
* `Reidemeister.Smooth.exists_zero_curve`: the zero set of `Φ` is the graph of a curve
  `b ↦ (U b, A b)`.
* `Reidemeister.Smooth.exists_fold`: the fold.
-/

open Set Filter Topology

namespace Reidemeister.Smooth

/-- A function on an interval round `b₀` that decreases strictly before `b₀` and increases
strictly after it takes every value slightly above its minimum exactly twice, once on each side
of `b₀`, and no value below its minimum. -/
theorem exists_two_solutions_of_strict_min {U U' : ℝ → ℝ} {b₀ ρ : ℝ} (hρ : 0 < ρ)
    (hU : ∀ b, |b - b₀| ≤ ρ → HasDerivAt U (U' b) b)
    (hneg : ∀ b, b₀ - ρ ≤ b → b < b₀ → U' b < 0)
    (hpos : ∀ b, b₀ < b → b ≤ b₀ + ρ → 0 < U' b) :
    ∃ δ > 0, ∀ u, u < U b₀ + δ →
      (u < U b₀ → ∀ b, |b - b₀| ≤ ρ → U b ≠ u) ∧
      (∀ b, |b - b₀| ≤ ρ → U b = U b₀ → b = b₀) ∧
      (U b₀ < u → ∃ b₁ b₂, b₀ - ρ < b₁ ∧ b₁ < b₀ ∧ b₀ < b₂ ∧ b₂ < b₀ + ρ ∧ U b₁ = u ∧
        U b₂ = u ∧ ∀ b, |b - b₀| ≤ ρ → U b = u → b = b₁ ∨ b = b₂) := by
  have hcont : ∀ b, |b - b₀| ≤ ρ → ContinuousAt U b := fun b hb => (hU b hb).continuousAt
  have hanti : StrictAntiOn U (Icc (b₀ - ρ) b₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · intro b hb
      exact (hcont b (by rw [abs_le]; constructor <;> linarith [hb.1, hb.2])).continuousWithinAt
    · intro b hb
      rw [interior_Icc] at hb
      rw [(hU b (by rw [abs_le]; constructor <;> linarith [hb.1, hb.2])).deriv]
      exact hneg b hb.1.le hb.2
  have hmono : StrictMonoOn U (Icc b₀ (b₀ + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro b hb
      exact (hcont b (by rw [abs_le]; constructor <;> linarith [hb.1, hb.2])).continuousWithinAt
    · intro b hb
      rw [interior_Icc] at hb
      rw [(hU b (by rw [abs_le]; constructor <;> linarith [hb.1, hb.2])).deriv]
      exact hpos b hb.1 hb.2.le
  have hl : U b₀ < U (b₀ - ρ) :=
    hanti ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  have hr : U b₀ < U (b₀ + ρ) :=
    hmono ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  have hge : ∀ b, |b - b₀| ≤ ρ → b ≠ b₀ → U b₀ < U b := by
    intro b hb hne
    rw [abs_le] at hb
    rcases lt_or_gt_of_ne hne with h | h
    · exact hanti ⟨by linarith, h.le⟩ ⟨by linarith, le_refl _⟩ h
    · exact hmono ⟨le_refl _, by linarith⟩ ⟨h.le, by linarith⟩ h
  refine ⟨min (U (b₀ - ρ) - U b₀) (U (b₀ + ρ) - U b₀), lt_min (by linarith) (by linarith), ?_⟩
  intro u hu
  have hu1 : u < U (b₀ - ρ) := by
    have := min_le_left (U (b₀ - ρ) - U b₀) (U (b₀ + ρ) - U b₀)
    linarith
  have hu2 : u < U (b₀ + ρ) := by
    have := min_le_right (U (b₀ - ρ) - U b₀) (U (b₀ + ρ) - U b₀)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hlt b hb hbu
    by_cases hne : b = b₀
    · rw [hne] at hbu; linarith
    · have := hge b hb hne
      linarith
  · intro b hb hbu
    by_contra hne
    have := hge b hb hne
    linarith
  · intro hlt
    have hc1 : ContinuousOn U (Icc (b₀ - ρ) b₀) := fun b hb =>
      (hcont b (by rw [abs_le]; constructor <;> linarith [hb.1, hb.2])).continuousWithinAt
    have hc2 : ContinuousOn U (Icc b₀ (b₀ + ρ)) := fun b hb =>
      (hcont b (by rw [abs_le]; constructor <;> linarith [hb.1, hb.2])).continuousWithinAt
    obtain ⟨b₁, hb₁, hb₁u⟩ :=
      intermediate_value_Icc' (by linarith : b₀ - ρ ≤ b₀) hc1 ⟨hlt.le, hu1.le⟩
    obtain ⟨b₂, hb₂, hb₂u⟩ :=
      intermediate_value_Icc (by linarith : b₀ ≤ b₀ + ρ) hc2 ⟨hlt.le, hu2.le⟩
    have h1a : b₀ - ρ < b₁ := by
      rcases eq_or_lt_of_le hb₁.1 with h | h
      · rw [← h] at hb₁u; linarith
      · exact h
    have h1b : b₁ < b₀ := by
      rcases eq_or_lt_of_le hb₁.2 with h | h
      · rw [h] at hb₁u; linarith
      · exact h
    have h2a : b₀ < b₂ := by
      rcases eq_or_lt_of_le hb₂.1 with h | h
      · rw [← h] at hb₂u; linarith
      · exact h
    have h2b : b₂ < b₀ + ρ := by
      rcases eq_or_lt_of_le hb₂.2 with h | h
      · rw [h] at hb₂u; linarith
      · exact h
    refine ⟨b₁, b₂, h1a, h1b, h2a, h2b, hb₁u, hb₂u, ?_⟩
    intro b hb hbu
    rw [abs_le] at hb
    rcases le_total b b₀ with h | h
    · left
      exact hanti.injOn ⟨by linarith, h⟩ hb₁ (by rw [hbu, hb₁u])
    · right
      exact hmono.injOn ⟨h, by linarith⟩ hb₂ (by rw [hbu, hb₂u])

/-- **The fold in one variable.**  Let `U` be differentiable near `b₀` with a derivative of the
form `D / N`, where `N` is continuous and nonzero at `b₀` and `D` vanishes at `b₀` with a nonzero
derivative `d` there.  Then `U` has a strict extremum at `b₀`: on every small interval round `b₀`
and for every `u` close to `U b₀`, the equation `U b = u` has no solution if `u` lies on the wrong
side of `U b₀`, only the solution `b₀` if `u = U b₀`, and exactly two solutions otherwise, one on
each side of `b₀`, at which `D` has opposite signs.  The side is given by the sign of
`N b₀ * d`. -/
theorem exists_fold_scalar {U U' N D : ℝ → ℝ} {b₀ r d : ℝ} (hr : 0 < r)
    (hU : ∀ b, |b - b₀| < r → HasDerivAt U (U' b) b)
    (hND : ∀ b, |b - b₀| < r → N b * U' b = D b)
    (hN : ContinuousAt N b₀) (hN0 : N b₀ ≠ 0) (hD0 : D b₀ = 0) (hD : HasDerivAt D d b₀)
    (hd : d ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ δ, 0 < ρ ∧ ρ ≤ ε ∧ ρ < r ∧ 0 < δ ∧ ∀ u, |u - U b₀| < δ →
      (N b₀ * d * (u - U b₀) < 0 → ∀ b, |b - b₀| ≤ ρ → U b ≠ u) ∧
      (∀ b, |b - b₀| ≤ ρ → U b = U b₀ → b = b₀) ∧
      (0 < N b₀ * d * (u - U b₀) → ∃ b₁ b₂, b₀ - ρ < b₁ ∧ b₁ < b₀ ∧ b₀ < b₂ ∧ b₂ < b₀ + ρ ∧
        U b₁ = u ∧ U b₂ = u ∧ D b₁ * d < 0 ∧ 0 < D b₂ * d ∧
        ∀ b, |b - b₀| ≤ ρ → U b = u → b = b₁ ∨ b = b₂) := by
  -- `D` has the sign of `d * (b - b₀)` near `b₀`
  obtain ⟨ρ₁, hρ₁, hD1⟩ : ∃ ρ₁ > 0, ∀ b, |b - b₀| < ρ₁ →
      |D b - d * (b - b₀)| ≤ |d| / 2 * |b - b₀| := by
    have h1 := (hasDerivAt_iff_isLittleO.1 hD).bound (show (0 : ℝ) < |d| / 2 by positivity)
    obtain ⟨ρ₁, hρ₁, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ρ₁, hρ₁, fun b hb => ?_⟩
    have h3 := h2 (show dist b b₀ < ρ₁ by rwa [Real.dist_eq])
    simp only [hD0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h3
    rwa [mul_comm d] 
  obtain ⟨ρ₂, hρ₂, hN2⟩ : ∃ ρ₂ > 0, ∀ b, |b - b₀| < ρ₂ → 0 < N b * N b₀ := by
    have h1 : ∀ᶠ b in 𝓝 b₀, 0 < N b * N b₀ := by
      have : ContinuousAt (fun b => N b * N b₀) b₀ := hN.mul continuousAt_const
      exact this.eventually (lt_mem_nhds (mul_self_pos.2 hN0))
    obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ρ₂, hρ₂, fun b hb => h2 (by rwa [Real.dist_eq])⟩
  set ρ := min (min ε (r / 2)) (min (ρ₁ / 2) (ρ₂ / 2)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hρr : ρ < r := by
    have : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hρ1 : ρ < ρ₁ := by
    have : ρ ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρ2 : ρ < ρ₂ := by
    have : ρ ≤ ρ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- the sign of `D`
  have hK : ∀ b, |b - b₀| ≤ ρ → b ≠ b₀ → 0 < D b * d * (b - b₀) := by
    intro b hb hne
    have h1 := hD1 b (lt_of_le_of_lt hb hρ1)
    have h2 : 0 < |b - b₀| := abs_pos.2 (sub_ne_zero.2 hne)
    have h3 : |(D b - d * (b - b₀)) * (d * (b - b₀))| ≤ |d| / 2 * |b - b₀| * (|d| * |b - b₀|) := by
      rw [abs_mul, abs_mul d]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : |d| / 2 * |b - b₀| * (|d| * |b - b₀|) = d ^ 2 * (b - b₀) ^ 2 / 2 := by
      rw [← sq_abs d, ← sq_abs (b - b₀)]; ring
    have h5 : 0 < d ^ 2 * (b - b₀) ^ 2 := by
      have := sq_pos_of_pos (abs_pos.2 hd)
      have := sq_pos_of_pos h2
      rw [← sq_abs d, ← sq_abs (b - b₀)]
      positivity
    have h6 := (abs_le.1 h3).1
    nlinarith
  -- the sign of `U'`
  have hS : ∀ b, |b - b₀| ≤ ρ → b ≠ b₀ → 0 < U' b * (b - b₀) * (N b₀ * d) := by
    intro b hb hne
    have h1 := hK b hb hne
    have h2 := hN2 b (lt_of_le_of_lt hb hρ2)
    have h3 := hND b (lt_of_le_of_lt hb hρr)
    have h4 : U' b * (b - b₀) * (N b₀ * d) * (N b * N b₀) = D b * d * (b - b₀) * N b₀ ^ 2 := by
      rw [← h3]; ring
    have h5 : 0 < D b * d * (b - b₀) * N b₀ ^ 2 := by
      have := sq_pos_of_pos (abs_pos.2 hN0)
      rw [sq_abs] at this
      positivity
    rw [← h4] at h5
    exact (pos_iff_pos_of_mul_pos h5).2 h2
  have hUρ : ∀ b, |b - b₀| ≤ ρ → HasDerivAt U (U' b) b := fun b hb =>
    hU b (lt_of_le_of_lt hb hρr)
  have aux1 : ∀ x y s : ℝ, 0 < x * y * s → 0 < y * s → 0 < x := fun x y s h1 h2 =>
    (pos_iff_pos_of_mul_pos (by rwa [mul_assoc] at h1)).2 h2
  have aux2 : ∀ x y s : ℝ, 0 < x * y * s → y * s < 0 → x < 0 := by
    intro x y s h1 h2
    by_contra h
    rw [not_lt] at h
    have := mul_nonpos_of_nonneg_of_nonpos h h2.le
    rw [mul_assoc] at h1
    linarith
  rcases lt_or_gt_of_ne (mul_ne_zero hN0 hd) with hs | hs
  · -- a strict maximum: pass to `-U`
    have hneg : ∀ b, b₀ - ρ ≤ b → b < b₀ → -U' b < 0 := by
      intro b hb1 hb2
      have := aux1 _ _ _ (hS b (by rw [abs_le]; constructor <;> linarith) hb2.ne)
        (mul_pos_of_neg_of_neg (by linarith) hs)
      linarith
    have hpos : ∀ b, b₀ < b → b ≤ b₀ + ρ → 0 < -U' b := by
      intro b hb1 hb2
      have := aux2 _ _ _ (hS b (by rw [abs_le]; constructor <;> linarith) hb1.ne')
        (mul_neg_of_pos_of_neg (by linarith) hs)
      linarith
    obtain ⟨δ, hδ, H⟩ := exists_two_solutions_of_strict_min (U := fun b => -U b)
      (U' := fun b => -U' b) hρ (fun b hb => (hUρ b hb).neg) hneg hpos
    refine ⟨ρ, δ, hρ, hρε, hρr, hδ, fun u hu => ?_⟩
    obtain ⟨H1, H2, H3⟩ := H (-u) (by rw [abs_lt] at hu; linarith)
    refine ⟨fun hlt b hb hbu => H1 ?_ b hb (by simp [hbu]), fun b hb hbu => H2 b hb (by simp [hbu]),
      fun hlt => ?_⟩
    · have := pos_of_mul_neg_right hlt hs.le
      linarith
    · have h0 : u - U b₀ < 0 := neg_of_mul_pos_right hlt hs.le
      obtain ⟨b₁, b₂, h1, h2, h3, h4, h5, h6, h7⟩ := H3 (by linarith)
      refine ⟨b₁, b₂, h1, h2, h3, h4, by linarith, by linarith, ?_, ?_, fun b hb hbu =>
        h7 b hb (by simp [hbu])⟩
      · have := hK b₁ (by rw [abs_le]; constructor <;> linarith) h2.ne
        exact neg_of_mul_pos_left this (by linarith)
      · have := hK b₂ (by rw [abs_le]; constructor <;> linarith) h3.ne'
        exact pos_of_mul_pos_left this (by linarith)
  · -- a strict minimum
    have hneg : ∀ b, b₀ - ρ ≤ b → b < b₀ → U' b < 0 := by
      intro b hb1 hb2
      exact aux2 _ _ _ (hS b (by rw [abs_le]; constructor <;> linarith) hb2.ne)
        (mul_neg_of_neg_of_pos (by linarith) hs)
    have hpos : ∀ b, b₀ < b → b ≤ b₀ + ρ → 0 < U' b := by
      intro b hb1 hb2
      exact aux1 _ _ _ (hS b (by rw [abs_le]; constructor <;> linarith) hb1.ne')
        (mul_pos (by linarith) hs)
    obtain ⟨δ, hδ, H⟩ := exists_two_solutions_of_strict_min hρ hUρ hneg hpos
    refine ⟨ρ, δ, hρ, hρε, hρr, hδ, fun u hu => ?_⟩
    obtain ⟨H1, H2, H3⟩ := H u (by rw [abs_lt] at hu; linarith)
    refine ⟨fun hlt b hb hbu => H1 ?_ b hb hbu, H2, fun hlt => ?_⟩
    · have := neg_of_mul_neg_right hlt hs.le
      linarith
    · have h0 : 0 < u - U b₀ := pos_of_mul_pos_right hlt hs.le
      obtain ⟨b₁, b₂, h1, h2, h3, h4, h5, h6, h7⟩ := H3 (by linarith)
      refine ⟨b₁, b₂, h1, h2, h3, h4, h5, h6, ?_, ?_, h7⟩
      · have := hK b₁ (by rw [abs_le]; constructor <;> linarith) h2.ne
        exact neg_of_mul_pos_left this (by linarith)
      · have := hK b₂ (by rw [abs_le]; constructor <;> linarith) h3.ne'
        exact pos_of_mul_pos_left this (by linarith)

/-- A continuous linear map on `ℝ³` is determined by its values on the three basis vectors. -/
theorem clm_apply_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ × ℝ × ℝ →L[ℝ] E) (x y w : ℝ) :
    T (x, y, w) = x • T (1, 0, 0) + y • T (0, 1, 0) + w • T (0, 0, 1) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The singularity determinant of a map `Φ (u, a, b)` into a plane with area form `ω`: the area
spanned by its partial derivatives in `b` and in `a`.  It vanishes exactly where the derivative
of `Φ (u, ·, ·)` is singular. -/
noncomputable def foldDet (ω : E →L[ℝ] E →L[ℝ] ℝ) (Φ : ℝ × ℝ × ℝ → E) (z : ℝ × ℝ × ℝ) : ℝ :=
  ω (fderiv ℝ Φ z (0, 0, 1)) (fderiv ℝ Φ z (0, 1, 0))

/-- The value of a continuous bilinear form on two vector fields of class `Cⁿ` is of class
`Cⁿ`. -/
theorem contDiff_areaForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞}
    (ω : E →L[ℝ] E →L[ℝ] ℝ) {f g : V → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => ω (f x) (g x) :=
  (ω.contDiff.comp hf).clm_apply hg

/-- The singularity determinant of a map of class `C²` is of class `C¹`. -/
theorem contDiff_foldDet (ω : E →L[ℝ] E →L[ℝ] ℝ) {Φ : ℝ × ℝ × ℝ → E} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 1 (foldDet ω Φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  exact contDiff_areaForm ω (h1.clm_apply contDiff_const) (h1.clm_apply contDiff_const)

/-- The zero set of a map `Φ (u, a, b)` of class `C²` into a plane near a zero `(e, a₀, b₀)` at
which the partial derivatives in `u` and `a` are independent is the graph of a curve
`b ↦ (U b, A b)`. -/
theorem exists_zero_curve {ω : E →L[ℝ] E →L[ℝ] ℝ} (hE : Module.finrank ℝ E = 2)
    (hω : ∀ x, ω x x = 0) {Φ : ℝ × ℝ × ℝ → E} (hΦ : ContDiff ℝ 2 Φ)
    {e a₀ b₀ : ℝ} (h0 : Φ (e, a₀, b₀) = 0)
    (hN : ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0)) (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0)) ≠ 0) :
    ∃ U A U' A' : ℝ → ℝ, ∃ η > 0, U b₀ = e ∧ A b₀ = a₀ ∧
      (∀ b, |b - b₀| < η → HasDerivAt U (U' b) b ∧ HasDerivAt A (A' b) b ∧
        fderiv ℝ Φ (U b, A b, b) (U' b, A' b, 1) = 0) ∧
      ContinuousAt A' b₀ ∧
      ∀ u a b, |u - e| < η → |a - a₀| < η → |b - b₀| < η →
        (Φ (u, a, b) = 0 ↔ U b = u ∧ A b = a) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- the same map with the variables in the order `(b, (u, a))`
  set L : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) with hL
  have hLapp : ∀ w : ℝ × (ℝ × ℝ), L w = (w.2.1, w.2.2, w.1) := fun w => rfl
  set f : ℝ × (ℝ × ℝ) → E := fun w => Φ (L w) with hf
  have hfc : ContDiff ℝ 2 f := hΦ.comp L.contDiff
  have hfw₀ : f (b₀, (e, a₀)) = 0 := h0
  have hfd : ∀ w : ℝ × (ℝ × ℝ), fderiv ℝ f w = (fderiv ℝ Φ (L w)).comp L := by
    intro w
    exact ((hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp w
      L.hasFDerivAt).fderiv
  have hinv : (fderiv ℝ f (b₀, (e, a₀)) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    refine isInvertible_of_injective _ ?_ (by simp [hE])
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hfd] at hv
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inr_apply, hLapp] at hv
    rw [clm_apply_triple] at hv
    simp only [zero_smul, add_zero] at hv
    have h1 := congrArg (ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0))) hv
    have h2 := congrArg (fun x => ω x (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0))) hv
    simp only [map_add, map_smul, smul_eq_mul, hω, map_zero, mul_zero, add_zero, zero_add,
      add_apply, smul_apply,
      zero_apply] at h1 h2
    have h3 : v.1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h hN
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hN
    exact Prod.ext h3 h4
  have hcd : ContDiffAt ℝ 2 f (b₀, (e, a₀)) := hfc.contDiffAt
  set ψ : ℝ → ℝ × ℝ := hcd.implicitFunction (by norm_num) hinv with hψ
  have hψ0 : ψ b₀ = (e, a₀) := hcd.implicitFunction_apply_self (by norm_num) hinv
  have hψz : ∀ᶠ b in 𝓝 b₀, f (b, ψ b) = 0 := by
    have := hcd.eventually_apply_implicitFunction (by norm_num) hinv
    simpa [hfw₀] using this
  have hψiff : ∀ᶠ v in 𝓝 ((b₀, (e, a₀)) : ℝ × (ℝ × ℝ)), f v = 0 ↔ ψ v.1 = v.2 := by
    have := hcd.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv
    simpa [hfw₀] using this
  have hψc : ContDiffAt ℝ 2 ψ b₀ := hcd.contDiffAt_implicitFunction (by norm_num) hinv
  have hψc' : ∀ᶠ b in 𝓝 b₀, ContDiffAt ℝ 2 ψ b := hψc.eventually (by norm_num)
  obtain ⟨η₁, hη₁, H1⟩ := Metric.eventually_nhds_iff.1 (hψz.and hψc')
  obtain ⟨η₂, hη₂, H2⟩ := Metric.eventually_nhds_iff.1 hψiff
  refine ⟨fun b => (ψ b).1, fun b => (ψ b).2, fun b => (deriv ψ b).1, fun b => (deriv ψ b).2,
    min η₁ η₂, lt_min hη₁ hη₂, by simp [hψ0], by simp [hψ0], ?_, ?_, ?_⟩
  · intro b hb
    have hb1 : dist b b₀ < η₁ := by
      rw [Real.dist_eq]; exact lt_of_lt_of_le hb (min_le_left _ _)
    have hd : HasDerivAt ψ (deriv ψ b) b :=
      ((H1 hb1).2.differentiableAt (by norm_num)).hasDerivAt
    refine ⟨hd.fst, hd.snd, ?_⟩
    -- differentiate the identity `Φ (U b, A b, b) = 0`
    have hγ : HasDerivAt (fun b => ((ψ b).1, (ψ b).2, b))
        ((deriv ψ b).1, (deriv ψ b).2, (1 : ℝ)) b :=
      hd.fst.prodMk (hd.snd.prodMk (hasDerivAt_id b))
    have hcomp := ((hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
      (x := ((ψ b).1, (ψ b).2, b))).comp_hasDerivAt b hγ
    have hzero : (Φ ∘ fun b => ((ψ b).1, (ψ b).2, b)) =ᶠ[𝓝 b] fun _ => 0 := by
      have hopen : ∀ᶠ b' in 𝓝 b, dist b' b₀ < η₁ := (Metric.isOpen_ball.mem_nhds hb1)
      filter_upwards [hopen] with b' hb'
      exact (H1 hb').1
    exact (hcomp.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const b 0)
  · have h1 : ContinuousAt (fun b => fderiv ℝ ψ b 1) b₀ :=
      (hψc.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact continuous_snd.continuousAt.comp h1
  · intro u a b hu ha hb
    have hmem : dist ((b, (u, a)) : ℝ × (ℝ × ℝ)) (b₀, (e, a₀)) < η₂ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (lt_of_lt_of_le hb (min_le_right _ _))
        (max_lt (lt_of_lt_of_le hu (min_le_right _ _)) (lt_of_lt_of_le ha (min_le_right _ _)))
    have := H2 hmem
    simp only [hf, hLapp] at this
    rw [this]
    constructor
    · intro h; exact ⟨by simp [h], by simp [h]⟩
    · intro h; exact Prod.ext h.1 h.2

/-- **The fold.**  Let `Φ (u, a, b)` be a map of class `C²` into a plane with area form `ω`,
thought of as a family, depending on the time `u`, of maps of the variables `(a, b)`.  Let
`(e, a₀, b₀)` be a zero of `Φ` at which the derivative in `(a, b)` is singular, with kernel
spanned by `(κ, 1)`, and assume that the zero is nondegenerate: the partial derivatives in `a` and
in `u` are independent, and the singularity determinant `foldDet ω Φ` has a nonzero derivative
along `(0, κ, 1)`.  Then in every small box round `(a₀, b₀)` and for every time `u` close to `e`,
the map `Φ (u, ·, ·)` has no zero if `u` lies on one side of `e`, and exactly two zeros if `u`
lies on the other side, one with `b < b₀` and one with `b > b₀`, at which the singularity
determinant has opposite signs; at the time `e` the only zero is `(a₀, b₀)`.  The side is given by
the sign of the product of the two nondegeneracy determinants. -/
theorem exists_fold {ω : E →L[ℝ] E →L[ℝ] ℝ} (hE : Module.finrank ℝ E = 2)
    (hω : ∀ x, ω x x = 0) {Φ : ℝ × ℝ × ℝ → E} (hΦ : ContDiff ℝ 2 Φ)
    {e a₀ b₀ κ : ℝ} (h0 : Φ (e, a₀, b₀) = 0) (hκ : fderiv ℝ Φ (e, a₀, b₀) (0, κ, 1) = 0)
    (hN : ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0)) (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0)) ≠ 0)
    (hd : fderiv ℝ (foldDet ω Φ) (e, a₀, b₀) (0, κ, 1) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρa ρb δ, 0 < ρa ∧ ρa ≤ ε ∧ 0 < ρb ∧ ρb ≤ ε ∧ 0 < δ ∧ δ ≤ ε ∧
      (∀ a b, |a - a₀| ≤ ρa → |b - b₀| ≤ ρb → Φ (e, a, b) = 0 → a = a₀ ∧ b = b₀) ∧
      ∀ u, |u - e| < δ →
        (ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0)) (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0)) *
            fderiv ℝ (foldDet ω Φ) (e, a₀, b₀) (0, κ, 1) * (u - e) < 0 →
          ∀ a b, |a - a₀| ≤ ρa → |b - b₀| ≤ ρb → Φ (u, a, b) ≠ 0) ∧
        (0 < ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0)) (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0)) *
            fderiv ℝ (foldDet ω Φ) (e, a₀, b₀) (0, κ, 1) * (u - e) →
          ∃ a₁ b₁ a₂ b₂, |a₁ - a₀| < ρa ∧ |a₂ - a₀| < ρa ∧ b₀ - ρb < b₁ ∧ b₁ < b₀ ∧ b₀ < b₂ ∧
            b₂ < b₀ + ρb ∧ Φ (u, a₁, b₁) = 0 ∧ Φ (u, a₂, b₂) = 0 ∧
            foldDet ω Φ (u, a₁, b₁) * fderiv ℝ (foldDet ω Φ) (e, a₀, b₀) (0, κ, 1) < 0 ∧
            0 < foldDet ω Φ (u, a₂, b₂) * fderiv ℝ (foldDet ω Φ) (e, a₀, b₀) (0, κ, 1) ∧
            (κ ≠ 0 → 0 < κ * (a₂ - a₁)) ∧
            ∀ a b, |a - a₀| ≤ ρa → |b - b₀| ≤ ρb → Φ (u, a, b) = 0 →
              a = a₁ ∧ b = b₁ ∨ a = a₂ ∧ b = b₂) := by
  have hA : IsAreaForm ω := ⟨hE, hω, _, _, hN⟩
  obtain ⟨U, A, U', A', η, hη, hU0, hA0, hder, hA'c, hiff⟩ := exists_zero_curve hE hω hΦ h0 hN
  set d := fderiv ℝ (foldDet ω Φ) (e, a₀, b₀) (0, κ, 1) with hd_def
  set N : ℝ → ℝ := fun b =>
    ω (fderiv ℝ Φ (U b, A b, b) (0, 1, 0)) (fderiv ℝ Φ (U b, A b, b) (1, 0, 0)) with hNdef
  set D : ℝ → ℝ := fun b => foldDet ω Φ (U b, A b, b) with hDdef
  have hγ0 : (U b₀, A b₀, b₀) = (e, a₀, b₀) := by rw [hU0, hA0]
  have hb₀ : |b₀ - b₀| < η := by simpa using hη
  -- the identity `N * U' = D`
  have hND : ∀ b, |b - b₀| < η → N b * U' b = D b := by
    intro b hb
    have h1 := (hder b hb).2.2
    rw [clm_apply_triple] at h1
    have h2 := congrArg (ω (fderiv ℝ Φ (U b, A b, b) (0, 1, 0))) h1
    simp only [map_add, map_smul, smul_eq_mul, hω, map_zero, mul_zero, add_zero, one_mul] at h2
    simp only [hNdef, hDdef, foldDet]
    rw [hA.swap (fderiv ℝ Φ (U b, A b, b) (0, 0, 1))]
    linarith
  -- the derivative of the curve at `b₀`
  have hder0 : U' b₀ = 0 ∧ A' b₀ = κ := by
    have h1 := (hder b₀ hb₀).2.2
    rw [hγ0] at h1
    have h2 : fderiv ℝ Φ (e, a₀, b₀) (U' b₀, A' b₀ - κ, 0) = 0 := by
      have : ((U' b₀, A' b₀ - κ, 0) : ℝ × ℝ × ℝ) = (U' b₀, A' b₀, 1) - (0, κ, 1) := by simp
      rw [this, map_sub, h1, hκ, sub_zero]
    rw [clm_apply_triple] at h2
    simp only [zero_smul, add_zero] at h2
    have h3 := congrArg (ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0))) h2
    have h4 := congrArg (fun x => ω x (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0))) h2
    simp only [map_add, map_smul, smul_eq_mul, hω, map_zero, mul_zero, add_zero, zero_add,
      add_apply, smul_apply,
      zero_apply] at h3 h4
    constructor
    · rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h hN
    · rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact absurd h hN
  have hUd : HasDerivAt U (U' b₀) b₀ := (hder b₀ hb₀).1
  have hAd : HasDerivAt A (A' b₀) b₀ := (hder b₀ hb₀).2.1
  have hγd : HasDerivAt (fun b => (U b, A b, b)) ((0, κ, 1) : ℝ × ℝ × ℝ) b₀ := by
    have := hUd.prodMk (hAd.prodMk (hasDerivAt_id b₀))
    rwa [hder0.1, hder0.2] at this
  have hDd : HasDerivAt D d b₀ := by
    have h1 : HasFDerivAt (foldDet ω Φ) (fderiv ℝ (foldDet ω Φ) (U b₀, A b₀, b₀))
        (U b₀, A b₀, b₀) :=
      ((contDiff_foldDet ω hΦ).differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have h2 := h1.comp_hasDerivAt b₀ hγd
    rwa [hγ0] at h2
  have hNc : ContinuousAt N b₀ := by
    have h1 : Continuous fun z : ℝ × ℝ × ℝ =>
        ω (fderiv ℝ Φ z (0, 1, 0)) (fderiv ℝ Φ z (1, 0, 0)) := by
      have h2 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
      exact (contDiff_areaForm ω (h2.clm_apply contDiff_const)
        (h2.clm_apply contDiff_const)).continuous
    exact h1.continuousAt.comp (hγd.continuousAt)
  have hN0 : N b₀ ≠ 0 := by
    simp only [hNdef]
    rw [hγ0]
    exact hN
  have hD0 : D b₀ = 0 := by
    simp only [hDdef, foldDet]
    rw [hγ0]
    have h1 := hκ
    rw [clm_apply_triple] at h1
    simp only [zero_smul, zero_add, one_smul] at h1
    have h2 : fderiv ℝ Φ (e, a₀, b₀) (0, 0, 1) = -(κ • fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0)) :=
      eq_neg_of_add_eq_zero_right h1
    rw [h2, ← neg_smul, map_smul, smul_apply, hω, smul_zero]
  -- the size of the box
  set ρa := min ε (η / 2) with hρa_def
  have hρa : 0 < ρa := by positivity
  have hρaη : ρa < η := by
    have : ρa ≤ η / 2 := min_le_right _ _
    linarith
  obtain ⟨ρ', hρ', hA1⟩ : ∃ ρ' > 0, ∀ b, |b - b₀| < ρ' → |A b - a₀| < ρa := by
    have h1 : ∀ᶠ b in 𝓝 b₀, dist (A b) (A b₀) < ρa :=
      hAd.continuousAt.eventually (Metric.ball_mem_nhds _ hρa)
    obtain ⟨ρ', hρ', h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ρ', hρ', fun b hb => ?_⟩
    have := h2 (show dist b b₀ < ρ' by rwa [Real.dist_eq])
    rwa [Real.dist_eq, hA0] at this
  obtain ⟨ρ'', hρ'', hA2⟩ : ∃ ρ'' > 0, ∀ b, |b - b₀| < ρ'' → κ ≠ 0 → 0 < κ * A' b := by
    by_cases hκ0 : κ = 0
    · exact ⟨1, one_pos, fun b _ h => absurd hκ0 h⟩
    · have h1 : ∀ᶠ b in 𝓝 b₀, 0 < κ * A' b := by
        have h2 : ContinuousAt (fun b => κ * A' b) b₀ := continuousAt_const.mul hA'c
        refine h2.eventually (lt_mem_nhds ?_)
        show 0 < κ * A' b₀
        rw [hder0.2]
        exact mul_self_pos.2 hκ0
      obtain ⟨ρ'', hρ'', h2⟩ := Metric.eventually_nhds_iff.1 h1
      exact ⟨ρ'', hρ'', fun b hb _ => h2 (by rwa [Real.dist_eq])⟩
  obtain ⟨ρb, δ₁, hρb, hρbε, hρbη, hδ₁, H⟩ := exists_fold_scalar hη
    (fun b hb => (hder b hb).1) hND hNc hN0 hD0 hDd hd
    (show 0 < min ε (min (ρ' / 2) (ρ'' / 2)) by positivity)
  have hρb1 : ρb ≤ ε := hρbε.trans (min_le_left _ _)
  have hρb2 : ρb < ρ' := by
    have : ρb ≤ ρ' / 2 := hρbε.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hρb3 : ρb < ρ'' := by
    have : ρb ≤ ρ'' / 2 := hρbε.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hNb₀ : N b₀ = ω (fderiv ℝ Φ (e, a₀, b₀) (0, 1, 0))
      (fderiv ℝ Φ (e, a₀, b₀) (1, 0, 0)) := by
    simp only [hNdef]
    rw [hγ0]
  rw [hNb₀, hU0] at H
  refine ⟨ρa, ρb, min δ₁ (min (η / 2) ε), hρa, min_le_left _ _, hρb, hρb1, by positivity,
    (min_le_right _ _).trans (min_le_right _ _), ?_, ?_⟩
  · intro a b ha hb hz
    have h1 := (hiff e a b (by simpa using hη) (lt_of_le_of_lt ha hρaη)
      (lt_of_le_of_lt hb hρbη)).1 hz
    have h2 := (H e (by simpa using hδ₁)).2.1 b hb h1.1
    rw [h2, hA0] at h1
    exact ⟨h1.2.symm, h2⟩
  · intro u hu
    have hu1 : |u - e| < δ₁ := lt_of_lt_of_le hu (min_le_left _ _)
    have hu2 : |u - e| < η := by
      have : |u - e| < η / 2 := lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    obtain ⟨H1, -, H3⟩ := H u hu1
    refine ⟨fun hlt a b ha hb hz => ?_, fun hlt => ?_⟩
    · have h1 := (hiff u a b hu2 (lt_of_le_of_lt ha hρaη) (lt_of_le_of_lt hb hρbη)).1 hz
      exact H1 hlt b hb h1.1
    · obtain ⟨b₁, b₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H3 hlt
      have hb₁ : |b₁ - b₀| < ρb := by rw [abs_lt]; constructor <;> linarith
      have hb₂ : |b₂ - b₀| < ρb := by rw [abs_lt]; constructor <;> linarith
      have ha₁ : |A b₁ - a₀| < ρa := hA1 b₁ (hb₁.trans hρb2)
      have ha₂ : |A b₂ - a₀| < ρa := hA1 b₂ (hb₂.trans hρb2)
      refine ⟨A b₁, b₁, A b₂, b₂, ha₁, ha₂, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hiff u (A b₁) b₁ hu2 (ha₁.trans hρaη) (hb₁.trans hρbη)).2 ⟨h5, rfl⟩
      · exact (hiff u (A b₂) b₂ hu2 (ha₂.trans hρaη) (hb₂.trans hρbη)).2 ⟨h6, rfl⟩
      · have : D b₁ = foldDet ω Φ (u, A b₁, b₁) := by simp only [hDdef]; rw [h5]
        rwa [this] at h7
      · have : D b₂ = foldDet ω Φ (u, A b₂, b₂) := by simp only [hDdef]; rw [h6]
        rwa [this] at h8
      · intro hκ0
        have hmono : StrictMonoOn (fun b => κ * A b) (Icc (b₀ - ρb) (b₀ + ρb)) := by
          have hb' : ∀ b ∈ Icc (b₀ - ρb) (b₀ + ρb), |b - b₀| ≤ ρb := fun b hb => by
            rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
          · intro b hb
            exact (((hder b (lt_of_le_of_lt (hb' b hb) hρbη)).2.1.const_mul
              κ).continuousAt).continuousWithinAt
          · intro b hb
            have hb2 := hb' b (interior_subset hb)
            rw [((hder b (lt_of_le_of_lt hb2 hρbη)).2.1.const_mul κ).deriv]
            exact hA2 b (lt_of_le_of_lt hb2 hρb3) hκ0
        have := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (show b₁ < b₂ by linarith)
        simp only at this
        linarith
      · intro a b ha hb hz
        have h10 := (hiff u a b hu2 (lt_of_le_of_lt ha hρaη) (lt_of_le_of_lt hb hρbη)).1 hz
        rcases h9 b hb h10.1 with h | h
        · left; exact ⟨by rw [← h10.2, h], h⟩
        · right; exact ⟨by rw [← h10.2, h], h⟩

end Reidemeister.Smooth
