/-
Regular germs in the closed upper half-plane in polar coordinates.
-/
import Canon.Lemmas.MarkedSurface.AngularShear
import Canon.Lemmas.Analysis.RadialGerm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Polar coordinates of a regular germ

A smooth germ of a curve in the closed upper half-plane which leaves the origin with a non-zero
velocity is `τ ↦ polarPoint (ρ τ) (θ τ)` for smooth functions `ρ` and `θ`, up to the parameter
`0`, where `ρ` starts at `0` with a positive derivative: write the germ as `τ g τ` with `g`
smooth and without zero.

## Main results

* `MarkedSurface.exists_polar_germ`: the polar coordinates.
* `MarkedSurface.hasDerivWithinAt_polarPoint`: the velocity of a curve given in polar coordinates.
-/

noncomputable section

open Set Filter
open scoped Topology Real ContDiff

namespace MarkedSurface

/-- The angle is smooth away from the origin. -/
theorem contDiffAt_upperAngle {z : ℂ} (hz : z ∈ halfPlane) (h0 : z ≠ 0) :
    ContDiffAt ℝ ∞ upperAngle z := by
  have hslit : -Complex.I * z ∈ Complex.slitPlane := by
    rcases (show 0 ≤ z.im from hz).eq_or_lt with him | him
    · exact Complex.mem_slitPlane_iff.2 (Or.inr (by
        simpa using fun hre => h0 (Complex.ext hre him.symm)))
    · exact Complex.mem_slitPlane_iff.2 (Or.inl (by rwa [neg_I_mul_re]))
  have harg : ContDiffAt ℝ ∞ Complex.arg (-Complex.I * z) := by
    refine (Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log hslit).restrict_scalars ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (Complex.log_im w).symm)
  exact contDiffAt_const.add (harg.comp z (contDiff_const.mul contDiff_id).contDiffAt)

/-- A positive multiple has the same angle. -/
theorem upperAngle_smul {c : ℝ} (hc : 0 < c) (z : ℂ) : upperAngle (c • z) = upperAngle z := by
  rw [upperAngle, upperAngle, Complex.real_smul, mul_left_comm, Complex.arg_real_mul _ hc]

/-- The velocity of a curve given in polar coordinates. -/
theorem hasDerivWithinAt_polarPoint {ρ φ : ℝ → ℝ} {s : Set ℝ} {t a b : ℝ}
    (hρ : HasDerivWithinAt ρ a s t) (hφ : HasDerivWithinAt φ b s t) :
    HasDerivWithinAt (fun u => polarPoint (ρ u) (φ u))
      (((a : ℂ) + ρ t * b * Complex.I) * Complex.exp (φ t * Complex.I)) s t := by
  have h2 : HasDerivWithinAt (fun u => Complex.exp (φ u * Complex.I))
      (Complex.exp (φ t * Complex.I) * (b * Complex.I)) s t :=
    (hφ.ofReal_comp.mul_const Complex.I).cexp
  exact (hρ.ofReal_comp.mul h2).congr_deriv (by ring)

/-- A curve in polar coordinates whose radius grows is immersed. -/
theorem polarVelocity_ne_zero {a b r φ : ℝ} (ha : a ≠ 0) :
    ((a : ℂ) + r * b * Complex.I) * Complex.exp (φ * Complex.I) ≠ 0 := by
  refine mul_ne_zero (fun h => ha ?_) (Complex.exp_ne_zero _)
  simpa using congrArg Complex.re h

/-- Polar coordinates depend smoothly on their arguments. -/
theorem contDiff_polarPoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => polarPoint p.1 p.2 := by
  unfold polarPoint
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp

/-- **Polar coordinates of a regular germ.**  A smooth germ in the half-plane which leaves the
origin with a non-zero velocity and lies above the axis for positive parameters is given by a
smooth angle and a smooth radius which grows from `0` with positive derivative. -/
theorem exists_polar_germ {z : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε) (hz : ContDiffOn ℝ ∞ z (Icc 0 ε))
    (h0 : z 0 = 0) (hd : derivWithin z (Icc 0 ε) 0 ≠ 0)
    (him : ∀ τ ∈ Ioc 0 ε, 0 < (z τ).im) :
    ∃ ε' ∈ Ioc 0 ε, ∃ ρ θ : ℝ → ℝ, ContDiffOn ℝ ∞ ρ (Icc 0 ε') ∧
      ContDiffOn ℝ ∞ θ (Icc 0 ε') ∧ ρ 0 = 0 ∧
      (∀ τ ∈ Icc 0 ε', 0 < derivWithin ρ (Icc 0 ε') τ) ∧ StrictMonoOn ρ (Icc 0 ε') ∧
      (∀ τ ∈ Icc 0 ε', z τ = polarPoint (ρ τ) (θ τ)) ∧
      (∀ τ ∈ Icc 0 ε', θ τ ∈ Icc 0 π) ∧ ∀ τ ∈ Ioc 0 ε', θ τ ∈ Ioo 0 π := by
  obtain ⟨g, hg, hg0, hgz⟩ := _root_.exists_contDiffOn_smul_eq hε hz h0
  have hmem : ∀ τ ∈ Icc 0 ε, g τ ∈ halfPlane := by
    have hpos : ∀ τ ∈ Ioc 0 ε, 0 < (g τ).im := fun τ hτ => by
      have := him τ hτ
      rw [hgz τ (Ioc_subset_Icc_self hτ), Complex.smul_im, smul_eq_mul] at this
      exact pos_of_mul_pos_right this hτ.1.le
    intro τ hτ
    have hcl : τ ∈ closure (Ioc 0 ε) := by rwa [closure_Ioc hε.ne]
    refine closure_minimal (t := halfPlane) ?_ (isClosed_le continuous_const Complex.continuous_im)
      (((hg.continuousOn τ hτ).mono Ioc_subset_Icc_self).mem_closure_image hcl)
    rintro _ ⟨u, hu, rfl⟩
    exact (hpos u hu).le
  have hne : ∀ᶠ τ in 𝓝[Icc 0 ε] 0, g τ ≠ 0 :=
    (hg.continuousOn 0 (left_mem_Icc.2 hε.le)).eventually_ne (hg0 ▸ hd)
  obtain ⟨ε₁, hε₁, hne₁⟩ : ∃ ε₁ ∈ Ioc 0 ε, ∀ τ ∈ Icc 0 ε₁, g τ ≠ 0 := by
    obtain ⟨d, hd', hsub⟩ := Metric.mem_nhdsWithin_iff.1 hne
    refine ⟨min (d / 2) ε, ⟨lt_min (half_pos hd') hε, min_le_right _ _⟩, fun τ hτ =>
      hsub ⟨?_, hτ.1, hτ.2.trans (min_le_right _ _)⟩⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hτ.1]
    linarith [hτ.2.trans (min_le_left _ _)]
  set K := Icc (0 : ℝ) ε₁
  have hK : K ⊆ Icc 0 ε := Icc_subset_Icc_right hε₁.2
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_Icc hε₁.1
  set ρ : ℝ → ℝ := fun τ => τ * ‖g τ‖
  have hρ : ContDiffOn ℝ ∞ ρ K := contDiff_id.contDiffOn.mul fun τ hτ =>
    (hg τ (hK hτ)).mono hK |>.norm ℂ (hne₁ τ hτ)
  have hρ0 : derivWithin ρ K 0 = ‖g 0‖ := by
    have h1 := (hasDerivWithinAt_id (0 : ℝ) K).mul
      (((hg.mono hK).norm ℂ hne₁).differentiableOn (by simp) 0
        (left_mem_Icc.2 hε₁.1.le)).hasDerivWithinAt
    rw [id, one_mul, zero_mul, add_zero] at h1
    exact h1.derivWithin (hu 0 (left_mem_Icc.2 hε₁.1.le))
  have hev : ∀ᶠ τ in 𝓝[K] 0, 0 < derivWithin ρ K τ :=
    ((hρ.derivWithin hu (m := ∞) (by simp)).continuousOn 0
      (left_mem_Icc.2 hε₁.1.le)).eventually_const_lt (by
        rw [hρ0]; exact norm_pos_iff.2 (hne₁ 0 (left_mem_Icc.2 hε₁.1.le)))
  obtain ⟨d, hd', hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε' := min (d / 2) ε₁
  have hε' : ε' ∈ Ioc 0 ε₁ := ⟨lt_min (half_pos hd') hε₁.1, min_le_right _ _⟩
  have hK' : Icc 0 ε' ⊆ K := Icc_subset_Icc_right hε'.2
  have hder : ∀ τ ∈ Icc 0 ε', 0 < derivWithin ρ (Icc 0 ε') τ := fun τ hτ => by
    rw [derivWithin_subset hK' ((uniqueDiffOn_Icc hε'.1) τ hτ)
      (hρ.differentiableOn (by simp) τ (hK' hτ))]
    refine hsub ⟨?_, hK' hτ⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hτ.1]
    linarith [hτ.2.trans (min_le_left _ _)]
  have hmono : StrictMonoOn ρ (Icc 0 ε') := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hρ.continuousOn.mono hK')
      (f' := derivWithin ρ (Icc 0 ε')) (fun τ hτ => ?_)
      (fun τ hτ => hder τ (interior_subset hτ))
    exact (((hρ.mono hK').differentiableOn (by simp)) τ
      (interior_subset hτ)).hasDerivWithinAt.mono interior_subset
  have hang : ∀ τ ∈ Ioc 0 ε', upperAngle (z τ) = upperAngle (g τ) := fun τ hτ => by
    rw [hgz τ (hK (hK' (Ioc_subset_Icc_self hτ))), upperAngle_smul hτ.1]
  refine ⟨ε', ⟨hε'.1, hε'.2.trans hε₁.2⟩, ρ, fun τ => upperAngle (g τ), hρ.mono hK', ?_,
    by simp [ρ], hder, hmono, fun τ hτ => ?_, fun τ hτ => upperAngle_mem (hmem τ (hK (hK' hτ))),
    fun τ hτ => ?_⟩
  · exact fun τ hτ => (contDiffAt_upperAngle (hmem τ (hK (hK' hτ)))
      (hne₁ τ (hK' hτ))).comp_contDiffWithinAt τ ((hg τ (hK (hK' hτ))).mono (hK'.trans hK))
  · conv_lhs => rw [hgz τ (hK (hK' hτ)), ← polarPoint_upperAngle (g τ)]
    simp [polarPoint, ρ, Complex.real_smul]
    ring
  · dsimp only
    rw [← hang τ hτ]
    exact upperAngle_mem_Ioo (him τ ⟨hτ.1, hτ.2.trans (hε'.2.trans hε₁.2)⟩)

end MarkedSurface

end
