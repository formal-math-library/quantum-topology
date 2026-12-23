/-
A vertical band over a round circle in the interior of the thickened closed half-plane.
-/
import Canon.Lemmas.Skein.RelativeFramedLink.Arch
import Canon.Lemmas.Skein.VerticalTangle

/-!
# A ring band in the thickened half-plane

The circle of radius `1` around the point `(3, 0)` lies in the interior of the closed half-plane
`EuclideanHalfSpace 2`, away from the arch bands over the sheared semicircles, which stay in the
strip `0 ≤ x ≤ 1`.  The *ring band* `Skein.Arch.ringBand r` is the vertical band of half-height
`r` over this circle at the height `0`: an embedded annulus in the interior of the thickened
half-plane.  It serves as a closed component next to an arch band.

## Main definitions and results

* `Skein.Arch.ringCurve`: the circle, run through once for `t ∈ [0, 1)`.
* `Skein.Arch.ringBand r`: the ring band of half-height `r`.
* `Skein.Arch.isBandFamily_ringBand`: for `r > 0` the ring band is a family of one closed band.
* `Skein.Arch.bandSet_ringBand`: its set of points is the cylinder
  `(x - 3)² + y² = 1`, `|h| ≤ r`.
* `Skein.Arch.isBandSystem_ringBand_archBand`: the ring band and an arch band form a system of
  bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Arch

open Skein.HalfPlaneBand

/-- The first coordinate of the ring curve. -/
def ringX (t : ℝ) : ℝ := 3 + Real.cos (2 * Real.pi * t)

/-- The second coordinate of the ring curve. -/
def ringY (t : ℝ) : ℝ := Real.sin (2 * Real.pi * t)

/-- The circle of radius `1` around the point `(3, 0)` of the closed half-plane, run through
once for `t ∈ [0, 1)`. -/
def ringCurve (t : ℝ) : EuclideanHalfSpace 2 := pt (ringX t) (ringY t)

theorem two_le_ringX (t : ℝ) : 2 ≤ ringX t := by
  have := Real.neg_one_le_cos (2 * Real.pi * t)
  unfold ringX
  linarith

theorem ringX_nonneg (t : ℝ) : 0 ≤ ringX t := le_trans (by norm_num) (two_le_ringX t)

theorem ringCurve_val_zero (t : ℝ) : (ringCurve t).val 0 = ringX t := by
  rw [ringCurve, pt_val_zero, max_eq_left (ringX_nonneg t)]

theorem ringCurve_val_one (t : ℝ) : (ringCurve t).val 1 = ringY t := by
  rw [ringCurve, pt_val_one]

theorem hasDerivAt_ringX (t : ℝ) :
    HasDerivAt ringX (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
  have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact hθ.cos.const_add 3

theorem hasDerivAt_ringY (t : ℝ) :
    HasDerivAt ringY (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
  have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact hθ.sin

theorem contDiff_ringX : ContDiff ℝ ∞ ringX :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem contDiff_ringY : ContDiff ℝ ∞ ringY :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The ring curve is smooth. -/
theorem contMDiff_ringCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ringCurve := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_pt contDiff_ringX.contDiffOn contDiff_ringY.contDiffOn
    fun t _ => ringX_nonneg t

/-- The ring curve has period `1`. -/
theorem periodic_ringCurve : Function.Periodic ringCurve 1 := by
  intro t
  have e : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [ringCurve, ringCurve, ringX, ringX, ringY, ringY, e, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The ring curve is immersed. -/
theorem mfderiv_ringCurve_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ringCurve t ≠ 0 := by
  have h := hasMFDerivWithinAt_pt (T := univ) (mem_univ t)
    (hasDerivAt_ringX t).hasFDerivAt.hasFDerivWithinAt
    (hasDerivAt_ringY t).hasFDerivAt.hasFDerivWithinAt (fun u _ => ringX_nonneg u)
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ringCurve t = _ := (h.hasMFDerivAt Filter.univ_mem).mfderiv
  rw [e]
  intro h0
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have h1 : planeMap (E' := ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)))
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (2 * Real.pi * t) * (2 * Real.pi)))
      1 0 = 0 := by
    rw [h0]
    rfl
  have h2 : planeMap (E' := ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)))
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (2 * Real.pi * t) * (2 * Real.pi)))
      1 1 = 0 := by
    rw [h0]
    rfl
  rw [planeMap_apply_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  rw [planeMap_apply_one, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    have := (mul_eq_zero.1 h1).resolve_right hpi
    linarith
  have hc : Real.cos (2 * Real.pi * t) = 0 := (mul_eq_zero.1 h2).resolve_right hpi
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- The ring curve is run through once in each period. -/
theorem exists_int_of_ringCurve_eq {t t' : ℝ} (e : ringCurve t = ringCurve t') :
    ∃ k : ℤ, t' = t + k := by
  obtain ⟨e0, e1⟩ := pt_eq_iff.1 e
  rw [max_eq_left (ringX_nonneg t), max_eq_left (ringX_nonneg t')] at e0
  have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') := by
    unfold ringX at e0
    linarith
  have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := e1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-k, ?_⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have h2 : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
  have h3 := mul_left_cancel₀ hpi h2
  push_cast
  linarith

/-- The ring curve lies in the interior of the half-plane. -/
theorem isInteriorPoint_ringCurve (t : ℝ) : (𝓡∂ 2).IsInteriorPoint (ringCurve t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have h0 : ringX t ≤ 0 := pt_mem_boundary_iff.1 hb
  linarith [two_le_ringX t]

/-- The ring band of half-height `r`: the vertical band over the circle of radius `1` around the
point `(3, 0)`, at the heights between `-r` and `r`. -/
def ringBand (r : ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  verticalBand ringCurve (fun _ => 0) r

variable {r : ℝ}

/-- For `r > 0` the ring band is a family of one closed band. -/
theorem isBandFamily_ringBand (hr : 0 < r) :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => ringBand r) :=
  isBandFamily_verticalBand_fin_one hr contMDiff_ringCurve contDiff_const periodic_ringCurve
    (fun _ => rfl) mfderiv_ringCurve_ne_zero
    (fun _ _ e => Or.inl (exists_int_of_ringCurve_eq e)) isInteriorPoint_ringCurve

/-- A point of the half-plane lies on the ring curve exactly when its coordinates `(x, y)`
satisfy `(x - 3)² + y² = 1`. -/
theorem exists_eq_ringCurve_iff (x : EuclideanHalfSpace 2) :
    (∃ t, x = ringCurve t) ↔ (x.val 0 - 3) ^ 2 + x.val 1 ^ 2 = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [ringCurve_val_zero, ringCurve_val_one, ringX, ringY]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    linarith
  · intro h
    have h' : (x.val 0 - 3) ^ 2 + x.val 1 ^ 2 = 1 := h
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, x.val 0 - 3 = Real.cos θ ∧ x.val 1 = Real.sin θ := by
      have hz : ‖(⟨x.val 0 - 3, x.val 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h', Real.sqrt_one]
      refine ⟨Complex.arg ⟨x.val 0 - 3, x.val 1⟩, ?_, ?_⟩
      · rw [Complex.cos_arg (by intro h0; rw [h0] at hz; simp at hz), hz, div_one]
      · rw [Complex.sin_arg, hz, div_one]
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    refine ⟨θ / (2 * Real.pi), ?_⟩
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · show x.val 0 = (ringCurve _).val 0
      rw [ringCurve_val_zero, ringX, e, ← hθ.1]
      ring
    · show x.val 1 = (ringCurve _).val 1
      rw [ringCurve_val_one, ringY, e, ← hθ.2]

/-- The set of points of the ring band is the cylinder `(x - 3)² + y² = 1`, `|h| ≤ r`. -/
theorem bandSet_ringBand (hr : 0 ≤ r) :
    bandSet (fun _ : Fin 1 => ringBand r) =
      {q : EuclideanHalfSpace 2 × ℝ | (q.1.val 0 - 3) ^ 2 + q.1.val 1 ^ 2 = 1 ∧ |q.2| ≤ r} := by
  ext q
  change q ∈ bandSet (fun _ : Fin 1 => verticalBand ringCurve (fun _ => 0) r) ↔ _
  rw [bandSet_verticalBand_fin_one, mem_ofPred_eq, mem_ofPred_eq, ← exists_eq_ringCurve_iff]
  simp only [sub_zero, abs_of_nonneg hr]
  constructor
  · rintro ⟨t, e, h⟩
    exact ⟨⟨t, e⟩, h⟩
  · rintro ⟨⟨t, e⟩, h⟩
    exact ⟨t, e, h⟩

/-- The ring band and an arch band are disjoint: the first coordinate is at least `2` on the
ring and at most `1` on the arch. -/
theorem disjoint_ringBand_archBand (r σ lam h₀ r' : ℝ) :
    Disjoint (bandSet (fun _ : Fin 1 => ringBand r))
      (arcBandSet (fun _ : Fin 1 => archBand σ lam h₀ r')) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  obtain ⟨_, p, hp, e⟩ := mem_iUnion.1 hq'
  obtain ⟨_, t, s, -, e'⟩ := hq
  have h1 : (archBand σ lam h₀ r' p).1.val 0 = (ringBand r (t, s)).1.val 0 :=
    congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 0) (e.trans e'.symm)
  rw [archBand_fst, pt_val_zero, max_eq_left (archX_nonneg hp)] at h1
  have h2 : (ringBand r (t, s)).1.val 0 = ringX t := ringCurve_val_zero t
  have h3 : archX p ≤ 1 := Real.sin_le_one _
  linarith [two_le_ringX t]

/-- The ring band and an arch band form a system of bands: a closed annulus in the interior and a
rectangle meeting the boundary in its two ends, disjoint from each other. -/
theorem isBandSystem_ringBand_archBand {σ lam h₀ r' : ℝ} (hr : 0 < r) (hr' : r' ≠ 0) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => ringBand r)
      (fun _ : Fin 1 => archBand σ lam h₀ r') :=
  ⟨isBandFamily_ringBand hr, (isBandSystem_archBand hr').2.1, (isBandSystem_archBand hr').2.2.1,
    (isBandSystem_archBand hr').2.2.2.1, (isBandSystem_archBand hr').2.2.2.2.1,
    disjoint_ringBand_archBand r σ lam h₀ r'⟩

end Skein.Arch
