import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Plane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The chart at a point of a shadow

The coordinates of a frame, with the height as third coordinate, give a chart of space over a
small square. Leaving the first axis to the side of positive cross product leads to the side of
the square on which the sign of the second coordinate is that of the crossing.

## Main results

* `Canon.PlaneFrame.exists_chart`
* `Canon.PlaneFrame.exists_planeCross_mul_pos`
* `Canon.PlaneFrame.eventually_side`
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Canon

/-- A point of space as the point of the plane below it and its height. -/
def planeHeightHomeomorph : (ℝ × ℝ) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.1, p.1.2, p.2]
  invFun q := (groundPoint q, q 2)
  left_inv p := by simp [groundPoint]
  right_inv q := by
    ext i
    fin_cases i <;> simp [groundPoint]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := continuous_groundPoint.prodMk (PiLp.continuous_apply 2 _ 2)

lemma groundPoint_planeHeightHomeomorph (p : (ℝ × ℝ) × ℝ) :
    groundPoint (planeHeightHomeomorph p) = p.1 ∧ planeHeightHomeomorph p 2 = p.2 := by
  simp [planeHeightHomeomorph, groundPoint]

namespace PlaneFrame

variable (F : PlaneFrame)

lemma isOpen_square (ρ : ℝ) : IsOpen (F.square ρ) :=
  isOpen_Ioo.prod isOpen_Ioo

lemma mem_square_of_pos {ρ : ℝ} {a : ℝ} (ha : |a - F.fstTime| < ρ) :
    (a, F.sndTime) ∈ F.square ρ := by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt ha
  rw [abs_lt] at ha
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The derivative of the coordinates. -/
def mapDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv F.fst p.1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv F.snd p.2)

lemma hasFDerivAt_map (p : ℝ × ℝ) : HasFDerivAt F.map (F.mapDeriv p) p := by
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ => F.fst q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv F.fst p.1)) p := by
    refine ((F.fst_smooth.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
      hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ => F.snd q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv F.snd p.2)) p := by
    refine ((F.snd_smooth.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p
      hasFDerivAt_snd).congr_fderiv ?_
    ext <;> simp
  exact (h₁.add h₂).sub_const _

/-- The derivative of the coordinates where the curves' velocities are independent. -/
def mapDerivEquiv (p : ℝ × ℝ) (h : Link.planeCross (deriv F.fst p.1) (deriv F.snd p.2) ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse (F.mapDeriv p)
    (((Link.planeCross (deriv F.fst p.1) (deriv F.snd p.2))⁻¹ •
      ((deriv F.snd p.2).2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (deriv F.snd p.2).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((Link.planeCross (deriv F.fst p.1) (deriv F.snd p.2))⁻¹ •
        ((deriv F.fst p.1).1 • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (deriv F.fst p.1).2 • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun w => by
      ext <;> simp [mapDeriv, Link.planeCross] at h ⊢ <;> field_simp <;> ring)
    (fun w => by
      ext <;> simp [mapDeriv, Link.planeCross] at h ⊢ <;> field_simp <;> ring)

lemma coe_mapDerivEquiv (p : ℝ × ℝ)
    (h : Link.planeCross (deriv F.fst p.1) (deriv F.snd p.2) ≠ 0) :
    (F.mapDerivEquiv p h : ℝ × ℝ →L[ℝ] ℝ × ℝ) = F.mapDeriv p :=
  rfl

lemma mapDerivEquiv_symm_snd (p : ℝ × ℝ)
    (h : Link.planeCross (deriv F.fst p.1) (deriv F.snd p.2) ≠ 0) (w : ℝ × ℝ) :
    ((F.mapDerivEquiv p h).symm w).2 * Link.planeCross (deriv F.fst p.1) (deriv F.snd p.2) =
      Link.planeCross (deriv F.fst p.1) w := by
  simp only [mapDerivEquiv, ContinuousLinearEquiv.symm_equivOfInverse,
    ContinuousLinearEquiv.equivOfInverse_apply]
  simp [Link.planeCross] at h ⊢
  field_simp

lemma contDiff_map : ContDiff ℝ ∞ F.map :=
  ((F.fst_smooth.comp contDiff_fst).add (F.snd_smooth.comp contDiff_snd)).sub contDiff_const

/-- The coordinates are a chart of the plane over a small square. -/
lemma exists_planeChart :
    ∃ r > 0, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      φ.source = F.square r ∧ ⇑φ = F.map := by
  have hd : HasFDerivAt F.map
      (F.mapDerivEquiv (F.fstTime, F.sndTime) F.transverse : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (F.fstTime, F.sndTime) :=
    F.hasFDerivAt_map _
  let φ := F.contDiff_map.contDiffAt.toOpenPartialHomeomorph F.map hd (by simp)
  have hmem : φ.source ∈ 𝓝 (F.fstTime, F.sndTime) :=
    φ.open_source.mem_nhds
      (F.contDiff_map.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨r, hr, φ.restrOpen (F.square r) (F.isOpen_square r), ?_, rfl⟩
  rw [OpenPartialHomeomorph.restrOpen_source]
  refine inter_eq_right.2 fun p hp => hsub ?_
  simp only [square, mem_prod, mem_Ioo] at hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1],
    by linarith [hp.2.2]⟩⟩

/-- The coordinates with the height form a chart of space over a small square. -/
theorem exists_chart :
    ∃ r > 0, ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) (EuclideanSpace ℝ (Fin 3)),
      e.source = F.square r ×ˢ (univ : Set ℝ) ∧
        ∀ p ∈ e.source, groundPoint (e p) = F.map p.1 ∧ e p 2 = p.2 := by
  obtain ⟨r, hr, φ, hs, hφ⟩ := F.exists_planeChart
  refine ⟨r, hr, (φ.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph planeHeightHomeomorph,
    by simp [hs], fun p _ => ?_⟩
  simpa [hφ] using groundPoint_planeHeightHomeomorph (F.map p.1, p.2)

/-- Near the common point the crossing of the two curves keeps its sign. -/
theorem exists_planeCross_mul_pos :
    ∃ r > 0, ∀ a, |a - F.fstTime| < r →
      0 < Link.planeCross (deriv F.fst F.fstTime) (deriv F.snd F.sndTime) *
        Link.planeCross (deriv F.fst a) (deriv F.snd F.sndTime) := by
  have hc : Continuous fun a =>
      Link.planeCross (deriv F.fst F.fstTime) (deriv F.snd F.sndTime) *
        Link.planeCross (deriv F.fst a) (deriv F.snd F.sndTime) := by
    have := F.fst_smooth.continuous_deriv (by simp)
    unfold Link.planeCross
    fun_prop
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.2 F.transverse)))
  exact ⟨r, hr, fun a ha => hsub (by simpa [Real.dist_eq] using ha)⟩

/-- A curve that crosses the first axis changes the half square as the sign of its crossing with
the axis and that of the crossing of the two curves say. -/
theorem eventually_side :
    ∃ r' > 0, ∀ a, |a - F.fstTime| < r' → ∀ (c : ℝ → ℝ × ℝ) (c₀ : ℝ × ℝ),
      HasDerivAt c c₀ 0 → c 0 = F.fst a → Link.planeCross (deriv F.fst a) c₀ ≠ 0 →
        ∀ᶠ u in 𝓝 (0 : ℝ), ∀ p ∈ F.square r', F.map p = c u → u ≠ 0 →
          0 < u * (p.2 - F.sndTime) * Link.planeCross (deriv F.fst a) (deriv F.snd F.sndTime) *
            Link.planeCross (deriv F.fst a) c₀ := by
  obtain ⟨r, hr, φ, hs, hφ⟩ := F.exists_planeChart
  obtain ⟨r₁, hr₁, hsign⟩ := F.exists_planeCross_mul_pos
  refine ⟨min r r₁, lt_min hr hr₁, fun a ha c c₀ hc hc0 hne => ?_⟩
  have hK : Link.planeCross (deriv F.fst a) (deriv F.snd F.sndTime) ≠ 0 :=
    right_ne_zero_of_mul (hsign a (ha.trans_le (min_le_right _ _))).ne'
  have hmem : (a, F.sndTime) ∈ φ.source :=
    hs ▸ F.mem_square_of_pos (ha.trans_le (min_le_left _ _))
  have hval : φ (a, F.sndTime) = c 0 := by rw [hφ, F.map_fst_axis, hc0]
  have hback : φ.symm (c 0) = (a, F.sndTime) := by rw [← hval, φ.left_inv hmem]
  have hd : HasFDerivAt φ.symm
      ((F.mapDerivEquiv (a, F.sndTime) hK).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c 0) := by
    refine φ.hasFDerivAt_symm (hval ▸ φ.map_source hmem) ?_
    rw [hback, coe_mapDerivEquiv, hφ]
    exact F.hasFDerivAt_map _
  have hg : HasDerivAt (fun u => (φ.symm (c u)).2 - F.sndTime)
      ((F.mapDerivEquiv (a, F.sndTime) hK).symm c₀).2 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.comp_hasDerivAt (0 : ℝ) hc)).sub_const _
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hg).mul_const
    (Link.planeCross (deriv F.fst a) (deriv F.snd F.sndTime))
  rw [F.mapDerivEquiv_symm_snd] at hlim
  filter_upwards [eventually_nhdsWithin_iff.1 ((hlim.mul_const
    (Link.planeCross (deriv F.fst a) c₀)).eventually (eventually_gt_nhds (mul_self_pos.2 hne)))]
    with u hu p hp hpc hu0
  have hpsrc : p ∈ φ.source := by
    rw [hs]
    simp only [square, mem_prod, mem_Ioo] at hp ⊢
    have := min_le_left r r₁
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1],
      by linarith [hp.2.2]⟩⟩
  have hp2 : φ.symm (c u) = p := by rw [← hpc, ← hφ, φ.left_inv hpsrc]
  have hu := mul_pos (hu hu0) (mul_self_pos.2 hu0)
  rw [slope_def_field] at hu
  simp only [hp2, hback, sub_self, sub_zero] at hu
  exact hu.trans_eq (by field_simp)

end PlaneFrame

end Canon

end
