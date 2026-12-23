/-
The half plane opened to the three sectors.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Trisection.SectorOpening
import Canon.Lemmas.Trisection.SphereTrisection
import Mathlib.RingTheory.Complex

/-!
# The half plane opened to the three sectors

For each colour the upper half plane is opened to the sector of the colour, linearly in the angle.
The three maps are diffeomorphisms outside the negative vertical axis, and two successive ones agree
up to a half turn on a half plane.

## Main definition

* `Trisection.fan c`: the opening to the sector `c`.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection

open HandleCalculus (planeEquiv planeEquiv_exp)
open SectorOpening

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The upper half plane opened to the sector `c`: the angle `θ` becomes `2πc/3 + 2θ/3`. -/
def fan (c : Fin 3) (v : E2) : E2 :=
  planeEquiv (opening (2 * π * (c : ℝ) / 3 + π / 3) (planeEquiv.symm v))

/-- The opening keeps the norm. -/
theorem norm_fan (c : Fin 3) (v : E2) : ‖fan c v‖ = ‖v‖ := by
  rw [fan, LinearIsometryEquiv.norm_map, norm_opening, LinearIsometryEquiv.norm_map]

/-- The opening is injective. -/
theorem fan_injective (c : Fin 3) : Function.Injective (fan c) := fun v v' h => by
  have h1 := congrArg (closing (2 * π * (c : ℝ) / 3 + π / 3)) (planeEquiv.injective h)
  rw [closing_opening, closing_opening] at h1
  exact planeEquiv.symm.injective h1

/-- The opening in polar coordinates. -/
theorem fan_polar (c : Fin 3) {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Ioc (-(π / 2)) (3 * π / 2)) :
    fan c (polar r θ) = polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3) := by
  rw [← planeEquiv_exp, ← planeEquiv_exp, fan, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  rcases hr.eq_or_lt with rfl | hr
  · simp [opening, turn]
  have e : -Complex.I * ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      r * Complex.exp ((θ - π / 2 : ℝ) * Complex.I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
    field_simp
    simp
  have ha : ((r : ℂ) * Complex.exp ((θ - π / 2 : ℝ) * Complex.I)).arg = θ - π / 2 := by
    rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
  rw [opening, e, turn, ha, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_one, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The opening keeps the origin. -/
theorem fan_zero (c : Fin 3) : fan c 0 = 0 := norm_eq_zero.1 ((norm_fan c 0).trans norm_zero)

/-- The angle at which a sector begins, counted from the sector before. -/
theorem polar_succ (c : Fin 3) (r θ : ℝ) :
    polar r (2 * π * ((c + 1 : Fin 3) : ℝ) / 3 + θ) =
      polar r (2 * π * (c : ℝ) / 3 + 2 * π / 3 + θ) := by
  fin_cases c
  · simp
  · simp only [Fin.mk_one, Fin.reduceAdd, Fin.val_two]
    congr 1
    push_cast
    ring
  · have h : 2 * π * (2 : ℝ) / 3 + 2 * π / 3 + θ = θ + 2 * π := by ring
    simp [polar, h]

/-- The plane without the negative vertical axis and the origin. -/
def slit : Set E2 := {v | v 0 ≠ 0 ∨ 0 < v 1}

/-- A point off the negative vertical axis has an angle counted from this axis. -/
theorem exists_polar_eq {v : E2} (hv : v ∈ slit) :
    0 < ‖v‖ ∧ ∃ θ ∈ Ioo (-(π / 2)) (3 * π / 2), v = polar ‖v‖ θ := by
  obtain ⟨θ, ⟨h1, h2⟩, e⟩ := HandleCalculus.exists_eq_polar v (-(π / 2))
  refine ⟨norm_pos_iff.2 fun h => by simp [slit, h] at hv, θ,
    ⟨h1.lt_of_ne fun h => ?_, by linarith⟩, e⟩
  rw [e, ← h] at hv
  simp [slit, polar, (norm_nonneg v).not_gt] at hv

/-- A point to the left of the vertical axis is off this axis. -/
theorem mem_slit_of_neg {v : E2} (hv : v 0 < 0) : v ∈ slit := .inl hv.ne

/-- A point of the upper half plane other than the origin is off this axis. -/
theorem mem_slit_or_eq_zero {v : E2} (hv : 0 ≤ v 1) : v ∈ slit ∨ v = 0 := by
  rcases ne_or_eq (v 0) 0 with h0 | h0
  · exact .inl (.inl h0)
  rcases hv.lt_or_eq with h1 | h1
  · exact .inl (.inr h1)
  · exact .inr (PiLp.ext fun i => by fin_cases i; exacts [h0, h1.symm])

/-- Half a turn leads from one opening to the next. -/
theorem fan_neg (c : Fin 3) {v : E2} (hv : v 0 < 0) : fan (c + 1) (-v) = fan c v := by
  obtain ⟨-, θ, ⟨h1, h2⟩, e⟩ := exists_polar_eq (mem_slit_of_neg hv)
  have h3 : π / 2 < θ := by
    by_contra! h
    rw [e] at hv
    exact hv.not_ge (mul_nonneg (norm_nonneg v)
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le h1.le h))
  have e' : -v = polar ‖v‖ (θ - π) := by
    conv_lhs => rw [e]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [polar, Real.cos_sub_pi, Real.sin_sub_pi]
  rw [e', fan_polar _ (norm_nonneg v) ⟨by linarith, by linarith⟩, polar_succ]
  conv_rhs => rw [e, fan_polar c (norm_nonneg v) ⟨h1, h2.le⟩]
  congr 1
  ring

/-- Two successive openings agree only up to half a turn. -/
theorem eq_neg_of_fan_eq (c : Fin 3) {v v' : E2} (hv : v ∈ slit) (hv' : v' ∈ slit)
    (h : fan c v = fan (c + 1) v') : v 0 < 0 ∧ v' = -v := by
  rcases lt_or_ge (v 0) 0 with h0 | h0
  · exact ⟨h0, (fan_injective (c + 1) ((fan_neg c h0).trans h)).symm⟩
  rcases lt_or_ge 0 (v' 0) with h0' | h0'
  · have h1 : (-v') 0 < 0 := by simpa using h0'
    have h2 := fan_neg c h1
    rw [neg_neg, ← h] at h2
    have h3 := fan_injective c h2
    exact absurd h0 (not_le.2 (h3 ▸ h1))
  exfalso
  have hn : ‖v‖ = ‖v'‖ := by rw [← norm_fan c, h, norm_fan]
  have hpi := Real.pi_pos
  obtain ⟨hpos, θ, ⟨h1, h2⟩, e⟩ := exists_polar_eq hv
  obtain ⟨-, θ', ⟨h1', h2'⟩, e'⟩ := exists_polar_eq hv'
  have h3 : θ ≤ π / 2 := by
    by_contra! h3
    rw [e] at h0
    exact h0.not_gt (mul_neg_of_pos_of_neg hpos
      (Real.cos_neg_of_pi_div_two_lt_of_lt h3 (by linarith)))
  have h5 : π / 2 ≤ θ' := by
    by_contra! h5
    rw [e', ← hn] at h0'
    exact h0'.not_gt (mul_pos hpos (Real.cos_pos_of_mem_Ioo ⟨h1', h5⟩))
  rw [e, e', ← hn, fan_polar _ hpos.le ⟨h1, h2.le⟩, fan_polar _ hpos.le ⟨h1', h2'.le⟩,
    polar_succ] at h
  have hc : ‖v‖ * Real.cos _ = ‖v‖ * Real.cos _ := congrArg (fun w : E2 => w 0) h
  have hs : ‖v‖ * Real.sin _ = ‖v‖ * Real.sin _ := congrArg (fun w : E2 => w 1) h
  replace hc := mul_left_cancel₀ hpos.ne' hc
  replace hs := mul_left_cancel₀ hpos.ne' hs
  have key : Real.cos (2 * θ / 3) = Real.cos (2 * π / 3 + 2 * θ' / 3) := by
    have h6 := Real.cos_sub (2 * π * (c : ℝ) / 3 + 2 * θ / 3) (2 * π * (c : ℝ) / 3)
    rw [hc, hs, ← Real.cos_sub, add_sub_cancel_left, add_assoc, add_sub_cancel_left] at h6
    exact h6
  have h7 : 1 / 2 ≤ Real.cos (2 * θ / 3) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * θ / 3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  have h8 : Real.cos (2 * π / 3 + 2 * θ' / 3) < 1 / 2 := by
    rw [← Real.cos_pi_div_three, ← Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  linarith

/-- The opening carries exactly the upper half plane to the sector. -/
theorem fan_mem_sector_iff (c : Fin 3) {v : E2} : fan c v ∈ sector c ↔ 0 ≤ v 1 := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨r, α, hr, h1, h2, h⟩
    have h3 : 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 := by ring
    have h4 := fan_polar c hr (θ := 3 / 2 * (α - 2 * π * (c : ℝ) / 3)) ⟨by linarith, by linarith⟩
    have h5 : v = polar r (3 / 2 * (α - 2 * π * (c : ℝ) / 3)) := fan_injective c <| by
      rw [h, h4]
      congr 1
      ring
    rw [h5]
    exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · intro hv
    obtain hs | rfl := mem_slit_or_eq_zero hv
    swap
    · exact ⟨0, 2 * π * (c : ℝ) / 3, le_rfl, le_rfl, by linarith [show
        2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 by ring], by
        rw [fan_zero]; ext i; fin_cases i <;> simp [polar]⟩
    obtain ⟨hr, θ, ⟨h1, h2⟩, e⟩ := exists_polar_eq hs
    have h3 : 0 ≤ Real.sin θ := by
      rw [e] at hv
      exact nonneg_of_mul_nonneg_right hv hr
    have h4 : 0 ≤ θ := by
      by_contra! h4
      exact h3.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt h4 (by linarith))
    have h5 : θ ≤ π := by
      by_contra! h5
      have h6 := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - 2 * π) (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at h6
      exact h3.not_gt h6
    rw [e, fan_polar c hr.le ⟨h1, h2.le⟩]
    exact ⟨_, _, hr.le, by linarith, by linarith [show
      2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 by ring], rfl⟩

/-- The upper half plane is opened to the whole sector. -/
theorem exists_fan_eq_of_mem_sector {c : Fin 3} {w : E2} (hw : w ∈ sector c) :
    ∃ v, 0 ≤ v 1 ∧ fan c v = w := by
  have hpi := Real.pi_pos
  obtain ⟨r, α, hr, h1, h2, rfl⟩ := hw
  have h3 : 2 * π * ((c : ℝ) + 1) / 3 = 2 * π * (c : ℝ) / 3 + 2 * π / 3 := by ring
  refine ⟨polar r (3 / 2 * (α - 2 * π * (c : ℝ) / 3)), mul_nonneg hr
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)), ?_⟩
  rw [fan_polar c hr ⟨by linarith, by linarith⟩]
  congr 1
  ring

/-- The three openings of the upper half plane cover the plane. -/
theorem exists_fan_eq (w : E2) : ∃ c v, 0 ≤ v 1 ∧ fan c v = w := by
  obtain ⟨c, hc⟩ := SphereTrisection.exists_mem_sector w
  exact ⟨c, exists_fan_eq_of_mem_sector hc⟩

/-- The opening is continuous on the upper half plane. -/
theorem continuousAt_fan (c : Fin 3) {v : E2} (hv : 0 ≤ v 1) : ContinuousAt (fan c) v :=
  planeEquiv.continuous.continuousAt.comp
    ((continuousAt_opening _ (by rwa [HandleCalculus.im_planeEquiv_symm])).comp
      planeEquiv.symm.continuous.continuousAt)

/-- The points off the negative vertical axis in complex form. -/
theorem mem_slit_iff {v : E2} : v ∈ slit ↔ -Complex.I * planeEquiv.symm v ∈ Complex.slitPlane := by
  have h0 : (planeEquiv.symm v).re = v 0 := by
    conv_rhs => rw [← planeEquiv.apply_symm_apply v]
    simp [planeEquiv]
  have h1 := HandleCalculus.im_planeEquiv_symm v
  rw [Complex.mem_slitPlane_iff]
  simp [slit, h0, h1, or_comm]

/-- The opening as a partial diffeomorphism. -/
def fanDiffeo (c : Fin 3) : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun := fan c
  invFun w := planeEquiv (closing (2 * π * (c : ℝ) / 3 + π / 3) (planeEquiv.symm w))
  source := slit
  target := {w | Complex.exp (-((2 * π * (c : ℝ) / 3 + π / 3 : ℝ) * Complex.I)) *
    planeEquiv.symm w ∈ wide}
  map_source' v hv := by
    rw [mem_ofPred_eq, fan, LinearIsometryEquiv.symm_apply_apply, opening, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    exact turn_mem_wide (mem_slit_iff.1 hv)
  map_target' w hw := by
    rw [mem_slit_iff, LinearIsometryEquiv.symm_apply_apply, closing, ← mul_assoc, neg_mul,
      Complex.I_mul_I, neg_neg, one_mul]
    exact turn_mem_slitPlane hw
  left_inv' v _ := by
    rw [fan, LinearIsometryEquiv.symm_apply_apply, closing_opening,
      LinearIsometryEquiv.apply_symm_apply]
  right_inv' w hw := by
    rw [fan, LinearIsometryEquiv.symm_apply_apply, opening_closing _ hw,
      LinearIsometryEquiv.apply_symm_apply]
  open_source := by
    rw [show slit = {v | -Complex.I * planeEquiv.symm v ∈ Complex.slitPlane} from
      Set.ext fun _ => mem_slit_iff]
    exact Complex.isOpen_slitPlane.preimage (continuous_const.mul planeEquiv.symm.continuous)
  open_target := isOpen_wide.preimage (continuous_const.mul planeEquiv.symm.continuous)
  contMDiffOn_toFun v hv := (planeEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp v
    ((contDiffAt_opening _ (mem_slit_iff.1 hv)).comp v
      planeEquiv.symm.toContinuousLinearEquiv.contDiff.contDiffAt)).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun w hw := (planeEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp w
    ((contDiffAt_closing _ hw).comp w
      planeEquiv.symm.toContinuousLinearEquiv.contDiff.contDiffAt)).contMDiffAt.contMDiffWithinAt

/-- Off the negative vertical axis the opening is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_fan (c : Fin 3) {v : E2} (hv : v ∈ slit) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fan c) v := ⟨fanDiffeo c, hv, fun _ _ => rfl⟩

/-- Multiply the imaginary part. -/
private def stretch (a : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + (a • Complex.imCLM).smulRight Complex.I

/-- The determinant of this multiplication. -/
private theorem det_stretch (a : ℝ) : (stretch a : ℂ →ₗ[ℝ] ℂ).det = a := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, stretch]

/-- The derivative at `1` of the multiplication of angles. -/
private theorem hasFDerivAt_turn (a : ℝ) : HasFDerivAt (turn a) (stretch a) 1 := by
  have h1 : turn a =ᶠ[𝓝 1] Complex.exp ∘ stretch a ∘ Complex.log := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with u hu
    have h2 : stretch a (Complex.log u) =
        (Real.log ‖u‖ : ℂ) + ((a * u.arg : ℝ) : ℂ) * Complex.I := by
      simp [stretch, Complex.log_re, Complex.log_im]
    rw [Function.comp_apply, Function.comp_apply, h2, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 hu), turn]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ h1
  have h3 := (Complex.hasStrictDerivAt_log (x := 1)
    (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h4 := (Complex.hasDerivAt_exp (stretch a (Complex.log 1))).hasFDerivAt.restrictScalars ℝ
  exact (h4.comp (1 : ℂ) ((stretch a).hasFDerivAt.comp (1 : ℂ) h3)).congr_fderiv
    (ContinuousLinearMap.ext fun z => by simp)

/-- The opening of the half plane preserves orientation. -/
theorem preservesAt_fan (c : Fin 3) {v : E2} (hv : v ∈ slit) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (fan c) v := by
  have hs : IsPreconnected slit := by
    have h1 : slit = (fun u => planeEquiv (Complex.I * u)) '' Complex.slitPlane := by
      ext v
      constructor
      · intro hv
        refine ⟨_, mem_slit_iff.1 hv, ?_⟩
        simp [← mul_assoc]
      · rintro ⟨u, hu, rfl⟩
        rw [mem_slit_iff]
        simpa [← mul_assoc] using hu
    rw [h1]
    exact (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected.image _
      (planeEquiv.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hs (fun v hv => isLocalDiffeomorphAt_fan c hv) (x₀ := planeEquiv Complex.I)
    (mem_slit_iff.2 (by simp)) ?_ hv
  set φ : ℂ := Complex.exp ((2 * π * (c : ℝ) / 3 + π / 3 : ℝ) * Complex.I) with hφ
  have h1 : HasFDerivAt (fun z => φ * turn (2 / 3) (-Complex.I * z))
      ((ContinuousLinearMap.mul ℝ ℂ φ).comp ((stretch (2 / 3)).comp
        (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)))) Complex.I := by
    have h2 : HasFDerivAt (turn (2 / 3)) (stretch (2 / 3)) (-Complex.I * Complex.I) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
      exact hasFDerivAt_turn _
    exact (ContinuousLinearMap.mul ℝ ℂ φ).hasFDerivAt.comp Complex.I
      (h2.comp Complex.I (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).hasFDerivAt)
  have h2 : HasFDerivAt (fan c) (planeEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((ContinuousLinearMap.mul ℝ ℂ φ).comp ((stretch (2 / 3)).comp
        (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)))).comp
          planeEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      (planeEquiv Complex.I) := by
    refine planeEquiv.toContinuousLinearEquiv.hasFDerivAt.comp (planeEquiv Complex.I)
      (HasFDerivAt.comp (g := fun z => φ * turn (2 / 3) (-Complex.I * z)) (planeEquiv Complex.I) ?_
        planeEquiv.symm.toContinuousLinearEquiv.hasFDerivAt)
    exact (planeEquiv.symm_apply_apply Complex.I).symm ▸ h1
  have h3 : ∀ z : ℂ, LinearMap.det (ContinuousLinearMap.mul ℝ ℂ z : ℂ →ₗ[ℝ] ℂ) = Complex.normSq z :=
    fun z => (Algebra.norm_apply ℝ z).symm.trans (Algebra.norm_complex_apply z)
  rw [Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos, h2.fderiv]
  have h4 := LinearMap.det_conj (((ContinuousLinearMap.mul ℝ ℂ φ).comp ((stretch (2 / 3)).comp
    (ContinuousLinearMap.mul ℝ ℂ (-Complex.I))) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      planeEquiv.toLinearEquiv
  refine lt_of_lt_of_eq ?_ h4.symm
  have h6 : LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ φ : ℂ →ₗ[ℝ] ℂ) ∘ₗ
      ((stretch (2 / 3) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (ContinuousLinearMap.mul ℝ ℂ (-Complex.I) : ℂ →ₗ[ℝ] ℂ))) =
      Complex.normSq φ * (2 / 3 * Complex.normSq (-Complex.I)) := by
    rw [LinearMap.det_comp, LinearMap.det_comp, h3, h3, det_stretch]
  refine lt_of_lt_of_eq ?_ h6.symm
  exact mul_pos (Complex.normSq_pos.2 (Complex.exp_ne_zero _))
    (mul_pos (by norm_num) (Complex.normSq_pos.2 (by simp)))

end Trisection
