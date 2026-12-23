/-
The pieces of the extensions of the restrictions of a test function to the spheres.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Transfer

/-!
# Pieces of the extensions

The degree `-1` extension of the restriction of a test function to a sphere is smooth on the half
space, and its radial pieces are test functions.  Averaged over the spheres their masses give the
mass of the function, and their angular energies its angular energy.

## Main results

* `KapustinWitten.KnotEstimate.isTest_radialPiece`: the pieces are test functions.
* `KapustinWitten.KnotEstimate.lintegral_mass_sphereExtend`: the average.
* `KapustinWitten.KnotEstimate.System.angular_radialPiece`: the angular operator on pieces.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The extension has degree `-1`. -/
theorem sphereExtend_smul (s : ℝ) (φ : (Fin 3 → ℝ) → F) {c : ℝ} (hc : 0 < c) (x : Fin 3 → ℝ) :
    System.sphereExtend s φ (c • x) = c⁻¹ • System.sphereExtend s φ x := by
  have e : s / radius (c • x) = c⁻¹ * (s / radius x) := by
    rw [radius_smul hc.le, div_mul_eq_div_div, div_right_comm, div_eq_inv_mul]
  simp only [System.sphereExtend, e, smul_smul]
  congr 2
  rw [mul_comm (c⁻¹ * (s / radius x)) c, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- The extension of a smooth function is smooth on the half space. -/
theorem contDiffOn_sphereExtend (s : ℝ) {φ : (Fin 3 → ℝ) → F} (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (System.sphereExtend s φ) upperThree := fun x hx =>
  have hk : ContDiffAt ℝ ∞ (fun y => s / radius y) x :=
    contDiffAt_const.div (contDiffAt_radius hx) (radius_pos hx).ne'
  (hk.smul (hφ.contDiffAt.comp x (hk.smul contDiffAt_id))).contDiffWithinAt

/-- The radial pieces of the extension of a test function are test functions. -/
theorem isTest_radialPiece {s : ℝ} (hs : 0 < s) {φ : (Fin 3 → ℝ) → F} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ upperThree) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : tsupport χ ⊆ Ioi 0) (a : ℝ) :
    ContDiff ℝ ∞ (radialPiece χ (a • System.sphereExtend s φ)) ∧
      HasCompactSupport (radialPiece χ (a • System.sphereExtend s φ)) ∧
      tsupport (radialPiece χ (a • System.sphereExtend s φ)) ⊆ upperThree ∧
      ∀ x ∈ tsupport (radialPiece χ (a • System.sphereExtend s φ)), radius x ∈ tsupport χ := by
  set P := radialPiece χ (a • System.sphereExtend s φ)
  set Q : Set (Fin 3 → ℝ) := (fun q : ℝ × (Fin 3 → ℝ) => (q.1 / s) • q.2) ''
    (tsupport χ ×ˢ tsupport φ)
  have hQ : IsCompact Q :=
    (hχc.prod hφc).image ((continuous_fst.div_const s).smul continuous_snd)
  have hQU : Q ⊆ upperThree := by
    rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
    exact show 0 < ((r / s) • y) 2 from mul_pos (div_pos (hχ0 hr) hs) (hφs hy)
  have hsupp : Function.support P ⊆ Q ∩ radius ⁻¹' tsupport χ := by
    intro x hx
    have h1 : χ (radius x) ≠ 0 := fun h => hx (by simp [P, radialPiece, h])
    have h2 : φ ((s / radius x) • x) ≠ 0 := fun h =>
      hx (by simp [P, radialPiece, System.sphereExtend, h])
    have hr : 0 < radius x := hχ0 (subset_tsupport _ h1)
    refine ⟨⟨(radius x, (s / radius x) • x),
      ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, ?_⟩, subset_tsupport _ h1⟩
    show (radius x / s) • (s / radius x) • x = x
    rw [smul_smul, div_mul_div_comm, mul_comm, div_self (mul_pos hs hr).ne', one_smul]
  have hts : tsupport P ⊆ Q ∩ radius ⁻¹' tsupport χ := closure_minimal hsupp
    (hQ.isClosed.inter ((isClosed_tsupport χ).preimage continuous_radius))
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, HasCompactSupport.of_support_subset_isCompact hQ
    (hsupp.trans inter_subset_left), hts.trans (inter_subset_left.trans hQU),
    fun x hx => (hts hx).2⟩
  by_cases hx : x ∈ upperThree
  · exact ((hχ.contDiffAt.comp x (contDiffAt_radius hx))).smul
      (((contDiffOn_sphereExtend s hφ).contDiffAt (isOpen_upperThree.mem_nhds hx)).const_smul a)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds fun h => hx (hQU h)] with y hy
    by_contra h
    exact hy (hsupp h).1

/-- **The average of the masses of the pieces.** -/
theorem lintegral_mass_sphereExtend {φ : (Fin 3 → ℝ) → F} (hφ : ContinuousOn φ upperThree)
    {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s⁻¹ *
        ∫⁻ x, ENNReal.ofReal (χ (radius x) ^ 2) * density (System.sphereExtend s φ) x =
      profileLength (fun r => ENNReal.ofReal (χ r ^ 2)) * ∫⁻ x, density φ x := by
  rw [profileLength, ← lintegral_spheres (measurable_density hφ) (density_eq_zero φ)
    (ψ := fun r => ENNReal.ofReal (χ r ^ 2)) (hχ.pow 2).measurable.ennreal_ofReal]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ upperThree
  · have hR := radius_pos hx
    have hk : 0 < s / radius x := div_pos hs hR
    have hkx : (s / radius x) • x ∈ upperThree :=
      show 0 < ((s / radius x) • x) 2 from mul_pos hk hx
    simp only [density, indicator_of_mem hx, indicator_of_mem hkx, System.sphereExtend,
      radius_smul hk.le, div_mul_cancel₀ _ hR.ne', norm_smul, Real.norm_of_nonneg hk.le]
    simp only [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), ← ENNReal.ofReal_mul (sq_nonneg s),
      ← ENNReal.ofReal_mul (sq_nonneg (χ (radius x))), ← ENNReal.ofReal_mul (mul_nonneg
        (sq_nonneg (χ (radius x))) (inv_nonneg.2 (pow_nonneg hR.le 3)))]
    congr 1
    field_simp
  · have h2 : (s / radius x) • x ∉ upperThree := fun h =>
      hx (pos_of_mul_pos_right h (div_nonneg hs.le (Real.sqrt_nonneg _)))
    simp [density_eq_zero _ x hx, density_eq_zero _ _ h2]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- A constant passes through the angular operator. -/
theorem angular_const_smul {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hu : DifferentiableAt ℝ u x)
    (a : ℝ) : S.angular (a • u) x = a • S.angular u x :=
  S.angular_smul (ψ := fun _ => a) (c := 0) hu
    ((hasFDerivAt_const a x).congr_fderiv (_root_.zero_smul ℝ _).symm)

/-- The angular operator on a radial piece. -/
theorem angular_radialPiece {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) {u : (Fin 3 → ℝ) → F}
    {x : Fin 3 → ℝ} (hx : x ∈ upperThree) (hu : DifferentiableAt ℝ u x) :
    S.angular (radialPiece χ u) x = χ (radius x) • S.angular u x := by
  refine S.angular_smul (c := deriv χ (radius x) / radius x) hu ?_
  refine ((hχ (radius x)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_radius hx)).congr_fderiv ?_
  simp only [Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun b _ => by congr 1; ring

end KapustinWitten.KnotEstimate.System

end
