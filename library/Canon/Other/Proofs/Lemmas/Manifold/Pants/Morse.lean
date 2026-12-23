import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Orientation

/-!
# The height on the band

On the band the function `log ‖z² - 1‖` runs from `-1` on the two ovals to `1` on the outer curve.
Its only critical point is the saddle `0`, so `(1 ± log ‖z² - 1‖) / 2` are adapted Morse functions
with a single critical point.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology Complex Filter

noncomputable section

namespace Canon.Manifold.PantsDomain

/-- The logarithm of `‖z² - 1‖`. -/
def logModulus (z : ℂ) : ℝ :=
  Real.log ‖z ^ 2 - 1‖

/-- The real-linear form `v ↦ re (w v)` as a linear function of `w`. -/
def reMul : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

theorem reMul_apply (w v : ℂ) : reMul w v = (w * v).re :=
  rfl

theorem hasFDerivAt_logModulus {z : ℂ} (h : z ^ 2 - 1 ≠ 0) :
    HasFDerivAt logModulus (reMul (2 * z / (z ^ 2 - 1))) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ log ((w ^ 2 - 1) / (z ^ 2 - 1))) (2 * z / (z ^ 2 - 1)) z := by
    refine ((((hasDerivAt_id z).pow 2).sub_const 1).div_const _).clog ?_ |>.congr_deriv ?_
    · simp [h, one_mem_slitPlane]
    · simp [h]
  have hre := (reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)).const_add
    (Real.log ‖z ^ 2 - 1‖)
  refine (hre.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · have hc : Continuous fun w : ℂ ↦ w ^ 2 - 1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne h] with w hw
    rw [Function.comp_apply, reCLM_apply, log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 h), logModulus]
    ring
  · ext v
    simp [reMul_apply, mul_comm]

theorem sq_sub_one_ne_zero (z : domain.Surface) : domain.val z ^ 2 - 1 ≠ 0 := fun h ↦ by
  have := (domain.val_mem z).1
  rw [h, norm_zero] at this
  exact absurd this (not_le.2 (Real.exp_pos _))

/-- The height `(1 + c log ‖z² - 1‖) / 2`. -/
def height (c : ℝ) (z : domain.Surface) : ℝ :=
  (1 + c * logModulus (domain.val z)) / 2

theorem hasFDerivAt_planeHeight (c : ℝ) {z : ℂ} (h : z ^ 2 - 1 ≠ 0) :
    HasFDerivAt (fun w ↦ (1 + c * logModulus w) / 2) ((c / 2) • reMul (2 * z / (z ^ 2 - 1))) z := by
  have h' := (((hasFDerivAt_logModulus h).const_mul c).const_add 1).const_mul (2 : ℝ)⁻¹
  refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun u ↦ by simp; ring)
  ext v
  simp
  ring

theorem contDiffAt_planeHeight (c : ℝ) {z : ℂ} (h : z ^ 2 - 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w ↦ (1 + c * logModulus w) / 2) z := by
  have hw : ContDiff ℝ ∞ fun w : ℂ ↦ w ^ 2 - 1 := by fun_prop
  exact (contDiffAt_const.add (contDiffAt_const.mul
    (((contDiffAt_norm ℝ h).comp z hw.contDiffAt).log (norm_ne_zero_iff.2 h)))).div_const 2

theorem contMDiff_height (c : ℝ) : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (height c) := fun z ↦
  (contDiffAt_planeHeight c (sq_sub_one_ne_zero z)).contMDiffAt.comp z (domain.contMDiff_val z)

theorem isCriticalPoint_height_iff {c : ℝ} (hc : c ≠ 0) {z : domain.Surface} :
    IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z ↔ domain.val z = 0 := by
  rw [show height c = (fun w ↦ (1 + c * logModulus w) / 2) ∘ domain.val from rfl,
    isCriticalPoint_comp_iff ((domain.contMDiff_val z).mdifferentiableAt (by simp))
      (domain.bijective_differential_val z).2
      (hasFDerivAt_planeHeight c (sq_sub_one_ne_zero z)).differentiableAt,
    (hasFDerivAt_planeHeight c (sq_sub_one_ne_zero z)).fderiv,
    smul_eq_zero_iff_right (div_ne_zero hc two_ne_zero)]
  constructor
  · intro h
    have hw : 2 * domain.val z / (domain.val z ^ 2 - 1) = 0 := by
      have h₁ := DFunLike.congr_fun h 1
      have h₂ := DFunLike.congr_fun h I
      simp [reMul_apply] at h₁ h₂
      exact Complex.ext h₁ (by simpa using h₂)
    simpa [sq_sub_one_ne_zero z] using hw
  · intro h
    rw [h, mul_zero, zero_div, map_zero]

theorem mem_band_zero : (0 : ℂ) ∈ band :=
  ⟨by simp, by simp⟩

/-- The saddle. -/
def saddle : domain.Surface :=
  ⟨0, mem_band_zero⟩

theorem val_saddle : domain.val saddle = 0 :=
  rfl

theorem saddle_notMem_collar : saddle ∉ domain.collar '' {p | p.2 = 0} := by
  rw [← domain.val_mem_image_zero_iff]
  show (0 : ℂ) ∉ collars '' _
  rw [collars_image_zero]
  simp only [mem_ofPred_eq, zero_pow two_ne_zero, zero_sub, norm_neg, norm_one, not_or]
  exact ⟨(Real.exp_lt_one_iff.2 (by norm_num)).ne', (Real.one_lt_exp_iff.2 one_pos).ne⟩

theorem isNondegenerateCriticalPoint_height {c : ℝ} (hc : c ≠ 0) :
    IsNondegenerateCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) saddle := by
  have h0 : (0 : ℂ) ^ 2 - 1 ≠ 0 := by norm_num
  have hint : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint saddle :=
    ((domain.isLocalDiffeomorphAt_val saddle_notMem_collar).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint
  have hd : HasDerivAt (fun w : ℂ ↦ 2 * w / (w ^ 2 - 1)) (-2) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul 2).div (((hasDerivAt_id (0 : ℂ)).pow 2).sub_const 1)
      (by simp)).congr_deriv (by simp)
  have hsecond : fderiv ℝ (fderiv ℝ fun w ↦ (1 + c * logModulus w) / 2) 0 =
      ((c / 2) • reMul).comp ((ContinuousLinearMap.toSpanSingleton ℂ (-2 : ℂ)).restrictScalars ℝ) := by
    refine (HasFDerivAt.congr_of_eventuallyEq
      (f := fun w ↦ (c / 2) • reMul (2 * w / (w ^ 2 - 1))) ?_ ?_).fderiv
    · exact ((c / 2) • reMul).hasFDerivAt.comp (0 : ℂ) (hd.hasFDerivAt.restrictScalars ℝ)
    · have hw : Continuous fun w : ℂ ↦ w ^ 2 - 1 := by fun_prop
      filter_upwards [hw.continuousAt.eventually_ne h0] with w hw
      exact (hasFDerivAt_planeHeight c hw).fderiv
  refine isNondegenerateCriticalPoint_comp hint
    ((domain.contMDiff_val _).of_le (WithTop.coe_le_coe.2 le_top))
    (domain.bijective_differential_val _)
    ((contDiffAt_planeHeight c h0).of_le (WithTop.coe_le_coe.2 le_top))
    (by rw [val_saddle, (hasFDerivAt_planeHeight c h0).fderiv]; simp) fun u hu ↦ ?_
  rw [val_saddle, hsecond] at hu
  have h₁ := hu 1
  have h₂ := hu I
  simp [reMul_apply, hc] at h₁ h₂
  exact Complex.ext h₁ (by simpa using h₂)

theorem existsUnique_isCriticalPoint_height {c : ℝ} (hc : c ≠ 0) :
    ∃! z, IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z :=
  ⟨saddle, (isCriticalPoint_height_iff hc).2 rfl, fun _ hz ↦
    domain.val_injective ((isCriticalPoint_height_iff hc).1 hz)⟩

theorem height_of_isCriticalPoint {c : ℝ} (hc : c ≠ 0) {z : domain.Surface}
    (hz : IsCriticalPoint ((𝓡 1).prod (𝓡∂ 1)) (height c) z) : height c z = 1 / 2 := by
  simp [height, logModulus, (isCriticalPoint_height_iff hc).1 hz]

theorem isMorseFunction_height {c : ℝ} (hc : c ≠ 0) :
    IsMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (height c) :=
  ⟨contMDiff_height c, fun _ hz ↦ domain.val_injective
      (((isCriticalPoint_height_iff hc).1 hz).trans val_saddle.symm) ▸
    isNondegenerateCriticalPoint_height hc⟩

theorem abs_logModulus_le (z : domain.Surface) : |logModulus (domain.val z)| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := domain.val_mem z
  have hp : 0 < ‖domain.val z ^ 2 - 1‖ := norm_pos_iff.2 (sq_sub_one_ne_zero z)
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le hp).2 h₁, (Real.log_le_iff_le_exp hp).2 h₂⟩

theorem logModulus_collar_zero (x : (Circle ⊕ Circle) ⊕ Circle) :
    logModulus (domain.val (domain.collar (x, 0))) = Sum.elim (fun _ ↦ -1) (fun _ ↦ 1) x := by
  have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) = 0 := halfLineCoord_eq_zero.2 rfl
  rw [domain.val_collar, h0]
  show logModulus (collars (x, 0)) = _
  rcases x with (u | u) | u <;> simp [collars, logModulus, norm_rightCollar_sq,
    norm_leftCollar_sq, norm_outerCollar_sq, innerRadius, collarProfile_zero]

theorem exists_collar_zero_eq {z : domain.Surface}
    (h : logModulus (domain.val z) = -1 ∨ logModulus (domain.val z) = 1) :
    ∃ x, domain.collar (x, 0) = z := by
  have hp : 0 < ‖domain.val z ^ 2 - 1‖ := norm_pos_iff.2 (sq_sub_one_ne_zero z)
  have hmem : domain.val z ∈ collars '' {p | p.2 = 0} := by
    rw [collars_image_zero]
    rcases h with h | h
    · exact .inl (by rw [← h, logModulus, Real.exp_log hp])
    · exact .inr (by rw [← h, logModulus, Real.exp_log hp])
  obtain ⟨⟨x, t⟩, ht, h'⟩ := domain.val_mem_image_zero_iff.1 hmem
  cases ht
  exact ⟨x, h'⟩

theorem range_ovalCollar_zero :
    (range fun x ↦ ovalCollar (x, 0)) = {z | logModulus (domain.val z) = -1} := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ logModulus_collar_zero (.inl x)) fun z hz ↦ ?_
  obtain ⟨x | x, rfl⟩ := exists_collar_zero_eq (.inl hz)
  · exact ⟨x, rfl⟩
  · exact absurd ((logModulus_collar_zero (.inr x)).symm.trans hz) (by norm_num)

theorem range_outerBandCollar_zero :
    (range fun x ↦ outerBandCollar (x, 0)) = {z | logModulus (domain.val z) = 1} := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ logModulus_collar_zero (.inr x)) fun z hz ↦ ?_
  obtain ⟨x | x, rfl⟩ := exists_collar_zero_eq (.inr hz)
  · exact absurd ((logModulus_collar_zero (.inl x)).symm.trans hz) (by norm_num)
  · exact ⟨x, rfl⟩

theorem boundary_eq_range_union_range :
    ((𝓡 1).prod (𝓡∂ 1)).boundary domain.Surface =
      (range fun x ↦ ovalCollar (x, 0)) ∪ range fun x ↦ outerBandCollar (x, 0) := by
  rw [boundary_surface]
  congr 1 <;> ext z <;> exact
    ⟨fun ⟨⟨x, t⟩, ht, h⟩ ↦ ⟨x, by cases ht; exact h⟩, fun ⟨x, h⟩ ↦ ⟨(x, 0), rfl, h⟩⟩

/-- The height that increases from the ovals to the outer curve is adapted to them. -/
theorem isAdaptedMorseFunction_height_one :
    IsAdaptedMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (height 1)
      (range fun x ↦ ovalCollar (x, 0)) (range fun x ↦ outerBandCollar (x, 0)) where
  isMorse := isMorseFunction_height one_ne_zero
  mem_Icc z := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_logModulus_le z)
    constructor <;> simp only [height] <;> linarith
  preimage_zero := by
    ext z
    rw [range_ovalCollar_zero, mem_preimage, mem_singleton_iff, mem_ofPred_eq, height]
    constructor <;> intro h <;> linarith
  preimage_one := by
    ext z
    rw [range_outerBandCollar_zero, mem_preimage, mem_singleton_iff, mem_ofPred_eq, height]
    constructor <;> intro h <;> linarith
  boundary_eq := boundary_eq_range_union_range
  finite_criticalPoints := Set.Subsingleton.finite fun _ hz _ hw ↦
    (existsUnique_isCriticalPoint_height one_ne_zero).unique hz hw
  injOn_criticalPoints _ hz _ hw _ :=
    (existsUnique_isCriticalPoint_height one_ne_zero).unique hz hw
  criticalValue_mem_Ioo hz := by rw [height_of_isCriticalPoint one_ne_zero hz]; norm_num

/-- The height that decreases from the ovals to the outer curve is adapted to them reversed. -/
theorem isAdaptedMorseFunction_height_neg_one :
    IsAdaptedMorseFunction ((𝓡 1).prod (𝓡∂ 1)) (height (-1))
      (range fun x ↦ outerBandCollar (x, 0)) (range fun x ↦ ovalCollar (x, 0)) where
  isMorse := isMorseFunction_height (neg_ne_zero.2 one_ne_zero)
  mem_Icc z := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_logModulus_le z)
    constructor <;> simp only [height] <;> linarith
  preimage_zero := by
    ext z
    rw [range_outerBandCollar_zero, mem_preimage, mem_singleton_iff, mem_ofPred_eq, height]
    constructor <;> intro h <;> linarith
  preimage_one := by
    ext z
    rw [range_ovalCollar_zero, mem_preimage, mem_singleton_iff, mem_ofPred_eq, height]
    constructor <;> intro h <;> linarith
  boundary_eq := boundary_eq_range_union_range.trans (union_comm _ _)
  finite_criticalPoints := Set.Subsingleton.finite fun _ hz _ hw ↦
    (existsUnique_isCriticalPoint_height (neg_ne_zero.2 one_ne_zero)).unique hz hw
  injOn_criticalPoints _ hz _ hw _ :=
    (existsUnique_isCriticalPoint_height (neg_ne_zero.2 one_ne_zero)).unique hz hw
  criticalValue_mem_Ioo hz := by
    rw [height_of_isCriticalPoint (neg_ne_zero.2 one_ne_zero) hz]; norm_num

theorem connectedSpace_surface : ConnectedSpace domain.Surface :=
  isConnected_iff_connectedSpace.1 isConnected_band

end Canon.Manifold.PantsDomain
