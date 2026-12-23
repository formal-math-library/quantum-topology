/-
Test functions in other coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.SeibergWitten.VortexPosition.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Test functions in other coordinates

A smooth function with compact support in the domain of a change of coordinates is a smooth function
with compact support in the new coordinates. Its derivatives up to the second order are bounded by
those of the function.
-/

open Complex EmbeddedContact Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

namespace IsChange

variable {ψ : ℂ × ℂ → ℂ × ℂ} {K : ℝ} {p : ℂ × ℂ}

/-- **Test functions in other coordinates.** -/
theorem exists_comp_eq (h : IsChange ψ K) {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ ball 0 2) :
    ∃ f : ℂ × ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ψ '' ball 0 2 ∧
      ∀ p ∈ ball 0 2, f (ψ p) = g p := by
  let f : ℂ × ℂ → ℝ := (ψ '' ball 0 2).indicator fun q => g (Function.invFunOn ψ (ball 0 2) q)
  have hf (p) (hp : p ∈ ball 0 2) : f (ψ p) = g p := by
    simp only [f, indicator_of_mem (mem_image_of_mem ψ hp), h.injOn.leftInvOn_invFunOn hp]
  have hK : IsCompact (ψ '' tsupport g) :=
    hc.isCompact.image_of_continuousOn (h.contDiffOn.continuousOn.mono hs)
  have h₀ (q) (hq : q ∉ ψ '' tsupport g) : f q = 0 := by
    by_cases hq' : q ∈ ψ '' ball 0 2
    · obtain ⟨p, hp, rfl⟩ := hq'
      rw [hf p hp]
      exact image_eq_zero_of_notMem_tsupport fun h => hq (mem_image_of_mem ψ h)
    · exact indicator_of_notMem hq' _
  have hsupp : tsupport f ⊆ ψ '' tsupport g :=
    closure_minimal (fun q hq => by_contra fun h => hq (h₀ q h)) hK.isClosed
  refine ⟨f, contDiff_iff_contDiffAt.2 fun q => ?_,
    hK.of_isClosed_subset (isClosed_tsupport f) hsupp, hsupp.trans (image_mono hs), hf⟩
  by_cases hq : q ∈ ψ '' tsupport g
  · obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨e, he, -⟩ := h.exists_equiv (hs hp)
    have h₁ := h.contDiffAt (hs hp)
    have h₂ : HasFDerivAt ψ (e : ℂ × ℂ →L[ℝ] ℂ × ℂ) p :=
      he ▸ (h₁.differentiableAt (by simp)).hasFDerivAt
    have h₃ := h₁.hasStrictFDerivAt' h₂ (by simp)
    have hB := isOpen_ball.mem_nhds (hs hp)
    refine (hg.contDiffAt.comp _ (h₁.to_localInverse h₂ (by simp))).congr_of_eventuallyEq ?_
    have h₄ : ψ '' ball 0 2 ∈ 𝓝 (ψ p) := by
      rw [← h₃.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map hB
    filter_upwards [h₄, h₃.localInverse_unique (Filter.eventually_of_mem hB
      fun _ hq => h.injOn.leftInvOn_invFunOn hq)] with q hq hq'
    simp only [f, indicator_of_mem hq, hq']
    rfl
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hq) h₀)

/-- The derivatives of a function in other coordinates. -/
theorem norm_fderiv_le_of_comp (h : IsChange ψ K) {f g : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfg : ∀ p ∈ ball 0 2, f (ψ p) = g p) (hp : p ∈ ball 0 2) :
    ‖fderiv ℝ f (ψ p)‖ ≤ K * ‖fderiv ℝ g p‖ ∧ ‖fderiv ℝ (fderiv ℝ f) (ψ p)‖ ≤
      K ^ 4 * (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) := by
  have hK := h.one_le
  have h₁ (q) (hq : q ∈ ball 0 2) : fderiv ℝ g q = (fderiv ℝ f (ψ q)).comp (fderiv ℝ ψ q) := by
    have h₂ : g =ᶠ[𝓝 q] fun q => f (ψ q) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun _ hq => (hfg _ hq).symm
    rw [h₂.fderiv_eq]
    exact fderiv_comp q (hf.differentiable (by simp) _)
      ((h.contDiffAt hq).differentiableAt (by simp))
  have h₂ : fderiv ℝ g =ᶠ[𝓝 p] fun q => (fderiv ℝ f (ψ q)).comp (fderiv ℝ ψ q) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) h₁
  obtain ⟨e, he, he'⟩ := h.exists_equiv hp
  have h₃ : ‖fderiv ℝ f (ψ p)‖ ≤ K * ‖fderiv ℝ g p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h₄ : fderiv ℝ f (ψ p) x = fderiv ℝ g p (e.symm x) := by
      rw [h₁ p hp, he]
      simp
    rw [h₄]
    refine ((fderiv ℝ g p).le_opNorm _).trans ?_
    nlinarith [he' x, norm_nonneg (fderiv ℝ g p)]
  refine ⟨h₃, ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_⟩
  have h₄ := fderiv_comp_fderiv_apply
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) (ψ p))
    ((h.contDiffAt hp).of_le (WithTop.coe_le_coe.2 le_top)) (e.symm x) (e.symm y)
  rw [← h₂.fderiv_eq, he] at h₄
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h₄
  have h₅ : ‖fderiv ℝ (fderiv ℝ g) p (e.symm x) (e.symm y)‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) p‖ * (K * ‖x‖) * (K * ‖y‖) :=
    ((fderiv ℝ (fderiv ℝ g) p).le_opNorm₂ _ _).trans (by gcongr <;> exact he' _)
  have h₆ : ‖fderiv ℝ f (ψ p) (fderiv ℝ (fderiv ℝ ψ) p (e.symm x) (e.symm y))‖ ≤
      K * ‖fderiv ℝ g p‖ * (K * (K * ‖x‖) * (K * ‖y‖)) :=
    ((fderiv ℝ f (ψ p)).le_of_opNorm_le h₃ _).trans (by
      gcongr
      refine ((fderiv ℝ (fderiv ℝ ψ) p).le_opNorm₂ _ _).trans ?_
      gcongr
      exacts [h.norm_fderiv_fderiv_le hp, he' _, he' _])
  rw [eq_sub_of_add_eq h₄.symm]
  refine (_root_.norm_sub_le _ _).trans ((add_le_add h₅ h₆).trans ?_)
  have h₇ : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  calc _ = (K ^ 2 * ‖fderiv ℝ (fderiv ℝ g) p‖ + K ^ 4 * ‖fderiv ℝ g p‖) * (‖x‖ * ‖y‖) := by ring
    _ ≤ (K ^ 4 * ‖fderiv ℝ (fderiv ℝ g) p‖ + K ^ 4 * ‖fderiv ℝ g p‖) * (‖x‖ * ‖y‖) := by gcongr
    _ = _ := by ring

end IsChange

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant is smooth. -/
theorem contDiff_det {n : WithTop ℕ∞} : ContDiff ℝ n fun M : E →L[ℝ] E => M.det := by
  let b := Module.finBasis ℝ E
  have h (M : E →L[ℝ] E) : M.det = ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (b.coord (σ i)).toContinuousLinearMap (M (b i)) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp [LinearMap.toMatrix_apply]
  simp only [h]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
    (b.coord (σ i)).toContinuousLinearMap.contDiff.comp (contDiff_id.clm_apply contDiff_const))

/-- A linear map that does not shorten vectors much has a determinant. -/
theorem det_ne_zero_of_le_norm {K : ℝ} {M : E →L[ℝ] E} (h : ∀ x, ‖x‖ ≤ K * ‖M x‖) : M.det ≠ 0 :=
  fun h₀ => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h₀
    (LinearMap.ker_eq_bot'.2 fun x hx => by simpa [show M x = 0 from hx] using h x)

/-- The coefficients of a two-form in other coordinates, divided by the change of the volume. -/
def coefficient (l l' : E →L[ℝ] ℝ) (M : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  |M.det|⁻¹ • (l.comp M).smulRight (l'.comp M)

theorem contDiffOn_coefficient (l l' : E →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (coefficient l l') {M | M.det ≠ 0} := fun M hM => by
  have h₁ : ContDiffAt ℝ ∞ (fun M : E →L[ℝ] E => |M.det|⁻¹) M :=
    ((contDiffAt_abs hM).comp M contDiff_det.contDiffAt).inv (abs_ne_zero.2 hM)
  exact (h₁.smul ((contDiffAt_const.clm_comp contDiffAt_id).smulRight
    (contDiffAt_const.clm_comp contDiffAt_id))).contDiffWithinAt

/-- The coefficients have bounded derivatives. -/
theorem exists_norm_coefficient_le (K : ℝ) (l l' : E →L[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ M : E →L[ℝ] E, ‖M‖ ≤ K → (∀ x, ‖x‖ ≤ K * ‖M x‖) → M.det ≠ 0 ∧ ∀ k ≤ 2,
      ‖iteratedFDerivWithin ℝ k (coefficient l l') {M | M.det ≠ 0} M‖ ≤ C := by
  have hU : IsOpen {M : E →L[ℝ] E | M.det ≠ 0} :=
    isOpen_ne.preimage (contDiff_det (n := 0)).continuous
  let S : Set (E →L[ℝ] E) := closedBall 0 K ∩ {M | ∀ x, ‖x‖ ≤ K * ‖M x‖}
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have hS : IsCompact S := (isCompact_closedBall 0 K).inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))
  have hSU (M) (hM : M ∈ S) : M.det ≠ 0 := det_ne_zero_of_le_norm hM.2
  have h (k : ℕ) := hS.exists_bound_of_continuousOn
    (((contDiffOn_coefficient l l').continuousOn_iteratedFDerivWithin (m := k)
      (WithTop.coe_le_coe.2 le_top) hU.uniqueDiffOn).mono hSU)
  choose C hC using h
  refine ⟨max 0 (max (C 0) (max (C 1) (C 2))), le_max_left _ _, fun M hM hM' => ?_⟩
  have hMS : M ∈ S := ⟨by simpa using hM, hM'⟩
  refine ⟨hSU M hMS, fun k hk => (hC k M hMS).trans ?_⟩
  interval_cases k <;> simp

end Determinant

/-- The coefficients of a two-form in other coordinates have bounded derivatives. -/
theorem exists_norm_coefficient_fderiv_le (K : ℝ) (l l' : ℂ × ℂ →L[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {ψ}, IsChange ψ K → ∀ x y,
      ContDiffOn ℝ ∞ (fun p => coefficient l l' (fderiv ℝ ψ p) x y) (ball 0 2) ∧
        ∀ p ∈ ball 0 2, ∀ k ≤ 2, ‖iteratedFDerivWithin ℝ k
          (fun p => coefficient l l' (fderiv ℝ ψ p) x y) (ball 0 2) p‖ ≤ C * (‖x‖ * ‖y‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_coefficient_le K l l'
  refine ⟨2 * C * K ^ 2, by positivity, fun {ψ} hψ x y => ?_⟩
  have hK := hψ.one_le
  have hU : IsOpen {M : ℂ × ℂ →L[ℝ] ℂ × ℂ | M.det ≠ 0} :=
    isOpen_ne.preimage (contDiff_det (n := 0)).continuous
  have hM (p) (hp : p ∈ ball 0 2) := h (fderiv ℝ ψ p) (hψ.norm_fderiv_le hp) (hψ.le_norm p hp)
  have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ ψ) (ball 0 2) :=
    hψ.contDiffOn.fderiv_of_isOpen isOpen_ball (by simp)
  have h₂ : ContDiffOn ℝ ∞ (fun p => coefficient l l' (fderiv ℝ ψ p)) (ball 0 2) :=
    (contDiffOn_coefficient l l').comp h₁ fun p hp => (hM p hp).1
  refine ⟨(h₂.clm_apply contDiffOn_const).clm_apply contDiffOn_const, fun p hp k hk => ?_⟩
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) 2) := isOpen_ball.uniqueDiffOn
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h₃ := norm_iteratedFDerivWithin_comp_le (contDiffOn_coefficient l l') h₁ hk' hU.uniqueDiffOn
    hu (fun p hp => (hM p hp).1) hp (fun i hi => (hM p hp).2 i (hi.trans hk)) (D := K)
    fun i hi hi' => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hp, norm_iteratedFDeriv_fderiv]
      exact (hψ.norm_iteratedFDeriv_le p hp _ (by omega)).trans (le_self_pow₀ hK (by omega))
  have h₄ := norm_iteratedFDerivWithin_clm_apply_const (c := y)
    ((h₂.clm_apply (contDiffOn_const (c := x))) p hp) hu hp hk'
  have h₅ := norm_iteratedFDerivWithin_clm_apply_const (c := x) (h₂ p hp) hu hp hk'
  have h₆ : (k.factorial : ℝ) * C * K ^ k ≤ 2 * C * K ^ 2 := by
    gcongr
    interval_cases k <;> norm_num [Nat.factorial]
  calc _ ≤ ‖y‖ * (‖x‖ * (2 * C * K ^ 2)) :=
        h₄.trans (mul_le_mul_of_nonneg_left (h₅.trans (mul_le_mul_of_nonneg_left (h₃.trans h₆)
          (norm_nonneg x))) (norm_nonneg y))
    _ = _ := by ring

/-- **Test functions for the coefficients** of a two-form in other coordinates. -/
theorem exists_testFunction (K : ℝ) (l l' : ℂ × ℂ →L[ℝ] ℝ) : ∃ C, 0 ≤ C ∧ ∀ {ψ}, IsChange ψ K →
    ∀ {h : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 2 → ∀ x y,
      ∃ f : ℂ × ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ψ '' ball 0 2 ∧
        ∀ p ∈ ball 0 2,
          |(fderiv ℝ ψ p).det| * f (ψ p) = h p * (l (fderiv ℝ ψ p x) * l' (fderiv ℝ ψ p y)) ∧
          |f (ψ p)| ≤ C * (‖x‖ * ‖y‖) * |h p| ∧
          ‖fderiv ℝ f (ψ p)‖ + ‖fderiv ℝ (fderiv ℝ f) (ψ p)‖ ≤
            C * (‖x‖ * ‖y‖) * (|h p| + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) := by
  obtain ⟨C, hC, hΘ⟩ := exists_norm_coefficient_fderiv_le K l l'
  refine ⟨4 * K ^ 4 * C, by positivity, fun {ψ} hψ {h} hh hc hs x y => ?_⟩
  have hK := hψ.one_le
  obtain ⟨hΘ₁, hΘ₂⟩ := hΘ hψ x y
  set Θ := fun p => coefficient l l' (fderiv ℝ ψ p) x y
  let g := fun p => h p * Θ p
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport h
    · exact hh.contDiffAt.mul (hΘ₁.contDiffAt (isOpen_ball.mem_nhds (hs hp)))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isClosed_tsupport h).isOpen_compl.mem_nhds hp) fun q hq =>
          mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hq) _)
  have hgs : tsupport g ⊆ tsupport h := closure_mono fun p hp => left_ne_zero_of_mul hp
  obtain ⟨f, hf, hfc, hfs, hfg⟩ := hψ.exists_comp_eq hg
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport g) hgs) (hgs.trans hs)
  refine ⟨f, hf, hfc, hfs, fun p hp => ?_⟩
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) 2) := isOpen_ball.uniqueDiffOn
  have h₀ (u : ℂ × ℂ → ℝ) : ‖iteratedFDerivWithin ℝ 0 u (ball 0 2) p‖ = |u p| :=
    norm_iteratedFDerivWithin_zero
  have h₁ (u : ℂ × ℂ → ℝ) : ‖iteratedFDerivWithin ℝ 1 u (ball 0 2) p‖ = ‖fderiv ℝ u p‖ := by
    rw [iteratedFDerivWithin_of_isOpen 1 isOpen_ball hp, norm_iteratedFDeriv_one]
  have h₂ (u : ℂ × ℂ → ℝ) :
      ‖iteratedFDerivWithin ℝ 2 u (ball 0 2) p‖ = ‖fderiv ℝ (fderiv ℝ u) p‖ := by
    rw [iteratedFDerivWithin_of_isOpen 2 isOpen_ball hp, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one]
  have h₃ := norm_iteratedFDerivWithin_mul_le hh.contDiffOn hΘ₁ hu hp (n := 1)
    (WithTop.coe_le_coe.2 le_top)
  have h₄ := norm_iteratedFDerivWithin_mul_le hh.contDiffOn hΘ₁ hu hp (n := 2)
    (WithTop.coe_le_coe.2 le_top)
  have e₀ := hΘ₂ p hp 0 (by norm_num)
  have e₁ := hΘ₂ p hp 1 (by norm_num)
  have e₂ := hΘ₂ p hp 2 le_rfl
  simp [Finset.sum_range_succ, h₀, h₁, h₂] at h₃ h₄ e₀ e₁ e₂
  obtain ⟨h₅, h₆⟩ := hψ.norm_fderiv_le_of_comp hf hfg hp
  rw [hfg p hp]
  set c := C * (‖x‖ * ‖y‖)
  have hc₀ : 0 ≤ c := by positivity
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hKK : K ≤ K ^ 4 := le_self_pow₀ hK (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hd : |(fderiv ℝ ψ p).det| ≠ 0 :=
      abs_ne_zero.2 (det_ne_zero_of_le_norm (hψ.le_norm p hp))
    simp only [g, Θ, coefficient, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    field_simp
  · rw [abs_mul]
    calc |h p| * |Θ p| ≤ |h p| * c := by gcongr
      _ = 1 * c * |h p| := by ring
      _ ≤ 4 * K ^ 4 * c * |h p| := by gcongr; linarith
      _ = _ := by ring
  · set N := |h p| + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖
    have n₀ := abs_nonneg (h p)
    have n₁ := norm_nonneg (fderiv ℝ h p)
    have n₂ := norm_nonneg (fderiv ℝ (fderiv ℝ h) p)
    have h₇ : ‖fderiv ℝ g p‖ ≤ c * N :=
      calc _ ≤ |h p| * c + ‖fderiv ℝ h p‖ * c := h₃.trans (by gcongr)
        _ = c * (|h p| + ‖fderiv ℝ h p‖) := by ring
        _ ≤ c * N := mul_le_mul_of_nonneg_left (by linarith) hc₀
    have h₈ : ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ 2 * (c * N) :=
      calc _ ≤ |h p| * c + 2 * ‖fderiv ℝ h p‖ * c + ‖fderiv ℝ (fderiv ℝ h) p‖ * c :=
            h₄.trans (by gcongr)
        _ = c * (|h p| + 2 * ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) := by ring
        _ ≤ c * (2 * N) := mul_le_mul_of_nonneg_left (by linarith) hc₀
        _ = _ := by ring
    calc _ ≤ K ^ 4 * (c * N) + K ^ 4 * (c * N + 2 * (c * N)) := by
          refine add_le_add (h₅.trans ?_) (h₆.trans ?_) <;> gcongr
      _ = _ := by ring

section Integral

open MeasureTheory

variable {ψ : ℂ × ℂ → ℂ × ℂ} {K : ℝ}

/-- Integrals in other coordinates. -/
theorem IsChange.integral_eq (h : IsChange ψ K) {u : ℂ × ℂ → ℝ}
    (hu : ∀ q ∉ ψ '' ball 0 2, u q = 0) :
    ∫ q, u q = ∫ p in ball 0 2, |(fderiv ℝ ψ p).det| * u (ψ p) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball (fun p hp =>
    ((h.contDiffAt hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) h.injOn u

/-- A function that is continuous near a compact set and zero off it is integrable. -/
theorem integrable_of_forall_eq_zero {u : ℂ × ℂ → ℝ} {S : Set (ℂ × ℂ)} (hS : IsCompact S)
    (hu : ContinuousOn u S) (h₀ : ∀ p ∉ S, u p = 0) : Integrable u :=
  (integrableOn_iff_integrable_of_support_subset fun p hp => by_contra fun h => hp (h₀ p h)).1
    (hu.integrableOn_compact hS)

/-- Off its support a function and its derivatives vanish. -/
theorem abs_add_mul_eq_zero {u : ℂ × ℂ → ℝ} {p : ℂ × ℂ} (hp : p ∉ tsupport u) (t : ℝ) :
    |u p| + (‖fderiv ℝ u p‖ + ‖fderiv ℝ (fderiv ℝ u) p‖) * t = 0 := by
  have h₁ : fderiv ℝ u p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)
  have h₂ : fderiv ℝ (fderiv ℝ u) p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hp (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  rw [image_eq_zero_of_notMem_tsupport hp, h₁, h₂, norm_zero, ContinuousLinearMap.opNorm_zero,
    abs_zero, add_zero, zero_mul, add_zero]

/-- The norms of a test function and of its derivatives are integrable with continuous weights. -/
theorem integrable_add_mul {h m : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hm : ContinuousOn m (tsupport h)) :
    Integrable fun p => |h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m p :=
  integrable_of_forall_eq_zero hc.isCompact (hh.continuous.abs.continuousOn.add
    (((hh.continuous_fderiv (by simp)).norm.add ((hh.fderiv_right (m := ∞)
      (by simp)).continuous_fderiv (by simp)).norm).continuousOn.mul hm)) fun _ hp =>
        abs_add_mul_eq_zero hp _

/-- **Two-forms that are small as distributions** are small in other coordinates. -/
theorem exists_abs_integral_le (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {ψ}, IsChange ψ K →
    ∀ {G : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ} {m : ℂ × ℂ → ℝ}, ContinuousOn G (ball 0 1) →
      ContinuousOn m (ball 0 1) → (∀ q ∈ ball 0 1, 0 ≤ m q ∧ m q ≤ 2) →
      (∀ f : ℂ × ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ ball 0 1 → ∀ x y,
        |∫ q, f q * G q x y| ≤ K * ‖x‖ * ‖y‖ *
          ∫ q, (|f q| + (‖fderiv ℝ f q‖ + ‖fderiv ℝ (fderiv ℝ f) q‖) * m q)) →
      ∀ {h : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 2 → ∀ x y,
        |∫ p, h p * G (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y)| ≤ C * ‖x‖ * ‖y‖ *
          ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m (ψ p)) := by
  let b := Module.finBasis ℝ (ℂ × ℂ)
  let l (i) := (b.coord i).toContinuousLinearMap
  choose C hC hf using fun i j => exists_testFunction K (l i) (l j)
  let D := |K| ^ Module.finrank ℝ (ℂ × ℂ)
  refine ⟨∑ i, ∑ j, |K| * ‖b i‖ * ‖b j‖ * (D * (3 * C i j)), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      have := hC i j
      positivity
  intro ψ hψ G m hG hm hm₀ hGm h hh hc hs x y
  choose f hfs hfc hfψ hfp using fun i j => hf i j hψ hh hc hs x y
  have hK := hψ.one_le
  have hKK : |K| = K := abs_of_nonneg (zero_le_one.trans hK)
  have hψm : MapsTo ψ (ball 0 2) (ball 0 1) := fun p hp => hψ.mem_ball hp
  have hψc := hψ.contDiffOn.continuousOn
  have hψd : ContinuousOn (fderiv ℝ ψ) (ball 0 2) :=
    hψ.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h₀ (p) (hp : p ∉ tsupport h) : h p = 0 := image_eq_zero_of_notMem_tsupport hp
  set R := ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m (ψ p)) with hR
  have hRi := integrable_add_mul hh hc ((hm.comp hψc hψm).mono hs)
  have hterm (i j) : |∫ p in ball 0 2, h p * (l i (fderiv ℝ ψ p x) * l j (fderiv ℝ ψ p y)) *
      G (ψ p) (b i) (b j)| ≤ |K| * ‖b i‖ * ‖b j‖ * (D * (3 * C i j)) * (‖x‖ * ‖y‖ * R) := by
    have e₁ : ∫ p in ball 0 2, h p * (l i (fderiv ℝ ψ p x) * l j (fderiv ℝ ψ p y)) *
        G (ψ p) (b i) (b j) = ∫ q, f i j q * G q (b i) (b j) := by
      rw [hψ.integral_eq fun q hq => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hq (hfψ i j h), zero_mul]]
      refine setIntegral_congr_fun measurableSet_ball fun p hp => ?_
      simp only [← (hfp i j p hp).1, mul_assoc]
    rw [e₁]
    refine (hGm _ (hfs i j) (hfc i j) ((hfψ i j).trans hψm.image_subset) _ _).trans ?_
    rw [hψ.integral_eq fun q hq => ?_]
    · rw [hR, hKK, mul_assoc (K * _ * _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
          abs_add_mul_eq_zero (fun h => hp (hs h)) _,
        ← integral_const_mul, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun p hp => ?_)
        ((hRi.const_mul _).const_mul _).integrableOn
        (ae_restrict_of_forall_mem measurableSet_ball fun p hp => ?_)
      · have := (hm₀ _ (hψm hp)).1
        positivity
      · obtain ⟨-, h₄, h₅⟩ := hfp i j p hp
        obtain ⟨h₆, h₇⟩ := hm₀ _ (hψm hp)
        have h₈ : |(fderiv ℝ ψ p).det| ≤ D :=
          abs_det_le_pow _ (abs_nonneg K) (by rw [hKK]; exact hψ.norm_fderiv_apply_le hp)
        have hc := mul_nonneg (hC i j) (mul_nonneg (norm_nonneg x) (norm_nonneg y))
        have h₉ : |f i j (ψ p)| + (‖fderiv ℝ (f i j) (ψ p)‖ +
            ‖fderiv ℝ (fderiv ℝ (f i j)) (ψ p)‖) * m (ψ p) ≤ 3 * (C i j * (‖x‖ * ‖y‖)) *
              (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m (ψ p)) := by
          refine (add_le_add h₄ (mul_le_mul_of_nonneg_right h₅ h₆)).trans ?_
          have n₀ := mul_nonneg hc (abs_nonneg (h p))
          have n₁ := mul_nonneg (mul_nonneg hc (add_nonneg (norm_nonneg (fderiv ℝ h p))
            (norm_nonneg (fderiv ℝ (fderiv ℝ h) p)))) h₆
          nlinarith [mul_le_mul_of_nonneg_left h₇ n₀]
        refine (mul_le_mul h₈ h₉ (by positivity) (by positivity)).trans_eq ?_
        ring
    · exact abs_add_mul_eq_zero (fun h => hq (hfψ i j h)) _
  have hi (i j) : Integrable fun p => h p * (l i (fderiv ℝ ψ p x) * l j (fderiv ℝ ψ p y)) *
      G (ψ p) (b i) (b j) := by
    refine integrable_of_forall_eq_zero hc.isCompact (ContinuousOn.mono ?_ hs) fun p hp => by
      rw [h₀ p hp, zero_mul, zero_mul]
    exact (hh.continuous.continuousOn.mul (((l i).continuous.comp_continuousOn
      (hψd.clm_apply continuousOn_const)).mul ((l j).continuous.comp_continuousOn
        (hψd.clm_apply continuousOn_const)))).mul
          (((hG.comp hψc hψm).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hsum : ∫ p, h p * G (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y) =
      ∑ i, ∑ j, ∫ p in ball 0 2, h p * (l i (fderiv ℝ ψ p x) * l j (fderiv ℝ ψ p y)) *
        G (ψ p) (b i) (b j) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 2) fun p hp => by
      rw [h₀ p fun h => hp (hs h), zero_mul]]
    simp only [← integral_finsetSum _ fun j _ => (hi _ j).integrableOn]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have e (v : ℂ × ℂ) : v = ∑ i, l i v • b i := (b.sum_repr v).symm
    change h p * G (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y) = _
    conv_lhs => rw [e (fderiv ℝ ψ p x), e (fderiv ℝ ψ p y)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)).trans_eq ?_)
  simp only [← Finset.sum_mul]
  ring

end Integral

end SeibergWitten.VortexPosition
