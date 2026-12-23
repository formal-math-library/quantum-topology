/-
The curvature and the stress of solutions, also near the zeros of the field.
-/
import Canon.Lemmas.Manifold.SmoothFamilyIntegral
import Canon.Lemmas.SeibergWitten.LargeField.VacuumExcess

/-!
# Solutions and vacua near the zeros of a field

Off the zeros of a field the curvature of a solution exceeds that of the vacua nowhere along the
field, in the mean, and its stress is nearly theirs.  This holds on the whole manifold for one-forms
that vanish at the zeros, and for changes of the metric that are multiples of it there.

## Main results

* `SeibergWitten.LargeField.exists_le_integral_sub_starCurvature_of_eq_zero`: the curvature.
* `SeibergWitten.LargeField.exists_abs_integral_stress_sub_le_of_eq`: the stress.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ}

/-- **The curvature of a solution** exceeds that of the vacua nowhere along the field, in the mean
and up to small errors, if the one-form vanishes at the zeros of the field. -/
theorem exists_le_integral_sub_starCurvature_of_eq_zero (hE : IsFrameFamily e)
    (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
    (hv : IsSmoothFunctionFamily v)
    (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0) (hM : IsCompact M)
    (hvol : ∃ C, ∀ w ∈ M, ∀ ε > 0,
      (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ 2)
    {A : W → Y → Fin 3 → ℝ} {τ : W → Y → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ w, IsVacuumData (he w) (u w) (v w) (A w) (τ w)) {B : ℝ}
    (hAi : ∀ w ∈ M, Integrable (A w) (frameVolume (e w)))
    (hAB : ∀ w ∈ M, ∫ y, ‖A w y‖ ∂frameVolume (e w) ≤ B) {Z : Set Y} (hZ : IsClosed Z)
    (hZv : ∀ w ∈ M, ∀ y, v w y = 0 → y ∈ Z) {η : W → Y → Fin 3 → ℝ}
    (hη : IsSmoothFunctionFamily η) (hηv : ∀ w ∈ M, ∀ y, 0 ≤ η w y ⬝ᵥ v w y)
    (hη0 : ∀ w ∈ M, ∀ y ∈ Z, η w y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      -(ε * (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
          ∂frameVolume (e w) + 1)) ≤
        ∫ y, η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y) ∂frameVolume (e w) := by
  -- the form is small near the zeros
  set δ := ε / (6 * (|B| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : ∀ᶠ y in 𝓝ˢ Z, ∀ w ∈ M, ‖η w y‖ < δ := by
    refine eventually_nhdsSet_iff_forall.2 fun y hy =>
      hM.eventually_forall_of_forall_eventually fun w hw => ?_
    have h2 : Continuous fun p : W × Y => ‖η p.1 p.2‖ := hη.continuous.norm
    have h3 := (h2.comp continuous_swap).continuousAt (x := (y, w))
    refine (h3.eventually_lt_const ?_)
    simpa [hη0 w hw y hy] using hδ0
  obtain ⟨U, hU, hZU, hUδ⟩ := mem_nhdsSet_iff_exists.1 h1
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hZ
    (hU.interior_eq.symm ▸ hZU)
  have hfs : ContMDiff ((𝓘(ℝ, W)).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : W × Y => f p.2 :=
    f.contMDiff.comp contMDiff_snd
  have hK0 : ∀ w ∈ M, ∀ y ∈ closure {y | f y ≠ 1}, v w y ≠ 0 := fun w hw y hy h2 =>
    (mem_closure_iff_frequently.1 hy) ((eventually_nhdsSet_iff_forall.1 hf1 y (hZv w hw y h2)).mono
      fun z hz hz' => hz' hz)
  obtain ⟨C, hC0, hC⟩ := exists_le_integral_sub_starCurvature hE hdir hn hv hv0 hM hvol
    isClosed_closure.isCompact hK0 hA (η := fun w y => (1 - f y) • η w y)
    ((contMDiff_const.sub hfs).smul hη) (fun w y hy => by
      rw [not_not.1 fun h => hy (subset_closure h), sub_self, zero_smul]) fun w hw y => by
      rw [smul_dotProduct]
      exact mul_nonneg (sub_nonneg.2 (hf y).2) (hηv w hw y)
  refine ⟨max C ((2 * C / ε) ^ 2), lt_max_of_lt_left hC0, fun w hw r hr x hx => ?_⟩
  have h2 := hC w hw r ((le_max_left _ _).trans hr) x hx
  have hr0 : 0 < r := hC0.trans_le ((le_max_left _ _).trans hr)
  set I := ∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ ∂frameVolume (e w)
  have hI : 0 ≤ I := integral_nonneg fun y => by positivity
  have h3 : C / √r ≤ ε / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hr0), ← div_le_iff₀' (by positivity)]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) ((le_max_right _ _).trans hr))
    field_simp
  have h4 (y : Y) : ‖starCurvature (he w) (u w) x.1 y‖ =
      r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ := by
    rw [show starCurvature (he w) (u w) x.1 y =
      r • (spinorVector (direction (he w) (u w) y) (x.2 y) - v w y) from funext fun k => by
        simpa using (isPath_const_iff.1 hx).2.1 y k, norm_smul, Real.norm_of_nonneg hr0.le]
  have h5 : Continuous (starCurvature (he w) (u w) x.1) := ((hE.starCurvature hdir
    (isSmoothFunctionFamily_const (isPath_const_iff.1 hx).1.1)).contMDiff w).continuous
  have hF : Integrable (starCurvature (he w) (u w) x.1) (frameVolume (e w)) := .of_eval fun k =>
    integrable_frameVolume (he w) ((continuous_apply k).comp h5)
  have hD : Integrable (fun y => A w y - starCurvature (he w) (u w) x.1 y) (frameVolume (e w)) :=
    (hAi w hw).sub hF
  have hη1 := (hη.contMDiff w).continuous
  have h6 : Integrable (fun y => r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖)
      (frameVolume (e w)) := hF.norm.congr (ae_of_all _ h4)
  have h7 : Continuous fun y => (1 - f y) • η w y :=
    (continuous_const.sub f.contMDiff.continuous).smul hη1
  have h8 : ∫ y, (1 - f y) • η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y)
      ∂frameVolume (e w) - ∫ y, η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y)
        ∂frameVolume (e w) ≤ 3 * δ * (B + I) := by
    rw [← integral_sub (integrable_dotProduct h7 hD) (integrable_dotProduct hη1 hD)]
    refine (integral_mono (g := fun y => 3 * δ * (‖A w y‖ +
      r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖))
      ((integrable_dotProduct h7 hD).sub (integrable_dotProduct hη1 hD))
      (((hAi w hw).norm.add h6).const_mul (3 * δ)) fun y => ?_).trans ?_
    · have h9 : ‖f y • η w y‖ ≤ δ := by
        by_cases hy : y ∈ U
        · rw [norm_smul, Real.norm_of_nonneg (hf y).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hf y).2).trans (hUδ hy w hw).le
        · rw [hf0 y hy, zero_smul, norm_zero]
          exact hδ0.le
      have h10 := abs_dotProduct_le (f y • η w y) (A w y - starCurvature (he w) (u w) x.1 y)
      have h11 := mul_le_mul h9 (norm_sub_le (A w y) (starCurvature (he w) (u w) x.1 y))
        (norm_nonneg _) hδ0.le
      rw [h4] at h11
      rw [Pi.sub_apply, ← sub_dotProduct, sub_smul, one_smul, sub_sub_cancel_left, neg_dotProduct]
      linarith [neg_abs_le (f y • η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y))]
    · rw [integral_const_mul, integral_add (hAi w hw).norm h6]
      exact mul_le_mul_of_nonneg_left (by linarith [hAB w hw]) (by positivity)
  have h9 : 3 * δ * (|B| + 1) = ε / 2 := by
    rw [hδ]
    field_simp
    norm_num
  nlinarith [mul_le_mul_of_nonneg_right h3 (add_nonneg hI zero_le_one), le_abs_self B, abs_nonneg B,
    mul_nonneg (mul_nonneg hδ0.le hI) (abs_nonneg B)]

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A harmonic spinor has no trace. -/
private theorem sum_inner_eq_zero {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {a : Fin 3 → ℝ} {φ : ℍ[ℝ]} {dφ : Fin 3 → ℍ[ℝ]} {y : Y}
    (h : dirac he u y a φ dφ = 0) :
    ∑ j, ⟪φ, imQ (Pi.single j 1) * spinorDeriv he u y a φ dφ j⟫ = 0 := by
  rw [dirac] at h
  simp only [clifford] at h
  rw [← inner_sum, h, inner_zero_right]

/-- **The stress of a solution** is nearly that of the vacua, in the mean, also near the zeros of
the field, if only the trace matters there. -/
theorem exists_abs_integral_stress_sub_le_of_eq (hE : IsFrameFamily e)
    (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
    (hv : IsSmoothFunctionFamily v)
    (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0) (hM : IsCompact M)
    (hvol : ∃ C, ∀ w ∈ M, ∀ ε > 0,
      (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ 2)
    {A : W → Y → Fin 3 → ℝ} {τ : W → Y → Fin 3 → Fin 3 → ℝ}
    (hA : ∀ w, IsVacuumData (he w) (u w) (v w) (A w) (τ w))
    (hτ : ∀ w ∈ M, ∀ y, v w y ≠ 0 →
      (∃ x, IsVacuumAt (he w) (u w) (v w) x y) ∧ ContinuousAt (τ w) y)
    (hvae : ∀ w ∈ M, ∀ᵐ y ∂frameVolume (e w), v w y ≠ 0) {Z : Set Y} (hZ : IsClosed Z)
    (hZv : ∀ w ∈ M, ∀ y, v w y = 0 → y ∈ Z) {S : W → Y → Fin 3 → Fin 3 → ℝ}
    (hS : IsSmoothFunctionFamily S)
    (hSZ : ∀ᶠ y in 𝓝ˢ Z, ∀ w, ∃ σ : ℝ, ∀ j k, S w y j k = if j = k then σ else 0) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      |∫ y, ∑ j, ∑ k, S w y j k * ⟪x.2 y, imQ (Pi.single k 1) * spinorDeriv (he w) (u w) y (x.1 y)
          (x.2 y) (fun i => frameDeriv (e w) i x.2 y) j⟫ ∂frameVolume (e w) -
        ∫ y, ∑ j, ∑ k, S w y j k * τ w y j k ∂frameVolume (e w)| ≤
        C / r * (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
          ∂frameVolume (e w) + 1) := by
  obtain ⟨U, hU, hZU, hUS⟩ := mem_nhdsSet_iff_exists.1 hSZ
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hZ
    (hU.interior_eq.symm ▸ hZU)
  have hfs : ContMDiff ((𝓘(ℝ, W)).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : W × Y => f p.2 :=
    f.contMDiff.comp contMDiff_snd
  have hK0 : ∀ w ∈ M, ∀ y ∈ closure {y | f y ≠ 1}, v w y ≠ 0 := fun w hw y hy h2 =>
    (mem_closure_iff_frequently.1 hy) ((eventually_nhdsSet_iff_forall.1 hf1 y (hZv w hw y h2)).mono
      fun z hz hz' => hz' hz)
  have hT : IsSmoothFunctionFamily fun w y => (1 - f y) • S w y := (contMDiff_const.sub hfs).smul hS
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_stress_sub_le hE hdir hn hv hv0 hM
    isClosed_closure.isCompact hK0 hvol hA hT fun w y hy => by
      rw [not_not.1 fun h => hy (subset_closure h), sub_self, zero_smul]
  refine ⟨C, hC0, fun w hw r hr x hx => (hC w hw r hr x hx).trans' (le_of_eq (congrArg abs ?_))⟩
  -- only the trace matters near the zeros
  have h1 {q : Fin 3 → Fin 3 → ℝ} (hq : ∑ j, q j j = 0) (y : Y) :
      ∑ j, ∑ k, S w y j k * q j k = ∑ j, ∑ k, ((1 - f y) • S w y) j k * q j k := by
    by_cases hy : y ∈ U
    · obtain ⟨σ, hσ⟩ := hUS hy w
      have h2 (c : ℝ) : ∑ j, ∑ k, (c * S w y j k) * q j k = 0 := by
        simp only [hσ]
        simp [← Finset.mul_sum, hq, mul_assoc]
      simpa using (h2 1).trans (h2 (1 - f y)).symm
    · rw [hf0 y hy, sub_zero, one_smul]
  have hx1 := isPath_const_iff.1 hx
  have h2 : ∀ᵐ y ∂frameVolume (e w), ∑ j, τ w y j j = 0 := (hvae w hw).mono fun y hy => by
    obtain ⟨z, hz⟩ := (hτ w hw y hy).1
    simp only [← (hA w).inner_eq hy hz]
    exact sum_inner_eq_zero hz.dirac_eq_zero.self_of_nhds
  have hT1 (j k : Fin 3) : Continuous fun y => ((1 - f y) • S w y) j k :=
    (continuous_apply k).comp ((continuous_apply j).comp (hT.contMDiff w).continuous)
  have h3 : Continuous fun y => ∑ j, ∑ k, ((1 - f y) • S w y) j k * τ w y j k := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ closure {y | f y ≠ 1}
    · exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
        (hT1 j k).continuousAt.mul (continuousAt_pi.1 (continuousAt_pi.1
          (hτ w hw y (hK0 w hw y hy)).2 j) k)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      simp [not_not.1 fun h => hz (subset_closure h)]
  have h4 : Continuous fun y => ∑ j, ∑ k, ((1 - f y) • S w y) j k * ⟪x.2 y, imQ (Pi.single k 1) *
      spinorDeriv (he w) (u w) y (x.1 y) (x.2 y) (fun i => frameDeriv (e w) i x.2 y) j⟫ :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => (hT1 j k).mul
      (hx1.1.2.continuous.inner (continuous_const.mul ((hE.spinorDeriv hdir
        (isSmoothFunctionFamily_const hx1.1.1) (isSmoothFunctionFamily_const hx1.1.2) j).contMDiff
          w).continuous))
  rw [integral_congr_ae (ae_of_all _ fun y => h1 (sum_inner_eq_zero (hx1.2.2 y)) y),
    integral_congr_ae (h2.mono fun y hy => h1 hy y),
    ← integral_sub (integrable_frameVolume (he w) h4) (integrable_frameVolume (he w) h3)]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]

end SeibergWitten.LargeField
