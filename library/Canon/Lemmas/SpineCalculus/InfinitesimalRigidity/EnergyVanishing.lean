/-
The least energy of an equivariant map is zero.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.KernelLimit
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.KernelMass

/-!
# The vanishing of the energy

The defect against the kernel, integrated over the centres in a fundamental set, is a positive
multiple of the energy.  Along a minimising sequence it is at most zero in the limit, so the
energies tend to zero.

## Main results

* `SpineCalculus.InfinitesimalRigidity.IsMinimising.energy_le_one_div`: the `n`th energy of a
  minimising sequence is at most `1 / (n + 1)`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}

/-- A function of a point, kept at the centres within distance ten of it. -/
def nearby (φ : UpperHalfSpace → ℝ) (p x : UpperHalfSpace) : ℝ :=
  (closedBall p 10).indicator φ x

/-- An invariant function integrable over the fundamental set is integrable against the nearby
pairs, with integral the volume of the ball times its own. -/
theorem integrable_uncurry_nearby (h : IsUnfolding Γ F) {φ : UpperHalfSpace → ℝ}
    (hφ : Continuous φ) (hinv : ∀ (γ : Γ) x, φ (γ • x) = φ x)
    (hi : IntegrableOn φ F) (o : UpperHalfSpace) :
    Integrable (Function.uncurry (nearby φ)) ((volume.restrict F).prod volume) ∧
      ∫ p in F, ∫ x, nearby φ p x = (volume (closedBall o 10)).toReal * ∫ x in F, φ x := by
  have hm : Measurable (Function.uncurry (nearby φ)) := by
    have hS : IsClosed {u : UpperHalfSpace × UpperHalfSpace | dist u.2 u.1 ≤ 10} :=
      isClosed_le (by fun_prop) continuous_const
    have : Function.uncurry (nearby φ) =
        {u : UpperHalfSpace × UpperHalfSpace | dist u.2 u.1 ≤ 10}.indicator fun u => φ u.2 := by
      funext u
      by_cases hu : dist u.2 u.1 ≤ 10 <;> simp [nearby, Function.uncurry, hu]
    rw [this]
    exact (hφ.comp continuous_snd).measurable.indicator hS.measurableSet
  have hinv' : ∀ (γ : Γ) p q, nearby φ (γ • p) (γ • q) = nearby φ p q := by
    intro γ p q
    have hd : dist (γ • q) (γ • p) = dist q p := γ.1.dist_eq q p
    by_cases hq : dist q p ≤ 10 <;> simp [nearby, hq, hd, hinv]
  have hsym : ∀ p x, nearby φ p x = (closedBall x 10).indicator (fun _ => φ x) p := by
    intro p x
    by_cases hq : dist x p ≤ 10 <;> simp [nearby, hq, dist_comm p x]
  have hfin : ∫⁻ p in F, ∫⁻ x, ‖nearby φ p x‖ₑ ≠ ⊤ := by
    rw [h.lintegral_swap (G := fun p q => ‖nearby φ p q‖ₑ) hm.enorm
      fun γ p q => by rw [hinv']]
    simp only [hsym, enorm_indicator_eq_indicator_enorm, lintegral_indicator_const
      measurableSet_closedBall, volume_closedBall_eq _ o]
    rw [lintegral_mul_const _ hφ.measurable.enorm]
    exact ENNReal.mul_ne_top hi.2.ne (isCompact_closedBall o 10).measure_lt_top.ne
  refine ⟨⟨hm.aestronglyMeasurable, lt_top_iff_ne_top.2 (by
    rw [lintegral_prod _ hm.enorm.aemeasurable]; exact hfin)⟩, ?_⟩
  rw [h.integral_swap hm hinv' hfin, ← integral_const_mul]
  refine setIntegral_congr_fun h.measurableSet fun x _ => ?_
  show ∫ p, nearby φ p x = _
  simp only [hsym, integral_indicator measurableSet_closedBall, setIntegral_const,
    volume_closedBall_eq _ o, measureReal_def, smul_eq_mul]

/-- The integrand of the defect against the kernel, on the space. -/
def defectDensity (f : ℂ × ℝ → Fin 3 → ℂ) (p x : UpperHalfSpace) : ℝ :=
  pairKernel (coords p) (coords x) * energyPair f f (coords x) +
    fluxPair f (pairKernel (coords p)) (coords x)

/-- The defect against the kernel is the integral of its density. -/
theorem kernelDefect_eq_integral (f : ℂ × ℝ → Fin 3 → ℂ) (p : UpperHalfSpace) :
    kernelDefect (frameField f) (coords p) = ∫ x, defectDensity f p x := by
  rw [show (fun x => defectDensity f p x) = fun x => (fun y => pairKernel (coords p) y *
      tripleNormSq (frameField f y) + fluxGrad (frameField f) (pairKernel (coords p)) y)
        (coords x) from rfl, integral_comp_coords (fun y => pairKernel (coords p) y *
      tripleNormSq (frameField f y) + fluxGrad (frameField f) (pairKernel (coords p)) y),
    kernelDefect]
  refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet
    fun y _ => ?_
  simp [div_eq_inv_mul]

/-- The density of the defect is continuous. -/
theorem continuous_defectDensity {f : ℂ × ℝ → Fin 3 → ℂ}
    (hf : ContDiffOn ℝ 2 f {y | 0 < y.2}) :
    Continuous (Function.uncurry (defectDensity f)) := by
  have ha : Continuous fun u : UpperHalfSpace × UpperHalfSpace => frameField f (coords u.2) :=
    (contDiffOn_frameField hf).continuousOn.comp_continuous
      (continuous_coords.comp continuous_snd) fun u => u.2.t_pos
  show Continuous fun u : UpperHalfSpace × UpperHalfSpace =>
    pairKernel (coords u.1) (coords u.2) * energyPair f f (coords u.2) +
      ∑ i, flux (frameField f (coords u.2)) (frameField f (coords u.2)) i *
        fderiv ℝ (pairKernel (coords u.1)) (coords u.2) ((coords u.2).2 • tangentBasis i)
  refine (continuous_pairKernel_coords.mul ((continuous_energyPair hf hf).comp continuous_snd)).add
    (continuous_finsetSum Finset.univ fun i _ => ?_)
  exact ((continuous_flux i).comp ha).mul (continuous_fderiv_pairKernel_coords.clm_apply
    ((continuous_snd.comp (continuous_coords.comp continuous_snd)).smul continuous_const))

/-- The density of the defect is invariant under the group. -/
theorem defectDensity_smul (hL : IsLift L) {f : ℂ × ℝ → Fin 3 → ℂ} (hf : IsEquivariant L c f)
    (γ : Γ) (p x : UpperHalfSpace) :
    defectDensity f (γ • p) (γ • x) = defectDensity f p x := by
  have hk : ∀ q, pairKernel (coords (γ • p)) (coords (γ • q)) =
      pairKernel (coords p) (coords q) := fun q => pairKernel_isometry γ.1 p q
  simp only [defectDensity]
  rw [hk, hf.energyPair_smul hL hf]
  exact congrArg _ (hf.fluxPair_smul hL γ x
    ((contDiff_pairKernel (o := coords (γ • p)) (γ • p).t_pos).differentiable (by simp)
      ).differentiableAt hk)

/-- The density of the defect is bounded by the energy density near the centre, and the difference
of two by the energy densities with a free parameter. -/
theorem exists_abs_defectDensity_le : ∃ C, 0 ≤ C ∧
    (∀ f p x, |defectDensity f p x| ≤ C * nearby (fun x => energyPair f f (coords x)) p x) ∧
    ∀ f g : ℂ × ℝ → Fin 3 → ℂ, ∀ p x, DifferentiableAt ℝ f (coords x) →
      DifferentiableAt ℝ g (coords x) → ∀ l : ℝ, 0 < l →
        |defectDensity f p x - defectDensity g p x| ≤ C * nearby (fun x =>
          l * energyPair (f + (-1 : ℝ) • g) (f + (-1 : ℝ) • g) (coords x) +
            (energyPair f f (coords x) + energyPair g g (coords x)) / l) p x := by
  obtain ⟨P, hP0, hP⟩ := exists_abs_defect_sub_le
  have hfar : ∀ f (p x : UpperHalfSpace), 10 < dist x p → defectDensity f p x = 0 :=
    fun f p x hx => by
      simp [defectDensity, pairKernel_eq_zero_of_dist hx, fluxPair_eq_fluxGrad, fluxGrad,
        fderiv_pairKernel_eq_zero_of_dist hx]
  refine ⟨2 * P, by positivity, fun f p x => ?_, fun f g p x hdf hdg l hl => ?_⟩
  · by_cases hx : dist x p ≤ 10
    swap
    · simp [hfar f p x (not_le.1 hx), nearby, hx]
    rw [nearby, indicator_of_mem (mem_closedBall.2 hx)]
    have := hP _ _ p.t_pos x.t_pos (frameField f (coords x)) 0 1 one_pos
    simp only [sub_zero, norm_zero, one_mul, div_one, zero_pow two_ne_zero, add_zero,
      show tripleNormSq 0 = 0 by simp [tripleNormSq, frobInner],
      show ∀ i, flux 0 0 i = 0 from fun i => by
        simp [flux, fluxForm, symTrace, symAct, bracket, frobInner]] at this
    refine this.trans ?_
    have he : ‖frameField f (coords x)‖ ^ 2 ≤ energyPair f f (coords x) :=
      norm_sq_le_tripleNormSq _
    nlinarith [mul_le_mul_of_nonneg_left he hP0]
  · by_cases hx : dist x p ≤ 10
    swap
    · simp [hfar f p x (not_le.1 hx), hfar g p x (not_le.1 hx), nearby, hx]
    rw [nearby, indicator_of_mem (mem_closedBall.2 hx)]
    set a := frameField f (coords x)
    set b := frameField g (coords x)
    have hd : ‖a - b‖ ^ 2 ≤ energyPair (f + (-1 : ℝ) • g) (f + (-1 : ℝ) • g) (coords x) := by
      refine le_trans (le_of_eq ?_) (norm_sq_le_tripleNormSq _)
      rw [frameField_add_smul hdf hdg, neg_one_smul, sub_eq_add_neg]
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ energyPair f f (coords x) + energyPair g g (coords x) :=
      add_le_add (norm_sq_le_tripleNormSq _) (norm_sq_le_tripleNormSq _)
    have he := add_le_add (mul_le_mul_of_nonneg_left hd hl.le)
      (div_le_div_of_nonneg_right hab hl.le)
    have h0 : 0 ≤ l * ‖a - b‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) / l := by positivity
    calc |defectDensity f p x - defectDensity g p x|
        = |pairKernel (coords p) (coords x) * (tripleNormSq a - tripleNormSq b) +
            ∑ i, (flux a a i - flux b b i) *
              fderiv ℝ (pairKernel (coords p)) (coords x) ((coords x).2 • tangentBasis i)| := by
          simp only [defectDensity, fluxPair_eq_fluxGrad, fluxGrad, sub_mul,
            Finset.sum_sub_distrib]
          refine congrArg _ ?_
          show _ * tripleNormSq a + _ - (_ * tripleNormSq b + _) = _
          ring
      _ ≤ P * (l * ‖a - b‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) / l) := hP _ _ p.t_pos x.t_pos a b l hl
      _ ≤ 2 * P * _ := mul_le_mul (by linarith) he h0 (by positivity)

/-- The defect integrates over the centres to the mass of the kernel times the energy. -/
theorem integral_kernelDefect (hL : IsLift L) (h : IsUnfolding Γ F) {f : ℂ × ℝ → Fin 3 → ℂ}
    (hf : IsEquivariant L c f) (hfE : energy F f ≠ ⊤) (o : UpperHalfSpace) :
    IntegrableOn (fun p => kernelDefect (frameField f) (coords p)) F ∧
      ∫ p in F, kernelDefect (frameField f) (coords p) =
        (∫ p : UpperHalfSpace, pairKernel (coords p) (coords o)) * (energy F f).toReal := by
  obtain ⟨C, hC0, hC, -⟩ := exists_abs_defectDensity_le
  set φ : UpperHalfSpace → ℝ := fun x => energyPair f f (coords x)
  have hm := (continuous_defectDensity hf.contDiffOn).measurable
  obtain ⟨hn, -⟩ := integrable_uncurry_nearby h (continuous_energyPair hf.contDiffOn hf.contDiffOn)
    (fun γ x => hf.energyPair_smul hL hf γ x)
    (integrableOn_energyPair hf.contDiffOn hf.contDiffOn hfE hfE) o
  have hi : Integrable (Function.uncurry (defectDensity f)) ((volume.restrict F).prod volume) :=
    (hn.const_mul C).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun u => hC f u.1 u.2)
  have hfin : ∫⁻ p in F, ∫⁻ x, ‖defectDensity f p x‖ₑ ≠ ⊤ := by
    have h2 : ∫⁻ u, ‖Function.uncurry (defectDensity f) u‖ₑ
        ∂((volume.restrict F).prod volume) < ⊤ := hi.2
    rw [lintegral_prod _ hm.enorm.aemeasurable] at h2
    exact h2.ne
  simp only [kernelDefect_eq_integral]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [h.integral_swap hm (fun γ p x => defectDensity_smul hL hf γ p x) hfin,
    toReal_energy hf.contDiffOn hfE, energyInner, ← integral_const_mul]
  refine setIntegral_congr_fun h.measurableSet fun x _ => ?_
  have hd : ∀ i, Integrable fun p : UpperHalfSpace =>
      fderiv ℝ (pairKernel (coords p)) (coords x) ((coords x).2 • tangentBasis i) := fun i =>
    (integrable_fderiv_pairKernel x).apply_continuousLinearMap _
  show ∫ p, defectDensity f p x = _
  simp only [defectDensity, fluxPair_eq_fluxGrad, fluxGrad]
  rw [integral_add ((integrable_pairKernel x).mul_const _)
    (integrable_finsetSum _ fun i _ => (hd i).const_mul _), integral_mul_const,
    integral_finsetSum _ fun i _ => (hd i).const_mul _]
  simp only [integral_const_mul,
    ← ContinuousLinearMap.integral_apply (integrable_fderiv_pairKernel x),
    integral_fderiv_pairKernel_eq_zero, zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  simp only [pairKernel_comm (coords _) (coords x), pairKernel_comm (coords _) (coords o)]
  exact integral_pairKernel_coords_eq x o

namespace IsMinimising

variable {u : ℕ → ℂ × ℝ → Fin 3 → ℂ} (hu : IsMinimising F L c u) (hL : IsLift L)
  (h : IsUnfolding Γ F)
include hu hL h

/-- **Vanishing**: the least energy of an equivariant map is zero. -/
theorem energy_le_one_div (n : ℕ) : (energy F (u n)).toReal ≤ 1 / (n + 1) := by
  set o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  set c₀ := ∫ p : UpperHalfSpace, pairKernel (coords p) (coords o)
  have hc₀ : 0 < c₀ := integral_pairKernel_pos o
  set V := (volume (closedBall o 10)).toReal
  set M := (energy F (u 0)).toReal + 1
  set J : ℕ → UpperHalfSpace → ℝ := fun k p => kernelDefect (frameField (u k)) (coords p)
  obtain ⟨C, hC0, hCb, hC⟩ := exists_abs_defectDensity_le
  have hJ : ∀ k, IntegrableOn (J k) F ∧ ∫ p in F, J k p = c₀ * (energy F (u k)).toReal := fun k =>
    integral_kernelDefect hL h (hu.isEquivariant k) (hu.energy_ne_top k) o
  refine le_of_forall_pos_le_add fun ε hε => ?_
  suffices hlim : ∀ᶠ k in atTop, c₀ * (energy F (u k)).toReal ≤ c₀ * ε by
    obtain ⟨k, hk⟩ := hlim.exists
    exact (hu.energy_le n _ (hu.isEquivariant k) (hu.energy_ne_top k)).trans
      ((add_le_add_left (le_of_mul_le_mul_left hk hc₀) _).trans_eq (add_comm _ _))
  set l : ℝ := (8 * C * V * M + 1) / (c₀ * ε)
  have hM0 : 0 ≤ M := by positivity
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hl : 0 < l := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (16 * C * V * l / (c₀ * ε))
  have hmin : Tendsto (fun k => ∫ p in F, min (max (J k p) 0) (max (J m p) 0)) atTop (𝓝 0) := by
    suffices Tendsto (fun k => ∫ p in F, min (max (J k p) 0) (max (J m p) 0)) atTop
        (𝓝 (∫ _ in F, (0 : ℝ))) by simpa using this
    refine tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun p => max (J m p) 0)
        (fun k => ((hJ k).1.pos_part.inf (hJ m).1.pos_part).aestronglyMeasurable)
        (hJ m).1.pos_part (fun k => Eventually.of_forall fun p => ?_)
        (Eventually.of_forall fun p => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (le_max_right _ _))]
      exact min_le_right _ _
    · refine Metric.tendsto_atTop.2 fun δ hδ => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hu.eventually_kernelDefect_le hL h (o := coords p) p.t_pos (half_pos hδ))
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (le_min (le_max_right _ _) (le_max_right _ _))]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (max_le (hN k hk) (by positivity)))
        (half_lt_self hδ)
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * C * V * l / (c₀ * ε))
  filter_upwards [hmin.eventually (gt_mem_nhds (show (0 : ℝ) < c₀ * ε / 4 by positivity)),
    eventually_ge_atTop N] with k hk hkN
  set w := u k + (-1 : ℝ) • u m
  obtain ⟨hwE, hwle⟩ := hu.energy_sub_le k m
  have hw := (hu.isEquivariant k).add_smul (hu.isEquivariant m) (-1)
  set φ : UpperHalfSpace → ℝ := fun x => l * energyPair w w (coords x) +
    (energyPair (u k) (u k) (coords x) + energyPair (u m) (u m) (coords x)) / l
  have cd := fun j => (hu.isEquivariant j).contDiffOn
  have iw := integrableOn_energyPair hw.contDiffOn hw.contDiffOn hwE hwE
  have ij := fun j =>
    integrableOn_energyPair (cd j) (cd j) (hu.energy_ne_top j) (hu.energy_ne_top j)
  have ikm : IntegrableOn (fun x : UpperHalfSpace =>
      energyPair (u k) (u k) (coords x) + energyPair (u m) (u m) (coords x)) F := (ij k).add (ij m)
  have hφi : IntegrableOn φ F := (iw.const_mul l).add (ikm.div_const l)
  have hφc : Continuous φ := (continuous_const.mul (continuous_energyPair hw.contDiffOn
    hw.contDiffOn)).add (((continuous_energyPair (cd k) (cd k)).add
      (continuous_energyPair (cd m) (cd m))).div_const l)
  have hφinv : ∀ (γ : Γ) x, φ (γ • x) = φ x := fun γ x => by
    show l * energyPair w w (coords (γ • x)) + _ / l = _
    rw [hw.energyPair_smul hL hw, (hu.isEquivariant k).energyPair_smul hL (hu.isEquivariant k),
      (hu.isEquivariant m).energyPair_smul hL (hu.isEquivariant m)]
  obtain ⟨hn, hnI⟩ := integrable_uncurry_nearby h hφc hφinv hφi o
  have hsec : ∀ j p, Integrable fun x => defectDensity (u j) p x := fun j p =>
    ((continuous_defectDensity (cd j)).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall p 10) fun x hx => by
        have := hCb (u j) p x
        rw [nearby, indicator_of_notMem hx, mul_zero, abs_nonpos_iff] at this
        exact this)
  have hdiff : ∫ p in F, |J k p - J m p| ≤ C * (V * ∫ x in F, φ x) := by
    rw [← hnI, ← integral_const_mul]
    refine integral_mono_ae ((hJ k).1.sub (hJ m).1).abs (hn.integral_prod_left.const_mul C) ?_
    filter_upwards [hn.prod_right_ae] with p hp
    simp only [J, kernelDefect_eq_integral]
    rw [← integral_sub (hsec k p) (hsec m p), ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hp.const_mul C) (Eventually.of_forall fun x =>
      hC (u k) (u m) p x ((hu.isEquivariant k).differentiableAt x.t_pos)
        ((hu.isEquivariant m).differentiableAt x.t_pos) l hl)
  have hφle : ∫ x in F, φ x ≤ l * (2 / (k + 1) + 2 / (m + 1)) + 2 * M / l := by
    rw [integral_add (iw.const_mul l) (ikm.div_const l), integral_const_mul, integral_div,
      integral_add (ij k) (ij m)]
    have e : ∀ j, ∫ x in F, energyPair (u j) (u j) (coords x) ≤ M := fun j => by
      rw [← energyInner, ← toReal_energy (cd j) (hu.energy_ne_top j)]
      exact hu.energy_le_succ j
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hl.le)
      (div_le_div_of_nonneg_right ((add_le_add (e k) (e m)).trans_eq (by ring)) hl.le)
    rw [← energyInner, ← toReal_energy hw.contDiffOn hwE]
    exact hwle
  have hJle : ∫ p in F, J k p ≤
      (∫ p in F, min (max (J k p) 0) (max (J m p) 0)) + ∫ p in F, |J k p - J m p| := by
    have hmi : IntegrableOn (fun p => min (max (J k p) 0) (max (J m p) 0)) F :=
      (hJ k).1.pos_part.inf (hJ m).1.pos_part
    have hdi : IntegrableOn (fun p => |J k p - J m p|) F := ((hJ k).1.sub (hJ m).1).abs
    rw [← integral_add hmi hdi]
    refine integral_mono (hJ k).1 (hmi.add hdi) fun p => ?_
    show J k p ≤ min (max (J k p) 0) (max (J m p) 0) + |J k p - J m p|
    rcases le_total (max (J k p) 0) (max (J m p) 0) with h1 | h1
    · rw [min_eq_left h1]
      linarith [le_max_left (J k p) 0, abs_nonneg (J k p - J m p)]
    · rw [min_eq_right h1]
      linarith [le_max_left (J m p) 0, le_abs_self (J k p - J m p)]
  rw [← (hJ k).2]
  have e1 : C * V * (2 * M / l) ≤ c₀ * ε / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    calc C * V * (2 * M) ≤ (8 * C * V * M + 1) / 4 := by linarith
      _ = c₀ * ε / 4 * l := by simp only [l]; field_simp
  have e2 : ∀ j : ℕ, 16 * C * V * l / (c₀ * ε) < j → C * V * (l * (2 / (j + 1))) ≤ c₀ * ε / 8 := by
    intro j hj
    rw [div_lt_iff₀ (by positivity)] at hj
    rw [show C * V * (l * (2 / ((j : ℝ) + 1))) = 2 * C * V * l / (j + 1) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have f1 := e2 k (lt_of_lt_of_le hN (by exact_mod_cast hkN))
  have f2 := e2 m hm
  have hφ' := mul_le_mul_of_nonneg_left hφle (mul_nonneg hC0 hV0)
  linarith [mul_pos hc₀ hε]

end IsMinimising

end SpineCalculus.InfinitesimalRigidity

end
