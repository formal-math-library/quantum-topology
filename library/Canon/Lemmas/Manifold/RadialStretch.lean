/-
Stretches of the first coordinate of a product of two planes along the rays.
-/
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Norm

/-!
# Radial stretches of a plane

For an increasing profile `h` that is linear near `0` the map `w ↦ (h ‖w‖ / ‖w‖) w` of the plane
is smooth, carries round discs onto round discs and preserves the orientation.  A profile that
fixes a neighbourhood of `0` and everything from `L < 2` on is the last stage of a family of
diffeomorphisms of `ℂ × ℂ`, supported in the product of the discs of radii `2` and `1`, which
stretches the first coordinate over a given smaller disc of the second.

## Main results

* `Manifold.exists_stretchProfile`: profiles that move `δ` beyond `a`.
* `Manifold.exists_supportedFamily_stretch`: the family.
* `Manifold.exists_fderiv_stretch`: the differential keeps the sign of pairs of vectors.
* `Manifold.image_closedBall_stretch`: the images of discs.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Manifold

/-- A smooth increasing profile which is the identity near and below `0` and from `L` on and
takes `δ` to at least `a < L`. -/
theorem exists_stretchProfile {δ L a : ℝ} (hδ : 0 < δ) (hδa : δ < a) (haL : a < L) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ (∃ s₀ > 0, ∀ s ≤ s₀, h s = s) ∧
      (∀ s, L ≤ s → h s = s) ∧ a ≤ h δ := by
  have hL : 0 < L := hδ.trans (hδa.trans haL)
  obtain ⟨μ, hμs, hμd, hμ0, hμ2, hμa⟩ := exists_pushProfile (x₀ := δ / (2 * L)) (x₁ := δ / L)
    (a := a / L) (x₂ := 1) (div_lt_div_of_pos_left hδ hL
        (lt_mul_of_one_lt_left (hδ.trans_le (hδa.le.trans haL.le)) one_lt_two))
    (div_lt_div_of_pos_right hδa hL) ((div_lt_one hL).2 haL) le_rfl (by positivity)
  have hd : ∀ s, HasDerivAt (fun s => L * μ (s / L)) (deriv μ (s / L)) s := fun s => by
    have h := (((hμs.differentiable (by simp)) (s / L)).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const L)).const_mul L
    refine h.congr_deriv ?_
    field_simp
  refine ⟨fun s => L * μ (s / L), contDiff_const.mul (hμs.comp (contDiff_id.div_const L)),
    fun s => by rw [(hd s).deriv]; exact hμd _, ⟨δ / 2, half_pos hδ, fun s hs => ?_⟩,
    fun s hs => ?_, ?_⟩
  · have : s / L ≤ δ / (2 * L) := by
      rw [div_le_div_iff₀ hL (mul_pos zero_lt_two (hδ.trans_le (hδa.le.trans haL.le)))]
      nlinarith
    simp only [hμ0 _ this]
    field_simp
  · simp only [hμ2 _ ((one_le_div hL).2 hs)]
    field_simp
  · have := mul_le_mul_of_nonneg_left (hμa (δ / L) le_rfl) hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at this

/-- **A stretch of the first coordinate.**  The family is supported in the product of the discs of
radii `2` and `1`, moves only along the rays of the first coordinate, and at time `1` stretches it
by `h` wherever the second coordinate has norm at most `R`. -/
theorem exists_supportedFamily_stretch {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ s, 0 < deriv h s)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (h0 : ∀ s ≤ s₀, h s = s) {L : ℝ} (hL : L < 2)
    (hhL : ∀ s, L ≤ s → h s = s) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, IsSupportedFamily (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1) Θ ∧
      (∀ u (q : ℂ × ℂ), (Θ u q).2 = q.2 ∧
        ∃ t ∈ Icc (0 : ℝ) 1, ‖(Θ u q).1‖ = ‖q.1‖ + t * (h ‖q.1‖ - ‖q.1‖)) ∧
      (∀ q : ℂ × ℂ, ‖q.2‖ ≤ R → Θ 1 q = (((h ‖q.1‖ / ‖q.1‖ : ℝ) : ℂ) * q.1, q.2)) ∧
      ∀ u (q : ℂ × ℂ), L ≤ ‖q.1‖ → Θ u q = q := by
  let μ : ℝ → ℝ → ℝ := fun t s => s + Real.smoothTransition t * (h s - s)
  have hμs : ContDiff ℝ ∞ (uncurry μ) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hh.comp contDiff_snd).sub contDiff_snd))
  have hμ0 : ∀ t, ∀ s ≤ s₀, μ t s = s := fun t s hs => by simp [μ, h0 s hs]
  have hμL : ∀ t s, L ≤ s → μ t s = s := fun t s hs => by simp [μ, hhL s hs]
  have hμd : ∀ t s, HasDerivAt (μ t) (1 + Real.smoothTransition t * (deriv h s - 1)) s :=
    fun t s => (hasDerivAt_id s).add
      ((((hh.differentiable (by simp)) s).hasDerivAt.sub (hasDerivAt_id s)).const_mul _)
  have hμp : ∀ t s, 0 < 1 + Real.smoothTransition t * (deriv h s - 1) := fun t s => by
    have h1 := Real.smoothTransition.nonneg t
    nlinarith [hd s, mul_nonneg h1 (hd s).le, Real.smoothTransition.le_one t]
  have hμm : ∀ t, StrictMono (μ t) := fun t => strictMono_of_hasDerivAt_pos (hμd t) (hμp t)
  have hμb : ∀ t, Bijective (μ t) := fun t => by
    refine ⟨(hμm t).injective,
      (continuous_iff_continuousAt.2 fun s => (hμd t s).continuousAt).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop L).mono fun s hs => (hμL t s hs).symm)
    · exact tendsto_id.congr' ((eventually_le_atBot s₀).mono fun s hs => (hμ0 t s hs).symm)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hμs hμb fun t s =>
    ⟨_, (hμd t s).hasFDerivAt_equiv (hμp t s).ne'⟩
  let ν : ℝ → ℝ → ℝ := fun t s => (G.symm (t, s)).2
  have hνμ : ∀ t s, ν t (μ t s) = s := fun t s => by
    show (G.symm (t, μ t s)).2 = s
    rw [← hG t s, Diffeomorph.symm_apply_apply]
  have hμν : ∀ t s, μ t (ν t s) = s := fun t s => by
    obtain ⟨z, rfl⟩ := (hμb t).2 s
    rw [hνμ]
  have hνs : ContDiff ℝ ∞ (uncurry ν) := by
    obtain ⟨g', hg', hgs'⟩ : ∃ g', (G.symm : ℝ × ℝ → ℝ × ℝ) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs'
    exact contDiff_snd.comp hgs'
  have hν0 : ∀ t, ∀ s ≤ s₀, ν t s = s := fun t s hs => by
    simpa [hμ0 t s hs] using hνμ t s
  have hμpos : ∀ t s, 0 < s → 0 < μ t s := fun t s hs => by
    simpa [hμ0 t 0 hs₀.le] using hμm t hs
  have hνpos : ∀ t s, 0 < s → 0 < ν t s := fun t s hs => (hμm t).lt_iff_lt.1 <| by
    rwa [hμν, hμ0 t 0 hs₀.le]
  -- the time, cut off in the second coordinate
  let χ : ContDiffBump (0 : ℂ) := ⟨R, (R + 1) / 2, hR, left_lt_add_div_two.2 hR1⟩
  let τ : ℝ → ℂ × ℂ → ℝ := fun u q => Real.smoothTransition u * χ q.2
  have hτs : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => τ p.1 p.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (χ.contDiff.comp (contDiff_snd.comp contDiff_snd))
  let along : (ℝ → ℝ → ℝ) → ℝ → ℂ × ℂ → ℂ × ℂ := fun ρ u q =>
    (radialAlong (‖·‖) (ρ (τ u q)) q.1, q.2)
  have halong : ∀ {ρ : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (uncurry ρ) → (∀ t, ∀ s ≤ s₀, ρ t s = s) →
      ContDiff ℝ ∞ (uncurry (along ρ)) := fun {ρ} hρ hρ0 => by
    have h := contDiff_radialAlong (E := ℂ) (p := (‖·‖)) (fun y hy => contDiffAt_norm ℝ hy)
      continuous_norm norm_zero (fun y => norm_eq_zero.1) hρ hs₀ hρ0
    exact (h.comp (hτs.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hsmul : ∀ s : ℝ, 0 ≤ s → ∀ y : ℂ, ‖s • y‖ = s * ‖y‖ := fun s hs y => by
    rw [norm_smul, Real.norm_of_nonneg hs]
  have hnorm : ∀ t (w : ℂ), ‖radialAlong (‖·‖) (μ t) w‖ = μ t ‖w‖ := fun t w =>
    apply_radialAlong (p := fun y : ℂ => ‖y‖) (fun _ => norm_nonneg _)
      (fun y => norm_eq_zero.1) hsmul (hμ0 t 0 hs₀.le) (hμpos t) w
  have hfix : ∀ (ρ : ℝ → ℝ) (w : ℂ), ρ ‖w‖ = ‖w‖ → radialAlong (‖·‖) ρ w = w := fun ρ w e => by
    simp [radialAlong, e]
  have hfixL : ∀ u (q : ℂ × ℂ), L ≤ ‖q.1‖ → along μ u q = q := fun u q hq =>
    Prod.ext (hfix _ _ (hμL _ _ hq)) rfl
  refine ⟨along μ, ⟨halong hμs hμ0, fun q => Prod.ext (hfix _ _ ?_) rfl,
    ⟨along ν, halong hνs hν0, fun u q => ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩⟩,
    closedBall 0 L ×ˢ closedBall 0 ((R + 1) / 2),
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),
    prod_mono (closedBall_subset_ball hL) (closedBall_subset_ball (add_div_two_lt_right.2 hR1)),
    fun u q hq => ?_⟩, fun u q => ⟨rfl, Real.smoothTransition (τ u q),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, hnorm _ _⟩,
    fun q hq => Prod.ext ?_ rfl, hfixL⟩
  · simp [μ, τ, Real.smoothTransition.zero_of_nonpos]
  · exact radialAlong_radialAlong (p := fun y : ℂ => ‖y‖) (fun _ => norm_nonneg _)
      (fun y => norm_eq_zero.1) hsmul (hμ0 _ 0 hs₀.le) (hμpos _)
      (hνμ _) q.1
  · exact radialAlong_radialAlong (p := fun y : ℂ => ‖y‖) (fun _ => norm_nonneg _)
      (fun y => norm_eq_zero.1) hsmul (hν0 _ 0 hs₀.le) (hνpos _)
      (hμν _) q.1
  · rcases le_or_gt L ‖q.1‖ with hw | hw
    · exact hfixL u q hw
    refine Prod.ext (hfix _ _ ?_) rfl
    have hx : (R + 1) / 2 ≤ dist q.2 0 := le_of_not_ge fun hx =>
      hq ⟨mem_closedBall_zero_iff.2 hw.le, mem_closedBall.2 hx⟩
    simp [μ, τ, χ.zero_of_le_dist hx, Real.smoothTransition.zero_of_nonpos]
  · have e : χ q.2 = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq)
    show radialAlong (‖·‖) (μ (τ 1 q)) q.1 = _
    simp only [radialAlong, μ, τ, e, mul_one, Real.smoothTransition.one, one_mul,
      add_sub_cancel, Complex.real_smul]
    rcases eq_or_ne ‖q.1‖ 0 with hw | hw
    · rw [norm_eq_zero.1 hw, mul_zero, mul_zero]
    · congr 2
      field_simp
      exact add_sub_cancel _ _

/-- **The differential of a radial stretch** multiplies the sign form of pairs of vectors by a
positive number. -/
theorem exists_fderiv_stretch {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ s, 0 < deriv h s)
    (h0 : h 0 = 0) (hlin : ∃ c, ∀ᶠ s in 𝓝 0, h s = c * s) (w : ℂ) :
    DifferentiableAt ℝ (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) w ∧
      ∃ c > (0 : ℝ), ∀ u v : ℂ,
        (fderiv ℝ (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) w u).re *
            (fderiv ℝ (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) w v).im -
          (fderiv ℝ (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) w u).im *
            (fderiv ℝ (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) w v).re =
          c * (u.re * v.im - u.im * v.re) := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hmono : StrictMono h := strictMono_of_deriv_pos hd
  rcases eq_or_ne w 0 with rfl | hw
  · obtain ⟨c, hc⟩ := hlin
    have hc0 : 0 < c := by
      have e : deriv h 0 = c := by
        rw [Filter.EventuallyEq.deriv_eq hc, deriv_const_mul_field, deriv_id'', mul_one]
      exact e ▸ hd 0
    have hev : (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) =ᶠ[𝓝 0] fun z => c • z := by
      have : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm (E := ℂ)).tendsto 0
      filter_upwards [this.eventually hc] with z hz
      rcases eq_or_ne ‖z‖ 0 with e | e
      · simp [norm_eq_zero.1 e]
      · rw [hz, mul_div_cancel_right₀ _ e, Complex.real_smul]
    have hder : HasFDerivAt (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z)
        (c • ContinuousLinearMap.id ℝ ℂ) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul c).congr_of_eventuallyEq hev
    refine ⟨hder.differentiableAt, c * c, mul_pos hc0 hc0, fun u v => ?_⟩
    rw [hder.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    ring
  · have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hn : HasFDerivAt (fun z : ℂ => ‖z‖) ((‖w‖⁻¹) • innerSL ℝ w) w := by
      have h1 := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt (pow_ne_zero 2 hs.ne')
      rw [show (fun z : ℂ => √(‖z‖ ^ 2)) = fun z => ‖z‖ from
        funext fun z => Real.sqrt_sq (norm_nonneg z)] at h1
      refine h1.congr_fderiv ?_
      rw [Real.sqrt_sq hs.le]
      ext v
      simp
      field_simp
    have hφ : HasDerivAt (fun s => h s / s)
        ((deriv h ‖w‖ * ‖w‖ - h ‖w‖) / ‖w‖ ^ 2) ‖w‖ := by
      exact ((hdiff ‖w‖).hasDerivAt.div (hasDerivAt_id ‖w‖) hs.ne').congr_deriv (by simp)
    have hder : HasFDerivAt (fun z : ℂ => (h ‖z‖ / ‖z‖) • z) _ w :=
      (hφ.comp_hasFDerivAt w hn).smul (hasFDerivAt_id (𝕜 := ℝ) w)
    simp only [Complex.real_smul] at hder
    refine ⟨hder.differentiableAt, h ‖w‖ / ‖w‖ * deriv h ‖w‖,
      mul_pos (div_pos (h0 ▸ hmono hs) hs) (hd _), fun u v => ?_⟩
    rw [hder.fderiv]
    have hsq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Function.comp_apply]
    field_simp
    linear_combination (-(h ‖w‖ * ‖w‖ ^ 2 * (‖w‖ * deriv h ‖w‖ - h ‖w‖) *
      (u.re * v.im - u.im * v.re))) * hsq

/-- A radial stretch carries round discs onto round discs. -/
theorem image_closedBall_stretch {h : ℝ → ℝ} (hh : Continuous h) (hm : StrictMono h)
    (h0 : h 0 = 0) {s : ℝ} (hs : 0 ≤ s) :
    (fun z : ℂ => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) '' closedBall 0 s = closedBall 0 (h s) := by
  have hn : ∀ z : ℂ, ‖((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z‖ = h ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [h0]
    · have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg (h0 ▸ (hm hp).le) hp.le), div_mul_cancel₀ _ hp.ne']
  refine Subset.antisymm ?_ fun z' hz' => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, hn]
    exact hm.monotone (mem_closedBall_zero_iff.1 hz)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hs hh.continuousOn
    (show ‖z'‖ ∈ Icc (h 0) (h s) from
      ⟨h0.symm ▸ norm_nonneg _, mem_closedBall_zero_iff.1 hz'⟩)
  rcases eq_or_ne z' 0 with rfl | hz'0
  · exact ⟨0, mem_closedBall_self hs, by simp⟩
  have hp : 0 < ‖z'‖ := norm_pos_iff.2 hz'0
  have hnorm : ‖((t / ‖z'‖ : ℝ) : ℂ) * z'‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht.1 hp.le),
      div_mul_cancel₀ _ hp.ne']
  refine ⟨((t / ‖z'‖ : ℝ) : ℂ) * z', mem_closedBall_zero_iff.2 (hnorm.trans_le ht.2), ?_⟩
  have ht0 : t ≠ 0 := fun e0 => by simp [e0, h0, hp.ne] at e
  simp only [hnorm]
  rw [← mul_assoc, ← Complex.ofReal_mul, e, show ‖z'‖ / t * (t / ‖z'‖) = 1 by field_simp,
    Complex.ofReal_one, one_mul]

end Manifold

end
