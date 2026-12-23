/-
The signs of the chords of an arc near its two ends.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.EndGauge

/-!
# The chords near the ends of an arc

Near an end an arc has in the logarithmic coordinate of a gauged model a velocity with positive
real part, so it stays ahead of its starting point.  A chord that starts deep in the puncture is
joined to an outward segment and a chord that runs deep into the puncture to an inward segment,
without coming back to the start and with the target lower, respectively higher, than it.  So the
gauge gives the signs of their lower entries.

## Main statements

* `Skein.RogerYang.Classical.EndModel.IsGaugeCoord.start_pos`: the chords from deep points.
* `Skein.RogerYang.Classical.EndModel.IsGaugeCoord.finish_pos`: the chords to deep points.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

/-- The real part grows where the velocity has positive real part. -/
theorem strictMonoOn_re {δ : ℝ} {w w' : ℝ → ℂ} (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re) : StrictMonoOn (fun t => (w t).re) (Ioc 0 δ) := by
  have hd' : ∀ t ∈ Ioc 0 δ, HasDerivAt (fun t => (w t).re) (w' t).re t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => (w' t).re) (convex_Ioc 0 δ)
    (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd' t (interior_subset ht)).hasDerivWithinAt)
    fun t ht => hpos t (interior_subset ht)

/-- A positive multiple does not change the argument. -/
theorem exp_mul_eq_arg (w q : ℂ) :
    Complex.exp w * q = ((Real.exp w.re * ‖q‖ : ℝ) : ℂ) *
      Complex.exp (((w.im + Complex.arg q : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q, ← Complex.re_add_im w, Complex.exp_add]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι}
  {h : ℝ} {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)} {E : EndModel ι j N p Γ v h}
  {g : SL(2, ℝ)} {δ : ℝ} {w w' : ℝ → ℂ}

namespace EndModel.IsGaugeCoord

/-- **Chords from deep points** to a fixed point of the end have lower left entries positive
times the chart sign of their first vector. -/
theorem start_pos (hE : E.IsGaugeCoord Φ Ψ g) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) (hδ : 0 < δ)
    (hw' : ContinuousOn w' (Ioc 0 δ)) (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hbot : Tendsto (fun t => (w t).re) (𝓝[>] 0) atBot) :
    ∀ᶠ t₀ in 𝓝[>] (0 : ℝ), t₀ < δ ∧ ∀ V M,
      E.IsLogVec (w t₀) (((δ - t₀ : ℝ) : ℂ) * w' t₀) V →
      IsChordEnd ι p Φ Ψ (fun u => E.lift (w (t₀ + u * (δ - t₀)))) V M →
        0 < ((chartSign j N v.1 E.coord (Complex.exp (w t₀))
          ((w t₀).im + Complex.arg (w' t₀)) : ℤˣ) : ℤ) * (g⁻¹ * M) 1 0 := by
  have hmδ : δ ∈ Ioc 0 δ := right_mem_Ioc.2 hδ
  set c := (w δ).re
  obtain ⟨B, hB⟩ := E.exists_im_le hE.turn_eq c
  obtain ⟨R, hR⟩ := E.exists_lt_im hE.tendsto B
  obtain ⟨R', -, hout⟩ := hE.exists_outward hΨ hΦ hF (hrad δ hmδ)
  filter_upwards [Ioo_mem_nhdsGT hδ, hbot.eventually (eventually_lt_atBot (min R R'))]
    with t₀ ht₀ hdeep
  refine ⟨ht₀.2, fun V M hV hM => ?_⟩
  obtain ⟨hdR, hdR'⟩ := lt_min_iff.1 hdeep
  set w₀ := w t₀
  set η := δ - t₀
  have hη : 0 < η := sub_pos.2 ht₀.2
  have hmt : t₀ ∈ Ioc 0 δ := ⟨ht₀.1, ht₀.2.le⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, t₀ + u * η ∈ Ioc 0 δ := fun u hu =>
    ⟨by nlinarith [hu.1, hη, ht₀.1], by nlinarith [hu.2, hη]⟩
  set r := c - w₀.re
  have hr : 0 < r := sub_pos.2 (strictMonoOn_re hd hpos hmt hmδ ht₀.2)
  have hw₀ : w₀.re < Real.log E.radius := hrad t₀ hmt
  have hcw : ContinuousOn (fun u : ℝ => w (t₀ + u * η)) (Icc 0 1) := fun u hu =>
    ((hd _ (hmem u hu)).continuousAt.comp (f := fun u : ℝ => t₀ + u * η)
      (by fun_prop)).continuousWithinAt
  have hcw' : ContinuousOn (fun u : ℝ => w' (t₀ + u * η)) (Icc 0 1) :=
    hw'.comp (f := fun u : ℝ => t₀ + u * η) (by fun_prop) hmem
  let W : ℝ → ℝ → ℂ := fun x u =>
    w₀ + ((1 - x : ℝ) : ℂ) * (w (t₀ + u * η) - w₀) + (x : ℂ) * ((u : ℂ) * (r : ℂ))
  let W' : ℝ → ℝ → ℂ := fun x u => ((1 - x : ℝ) : ℂ) * ((η : ℂ) * w' (t₀ + u * η)) + (x : ℂ) * r
  have hqpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (W' x 0).re := fun x hx => by
    simp only [W', Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    rcases hx.1.eq_or_lt with rfl | h0
    · simpa using mul_pos hη (hpos t₀ hmt)
    · nlinarith [mul_pos h0 hr, mul_nonneg (sub_nonneg.2 hx.2) (mul_pos hη (hpos t₀ hmt)).le]
  have hre : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (W x u).re = (1 - x) * (w (t₀ + u * η)).re + x * ((1 - u) * w₀.re + u * c) :=
    fun x _ u _ => by
    simp only [W, r, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  obtain ⟨V₁, M₁, hV₁, hM₁⟩ := E.exists_rayEnd hΨ hΦ hF (w := w₀) (q := (r : ℂ)) hw₀
    (by simpa [r] using hrad δ hmδ) (Complex.ofReal_ne_zero.2 hr.ne')
  have key := E.entry_mul_pos hΨ hΦ hF zero_le_one (W := W) (W' := W')
    ((continuousOn_const.add ((Continuous.continuousOn (by fun_prop)).mul
      ((hcw.comp continuousOn_snd fun q hq => hq.2).sub continuousOn_const))).add
        (Continuous.continuousOn (by fun_prop)))
    (((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_const.mul (hcw'.comp continuousOn_snd fun q hq => hq.2))).add
        (Continuous.continuousOn (by fun_prop)))
    (fun x _ u hu => by
      have h1 : HasDerivAt (fun u : ℝ => t₀ + u * η) η u := by
        simpa using ((hasDerivAt_id u).mul_const η).const_add t₀
      have h2 : HasDerivAt (fun u : ℝ => w (t₀ + u * η)) ((η : ℂ) * w' (t₀ + u * η)) u := by
        simpa [Complex.real_smul, Function.comp_def] using (hd _ (hmem u hu)).scomp u h1
      have h3 : HasDerivAt (fun u : ℝ => (x : ℂ) * ((u : ℂ) * (r : ℂ))) ((x : ℂ) * r) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (r : ℂ)).const_mul (x : ℂ)
      exact (((h2.sub_const w₀).const_mul ((1 - x : ℝ) : ℂ)).const_add w₀).add h3)
    (fun x hx u hu => by
      rw [hre x hx u hu]
      exact convex_lt (hrad _ (hmem u hu)) (convex_lt hw₀ (hrad δ hmδ) hu) hx)
    (fun x hx u hu e => by
      have e' := congrArg Complex.re e
      rw [hre x hx u (Ioc_subset_Icc_self hu), hre x hx 0 (left_mem_Icc.2 zero_le_one)] at e'
      simp only [zero_mul, add_zero, sub_zero, one_mul] at e'
      have hlt : w₀.re < (w (t₀ + u * η)).re :=
        strictMonoOn_re hd hpos hmt (hmem u (Ioc_subset_Icc_self hu)) (by nlinarith [hu.1, hη])
      have hur := mul_pos hu.1 hr
      simp only [r] at hur
      rcases hx.1.eq_or_lt with rfl | h0
      · simp at e'
        linarith
      · nlinarith [mul_pos h0 hur, mul_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 hlt).le])
    (fun x hx e => (hqpos x hx).ne' (by simp [e]))
    (θ := fun x => w₀.im + Complex.arg (W' x 0))
    (continuousOn_const.add fun x hx =>
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hqpos x hx)))).comp
        (f := fun x : ℝ => W' x 0) (by fun_prop)).continuousWithinAt)
    (fun x hx => ⟨Real.exp w₀.re * ‖W' x 0‖,
      mul_pos (Real.exp_pos _) (norm_pos_iff.2 fun e => (hqpos x hx).ne' (by simp [e])), by
      rw [show W x 0 = w₀ by simp [W, w₀]]
      exact exp_mul_eq_arg _ _⟩)
    g⁻¹ (i := 0)
    (fun x hx M' hM' => (hM'.mul (carriesFrame_secantDir g⁻¹ _ _)).secant_ne_zero_of_im_lt (by
      have e : (W x 1).re = c := by
        rw [hre x hx 1 (right_mem_Icc.2 zero_le_one), one_mul, show t₀ + η = δ by simp [η]]
        ring
      rw [show W x 0 = w₀ by simp [W, w₀]]
      exact (hB _ e).trans_lt (hR _ hdR)))
    (Va := V) (Vb := V₁) (by simpa [W, W', w₀] using hV) (by simpa [W, W', w₀] using hV₁)
    (fun u _ => by simp [W]) (fun u _ => by simp [W]) hM hM₁
  have hpos₁ := hout w₀ hdR' V₁ M₁ hV₁ hM₁
  have a0 : Complex.arg (W' 0 0) = Complex.arg (w' t₀) := by
    simp [W', Complex.arg_real_mul _ hη]
  have a1 : Complex.arg (W' 1 0) = 0 := by simp [W', Complex.arg_ofReal_of_nonneg hr.le]
  simp only [a0, a1, add_zero] at key
  rw [show W 0 0 = w₀ by simp [W, w₀], show W 1 0 = w₀ by simp [W, w₀]] at key
  exact pos_of_mul_pos_left key hpos₁.le

/-- **Chords to deep points** from a fixed point of the end have lower right entries positive
times the chart sign of their first vector. -/
theorem finish_pos (hE : E.IsGaugeCoord Φ Ψ g) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N))
    (hw' : ContinuousOn w' (Ioc 0 δ)) (hd : ∀ t ∈ Ioc 0 δ, HasDerivAt w (w' t) t)
    (hpos : ∀ t ∈ Ioc 0 δ, 0 < (w' t).re)
    (hrad : ∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius)
    (hbot : Tendsto (fun t => (w t).re) (𝓝[>] 0) atBot) {σ : ℝ} (hσ : σ ∈ Ioc 0 δ) :
    ∀ᶠ σ' in 𝓝[>] (0 : ℝ), σ' < σ ∧ ∀ V M,
      E.IsLogVec (w σ) (-(((σ - σ' : ℝ) : ℂ) * w' σ)) V →
      IsChordEnd ι p Φ Ψ (fun u => E.lift (w (σ - u * (σ - σ')))) V M →
        0 < ((chartSign j N v.1 E.coord (Complex.exp (w σ))
          ((w σ).im + Real.pi + Complex.arg (w' σ)) : ℤˣ) : ℤ) * (g⁻¹ * M) 1 1 := by
  set w₁ := w σ
  obtain ⟨R, hR⟩ := E.exists_lt_im hE.tendsto (g⁻¹ • E.lift w₁).im
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hE.inward w₁ (hrad σ hσ)).and (eventually_gt_atTop 0))
  filter_upwards [Ioo_mem_nhdsGT hσ.1,
    hbot.eventually (eventually_lt_atBot (min R (w₁.re - T)))] with σ' hσ' hdeep
  refine ⟨hσ'.2, fun V M hV hM => ?_⟩
  obtain ⟨hdR, hdT⟩ := lt_min_iff.1 hdeep
  set η := σ - σ'
  have hη : 0 < η := sub_pos.2 hσ'.2
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, σ - u * η ∈ Ioc 0 δ := fun u hu =>
    ⟨by nlinarith [hu.2, hη, hσ'.1], by nlinarith [hu.1, hη, hσ.2]⟩
  set τ := w₁.re - (w σ').re
  obtain ⟨hin, hτ⟩ := hT τ (by linarith)
  have hcw : ContinuousOn (fun u : ℝ => w (σ - u * η)) (Icc 0 1) := fun u hu =>
    ((hd _ (hmem u hu)).continuousAt.comp (f := fun u : ℝ => σ - u * η)
      (by fun_prop)).continuousWithinAt
  have hcw' : ContinuousOn (fun u : ℝ => w' (σ - u * η)) (Icc 0 1) :=
    hw'.comp (f := fun u : ℝ => σ - u * η) (by fun_prop) hmem
  let W : ℝ → ℝ → ℂ := fun x u =>
    w₁ + ((1 - x : ℝ) : ℂ) * (w (σ - u * η) - w₁) + (x : ℂ) * ((u : ℂ) * -(τ : ℂ))
  let W' : ℝ → ℝ → ℂ := fun x u =>
    ((1 - x : ℝ) : ℂ) * -((η : ℂ) * w' (σ - u * η)) + (x : ℂ) * -(τ : ℂ)
  have hqneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (-W' x 0).re := fun x hx => by
    simp only [W', Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases hx.1.eq_or_lt with rfl | h0
    · simpa using mul_pos hη (hpos σ hσ)
    · nlinarith [mul_pos h0 hτ, mul_nonneg (sub_nonneg.2 hx.2) (mul_pos hη (hpos σ hσ)).le]
  have hre : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (W x u).re =
      (1 - x) * (w (σ - u * η)).re + x * ((1 - u) * w₁.re + u * (w σ').re) := fun x _ u _ => by
    simp only [W, τ, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, mul_zero,
      sub_zero, neg_zero, add_zero]
    ring
  have hσ'm : σ' ∈ Ioc 0 δ := ⟨hσ'.1, hσ'.2.le.trans hσ.2⟩
  obtain ⟨V₁, M₁, hV₁, hM₁⟩ := E.exists_rayEnd hΨ hΦ hF (w := w₁) (q := -(τ : ℂ)) (hrad σ hσ)
    (by simp [τ]; linarith [hrad σ' hσ'm]) (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ.ne'))
  have key := E.entry_mul_pos hΨ hΦ hF zero_le_one (W := W) (W' := W')
    ((continuousOn_const.add ((Continuous.continuousOn (by fun_prop)).mul
      ((hcw.comp continuousOn_snd fun q hq => hq.2).sub continuousOn_const))).add
        (Continuous.continuousOn (by fun_prop)))
    (((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_const.mul (hcw'.comp continuousOn_snd fun q hq => hq.2)).neg).add
        (Continuous.continuousOn (by fun_prop)))
    (fun x _ u hu => by
      have h1 : HasDerivAt (fun u : ℝ => σ - u * η) (-η) u := by
        simpa using ((hasDerivAt_id u).mul_const η).const_sub σ
      have h2 : HasDerivAt (fun u : ℝ => w (σ - u * η)) (-((η : ℂ) * w' (σ - u * η))) u := by
        simpa [Complex.real_smul, Function.comp_def] using (hd _ (hmem u hu)).scomp u h1
      have h3 : HasDerivAt (fun u : ℝ => (x : ℂ) * ((u : ℂ) * -(τ : ℂ)))
          ((x : ℂ) * -(τ : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (-(τ : ℂ))).const_mul (x : ℂ)
      exact (((h2.sub_const w₁).const_mul ((1 - x : ℝ) : ℂ)).const_add w₁).add h3)
    (fun x hx u hu => by
      rw [hre x hx u hu]
      exact convex_lt (hrad _ (hmem u hu)) (convex_lt (hrad σ hσ) (hrad σ' hσ'm) hu) hx)
    (fun x hx u hu e => by
      have e' := congrArg Complex.re e
      rw [hre x hx u (Ioc_subset_Icc_self hu), hre x hx 0 (left_mem_Icc.2 zero_le_one)] at e'
      simp only [zero_mul, add_zero, sub_zero, one_mul] at e'
      have hlt : (w (σ - u * η)).re < w₁.re :=
        strictMonoOn_re hd hpos (hmem u (Ioc_subset_Icc_self hu)) hσ (by nlinarith [hu.1, hη])
      have hur := mul_pos hu.1 hτ
      simp only [τ] at hur
      rcases hx.1.eq_or_lt with rfl | h0
      · simp at e'
        linarith
      · nlinarith [mul_pos h0 hur, mul_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 hlt).le])
    (fun x hx e => (hqneg x hx).ne' (by simp [e]))
    (θ := fun x => w₁.im + Real.pi + Complex.arg (-W' x 0))
    (continuousOn_const.add fun x hx =>
      ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hqneg x hx)))).comp
        (f := fun x : ℝ => -W' x 0) (by fun_prop)).continuousWithinAt)
    (fun x hx => ⟨Real.exp w₁.re * ‖-W' x 0‖,
      mul_pos (Real.exp_pos _) (norm_pos_iff.2 fun e => (hqneg x hx).ne' (by simp [e])), by
      rw [show W x 0 = w₁ by simp [W, w₁]]
      have h := exp_mul_eq_arg w₁ (-W' x 0)
      push_cast at h ⊢
      rw [mul_neg] at h
      rw [add_right_comm, add_mul _ (Real.pi : ℂ), Complex.exp_add, Complex.exp_pi_mul_I]
      linear_combination -h⟩)
    g⁻¹ (i := 1)
    (fun x hx M' hM' => (hM'.mul (carriesFrame_secantDir g⁻¹ _ _)).secant_ne_zero_of_lt_im (by
      have e : (W x 1).re = (w σ').re := by
        rw [hre x hx 1 (right_mem_Icc.2 zero_le_one), one_mul, show σ - η = σ' by simp [η]]
        ring
      rw [show W x 0 = w₁ by simp [W, w₁]]
      exact hR _ (e ▸ hdR)))
    (Va := V) (Vb := V₁) (by simpa [W, W', w₁] using hV) (by simpa [W, W', w₁] using hV₁)
    (fun u _ => by simp [W]) (fun u _ => by simp [W]) hM hM₁
  have hpos₁ := hin V₁ M₁ hV₁ hM₁
  have a0 : Complex.arg (-W' 0 0) = Complex.arg (w' σ) := by
    simp [W', Complex.arg_real_mul _ hη]
  have a1 : Complex.arg (-W' 1 0) = 0 := by simp [W', Complex.arg_ofReal_of_nonneg hτ.le]
  simp only [a0, a1, add_zero] at key
  rw [show W 0 0 = w₁ by simp [W, w₁], show W 1 0 = w₁ by simp [W, w₁]] at key
  exact pos_of_mul_pos_left key hpos₁.le

end EndModel.IsGaugeCoord

end Skein.RogerYang.Classical
