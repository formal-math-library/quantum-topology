import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ContinuousPushOff

/-!
# One turn against a field of linking number zero

A field along a curve which leads off a disc that the curve bounds has linking number zero. In a
frame of the normal planes with such a vector, a field that turns once has linking number `±1`.

## Main results

* `Canon.IsShadowImmersed.hasPushOffLinking_zero_of_disc`
* `Canon.IsShadowImmersed.exists_hasPushOffLinking_oneTurn`
-/

noncomputable section

open Set Filter Function Complex Metric
open scoped Topology Real ContDiff ComplexConjugate

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {γ : ℝ → E}

namespace IsShadowImmersed

variable (hγ : IsShadowImmersed γ) (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k)
include hγ hinj

/-- A field along a curve that leads off a disc through the curve has linking number zero. -/
theorem hasPushOffLinking_zero_of_disc {P : ℝ × ℝ → E} (hP : ContDiff ℝ ∞ P)
    (hPp : ∀ η, Periodic (fun t => P (t, η)) 1) (hP0 : ∀ t, P (t, 0) = γ t)
    (hb : IsFraming γ fun t => fderiv ℝ P (t, 0) (0, 1)) {d : ℂ → E} (hd : Continuous d)
    (hdi : InjOn d (closedBall 0 1)) (hmem : ∀ t, γ t ∈ d '' closedBall 0 1)
    (hoff : ∀ η, 0 < η → ∀ t z, ‖z‖ ≤ 1 → P (t, η) ≠ d z) :
    HasPushOffLinking γ (fun t => fderiv ℝ P (t, 0) (0, 1)) 0 := by
  set b := fun t => fderiv ℝ P (t, 0) (0, 1) with hbdef
  -- the difference quotient in the second variable
  let W : ℝ → ℝ → E := fun η t => ∫ x in (0 : ℝ)..1, fderiv ℝ P (t, x * η) (0, 1)
  have hDc : Continuous fun q : ℝ × ℝ => fderiv ℝ P q (0, 1) :=
    (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  have hWc : Continuous (uncurry W) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (x : ℝ) => fderiv ℝ P (q.2, x * q.1) (0, 1))
      (hDc.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2 * p.1.1))) 0 1
  have hW0 : W 0 = b := funext fun t => by simp [W, hbdef]
  have hPW : ∀ η t, γ t + η • W η t = P (t, η) := fun η t => by
    have hder : ∀ x, HasDerivAt (fun y => P (t, y * η))
        (η • fderiv ℝ P (t, x * η) (0, 1)) x := fun x => by
      have h := (hP.differentiable (by simp) (t, x * η)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).mul_const η))
      exact h.congr_deriv (by simp [← map_smul])
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
      ((hDc.comp (by fun_prop : Continuous fun x : ℝ => (t, x * η))).const_smul η
        |>.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at h
    simp only [one_mul, zero_mul, hP0] at h
    show γ t + η • W η t = _
    rw [h]
    abel
  have hWp : ∀ η, Periodic (W η) 1 := fun η t => by
    simp only [W]
    congr 1
    funext x
    have : (fun q : ℝ × ℝ => P (q + (1, 0))) = P := funext fun q => by
      show P (q.1 + 1, q.2 + 0) = P q
      rw [add_zero]
      exact hPp q.2 q.1
    rw [show (t + 1, x * η) = (t, x * η) + ((1 : ℝ), (0 : ℝ)) by simp, ← fderiv_comp_add_right,
      this]
  have hdc := hγ.contDiff_deriv.continuous
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      Canon.shadowNormalCoord (deriv γ t) (W η t) ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun p : ℝ × ℝ => Canon.shadowNormalCoord (deriv γ p.2) (W p.1 p.2) :=
      continuous_shadowNormalCoord.comp ((hdc.comp continuous_snd).prodMk hWc)
    exact hc.continuousAt.eventually_ne (by
      rw [hW0]; exact Canon.shadowNormalCoord_ne_zero (hγ.sq_pos t) (hb.ne_smul_deriv t))
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η₁ := η₀ / 2
  have hη₁ : 0 < η₁ := by positivity
  let V : ℝ → ℝ → E := fun u t => W (η₁ * max 0 (min 1 u)) t
  have hV : ∀ u t (a : ℝ), V u t ≠ a • deriv γ t := fun u t a e => by
    have hr : dist (η₁ * max 0 (min 1 u)) 0 < η₀ := by
      have h0 : (0 : ℝ) ≤ max 0 (min 1 u) := le_max_left _ _
      have h1 : max 0 (min 1 u) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hη₁.le h0)]
      exact (mul_le_of_le_one_right hη₁.le h1).trans_lt (half_lt_self hη₀)
    have hper : ∀ {α : Type} {f : ℝ → α}, Periodic f 1 → f (Int.fract t) = f t := fun hf => by
      simpa using hf.sub_int_mul_eq ⌊t⌋ (x := t)
    have := hball hr (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hper (hWp _), hper hγ.periodic_deriv] at this
    exact ne_smul_of_shadowNormalCoord_ne_zero this a e
  have hVc : Continuous (uncurry V) :=
    hWc.comp (f := fun p : ℝ × ℝ => (η₁ * max 0 (min 1 p.1), p.2)) (by fun_prop)
  have hreg : ∀ (u t : ℝ), deriv γ t ≠ 0 := fun _ t h => by simpa [h] using hγ.sq_pos t
  have hne := eventually_pushOff_ne (Γ := fun _ => γ) (hγ.smooth.comp contDiff_snd) hVc
    (fun _ => hγ.periodic) (fun u => hWp _) (fun _ => hinj) hreg hV
  filter_upwards [hne.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h),
    Ioo_mem_nhdsGT hη₁] with ε hne hε
  have hε0 : 0 < ε := hε.1
  -- from the shift to the nearby curve
  have hmove : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, γ s ≠ γ t + ε • W (u * ε) t := fun u hu s t => by
    have h1 : u * ε / η₁ ≤ 1 := (div_le_one hη₁).2
      ((mul_le_of_le_one_left hε0.le hu.2).trans hε.2.le)
    have h0 : 0 ≤ u * ε / η₁ := div_nonneg (mul_nonneg hu.1 hε0.le) hη₁.le
    have e : η₁ * max 0 (min 1 (u * ε / η₁)) = u * ε := by
      rw [min_eq_right h1, max_eq_right h0, mul_div_cancel₀ _ hη₁.ne']
    have := hne (u * ε / η₁) ⟨h0, h1⟩ s t
    simpa only [V, e] using this
  have h01 := loopLinking_eq_of_homotopy (Γ := fun _ => γ)
    (Δ := fun u t => γ t + ε • W (u * ε) t) (hγ.smooth.continuous.comp continuous_snd)
    ((hγ.smooth.continuous.comp continuous_snd).add
      ((hWc.comp (f := fun p : ℝ × ℝ => (p.1 * ε, p.2)) (by fun_prop)).const_smul ε))
    (fun _ => hγ.periodic) (fun u t => by simp [hγ.periodic t, hWp (u * ε) t]) hmove
  simp only [zero_mul, one_mul, hW0, hPW] at h01
  -- shrink the curve inside the disc
  choose z hz hzd using hmem
  have hzc : Continuous z := by
    have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have he : Topology.IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict d) :=
      ((hd.comp continuous_subtype_val).isClosedEmbedding hdi.injective).isEmbedding
    have hc : Continuous fun t => (⟨z t, hz t⟩ : ↥(closedBall (0 : ℂ) 1)) :=
      he.continuous_iff.2 (hγ.smooth.continuous.congr fun t => (hzd t).symm)
    exact continuous_subtype_val.comp hc
  have hzp : Periodic z 1 := fun t => hdi (hz _) (hz _) (by rw [hzd, hzd, hγ.periodic])
  have hshrink : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, d ((1 - u) • z s) ≠ P (t, ε) := fun u hu s t e => by
    refine hoff ε hε0 t _ ?_ e.symm
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
    exact mul_le_one₀ (by linarith [hu.1]) (norm_nonneg _) (by simpa using hz s)
  have hPc : Continuous fun p : ℝ × ℝ => P (p.2, ε) := hP.continuous.comp (by fun_prop)
  have h12 := loopLinking_eq_of_homotopy (Γ := fun u s => d ((1 - u) • z s))
    (Δ := fun _ t => P (t, ε))
    (hd.comp ((continuous_const.sub continuous_fst).smul (hzc.comp continuous_snd)))
    hPc (fun u s => by simp only [hzp s]) (fun _ => hPp ε) hshrink
  simp only [sub_zero, one_smul, sub_self, zero_smul, hzd] at h12
  have hPs : ContDiff ℝ 1 fun t => P (t, ε) :=
    (hP.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hconst : AreDisjointLoops (fun _ => d 0) fun t => P (t, ε) :=
    ⟨contDiff_const, hPs, fun _ => rfl, hPp ε, fun s t e =>
      hoff ε hε0 t 0 (by simp) e.symm⟩
  have h2 : loopLinking (fun _ => d 0) (fun t => P (t, ε)) = 0 := by
    rw [loopLinking_eq_linkingNumber hconst]
    have := linkingNumber_cast hconst
    rw [show gaussLinkingIntegral (fun _ : ℝ => d 0) (fun t => P (t, ε)) = 0 by
      simp [gaussLinkingIntegral, Matrix.det_fin_three]] at this
    exact_mod_cast this
  have hloops : AreDisjointLoops γ fun t => γ t + ε • b t :=
    ⟨hγ.smooth.of_le (by simp), ((hγ.smooth.add (hb.smooth.const_smul ε)).of_le (by simp)),
      hγ.periodic, fun t => by simp [hγ.periodic t, hb.periodic t],
      fun s t => by simpa [hW0] using hmove 0 (left_mem_Icc.2 zero_le_one) s t⟩
  rw [← linkingNumber_cast hloops, ← loopLinking_eq_linkingNumber hloops, h01, h12, h2]

/-- In a frame of the normal planes whose second vector has linking number zero, one turn gives
linking number `±1`. -/
theorem exists_hasPushOffLinking_oneTurn {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ k : ℤ, s = t₀ + k) {a b : ℝ → E}
    (ha : Continuous a) (hap : Periodic a 1) (hb : IsFraming γ b)
    (hab : ∀ (t x y c : ℝ), x • a t + y • b t = c • deriv γ t → x = 0 ∧ y = 0)
    (hb0 : HasPushOffLinking γ b 0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hv : IsFraming γ fun t => Real.cos (2 * π * t) • a t + ((s : ℝ) * Real.sin (2 * π * t)) • b t) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ HasPushOffLinking γ
      (fun t => Real.cos (2 * π * t) • a t + ((s : ℝ) * Real.sin (2 * π * t)) • b t) k := by
  obtain ⟨K, -, hturn⟩ := hγ.exists_hasPushOffLinking_winding hinj h₀
  let A : ℝ → ℂ := fun t => Canon.shadowNormalCoord (deriv γ t) (a t)
  let B : ℝ → ℂ := fun t => Canon.shadowNormalCoord (deriv γ t) (b t)
  have hdc := hγ.contDiff_deriv.continuous
  have hAc : Continuous A := continuous_shadowNormalCoord.comp (hdc.prodMk ha)
  have hBc : Continuous B := continuous_shadowNormalCoord.comp (hdc.prodMk hb.smooth.continuous)
  have hAp : ∀ t, A (t + 1) = A t := fun t => by simp only [A, hγ.periodic_deriv, hap t]
  have hBp : ∀ t, B (t + 1) = B t := fun t => by simp only [B, hγ.periodic_deriv, hb.periodic t]
  have hxy : ∀ (t x y : ℝ), (x : ℂ) * A t + y * B t = 0 → x = 0 ∧ y = 0 := fun t x y h => by
    by_contra hne
    refine Canon.shadowNormalCoord_ne_zero (hγ.sq_pos t) (fun c e => hne (hab t x y c e)) ?_
    rw [shadowNormalCoord_add, shadowNormalCoord_smul, shadowNormalCoord_smul]
    exact h
  have hA0 : ∀ t, A t ≠ 0 := fun t h => one_ne_zero (hxy t 1 0 (by simp [h])).1
  let c : ℝ → ℝ := fun t => (B t * conj (A t)).im
  have hc0 : ∀ t, c t ≠ 0 := fun t h => by
    have hr : B t * conj (A t) = ((B t * conj (A t)).re : ℂ) := Complex.ext rfl (h.trans (Complex.ofReal_im _).symm)
    have hn : normSq (A t) ≠ 0 := (normSq_pos.2 (hA0 t)).ne'
    refine hn (hxy t (-(B t * conj (A t)).re) (normSq (A t)) ?_).2
    rw [← Complex.mul_conj, Complex.ofReal_neg, ← hr]
    ring
  obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ t, 0 < (σ : ℝ) * c t := by
    have hcc : Continuous c := continuous_im.comp (hBc.mul (continuous_conj.comp hAc))
    rcases lt_or_gt_of_ne (hc0 0) with h | h
    · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
      by_contra hle
      obtain ⟨r, hr⟩ := intermediate_value_univ 0 t hcc
        (⟨h.le, by push_cast at hle; linarith⟩ : (0 : ℝ) ∈ Icc (c 0) (c t))
      exact hc0 r hr
    · refine ⟨1, Or.inl rfl, fun t => ?_⟩
      by_contra hle
      obtain ⟨r, hr⟩ := intermediate_value_univ t 0 hcc
        (⟨by push_cast at hle; linarith, h.le⟩ : (0 : ℝ) ∈ Icc (c t) (c 0))
      exact hc0 r hr
  obtain ⟨kA, hkA⟩ := exists_hasLogShift hAc hAp hA0
  -- the two frame vectors wind alike
  have hkB : HasLogShift B kA := by
    have h := hasLogShift_of_homotopy
      (F := fun u t => (Real.cos (u * (π / 2)) : ℂ) * A t + (Real.sin (u * (π / 2)) : ℂ) * B t)
      (by fun_prop) (fun u t => by simp only [hAp, hBp])
      (fun u t e => by
        obtain ⟨h1, h2⟩ := hxy t _ _ e
        simpa [h1, h2] using Real.cos_sq_add_sin_sq (u * (π / 2)))
      (a := 0) (by simpa using hkA) 1
    simpa using h
  have hK : K + kA = 0 := by
    obtain ⟨ε, h1, h2⟩ := ((hturn b hb kA hkB).and hb0).exists
    exact_mod_cast h1.symm.trans h2
  refine ⟨σ * s, by rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> simp, ?_⟩
  have hw : ∀ u : ℝ, Real.sin (u * (π / 2)) ^ 2 ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  let F : ℝ → ℝ → ℂ := fun u t => (Real.cos (2 * π * t) : ℂ) * A t +
    ((s : ℝ) * Real.sin (2 * π * t) : ℝ) *
      (((1 - Real.sin (u * (π / 2)) ^ 2 : ℝ) : ℂ) * B t +
        ((Real.sin (u * (π / 2)) ^ 2 * σ : ℝ) : ℂ) * I * A t)
  have hFp : ∀ u, Periodic (F u) 1 := fun u t => by
    simp only [F, hAp, hBp, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hF0 : ∀ u t, F u t ≠ 0 := fun u t e => by
    set w := Real.sin (u * (π / 2)) ^ 2
    have him : (F u t * conj (A t)).im =
        (s : ℝ) * Real.sin (2 * π * t) * ((1 - w) * c t + w * σ * normSq (A t)) := by
      have e1 : F u t * conj (A t) = ((Real.cos (2 * π * t) * normSq (A t) : ℝ) : ℂ) +
          ((s : ℝ) * Real.sin (2 * π * t) : ℝ) * (((1 - w : ℝ) : ℂ) * (B t * conj (A t)) +
            ((w * σ * normSq (A t) : ℝ) : ℂ) * I) := by
        simp only [F, ofReal_mul, ← Complex.mul_conj]
        ring
      simp only [e1, c, add_im, im_ofReal_mul, ofReal_im, I_im, mul_one, zero_add]
    have hpos : 0 < (σ : ℝ) * ((1 - w) * c t + w * σ * normSq (A t)) := by
      have hσσ : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [show (σ : ℝ) * ((1 - w) * c t + w * σ * normSq (A t)) =
        (1 - w) * ((σ : ℝ) * c t) + w * ((σ : ℝ) * σ) * normSq (A t) by ring, hσσ, mul_one]
      rcases (hw u).2.eq_or_lt with h | h
      · rw [show w = 1 from h]; simpa using normSq_pos.2 (hA0 t)
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hσc t))
          (mul_nonneg (hw u).1 (normSq_nonneg _))
    rw [e] at him
    simp only [zero_mul, zero_im, zero_eq_mul, right_ne_zero_of_mul hpos.ne', or_false] at him
    simp only [F, him, ofReal_zero, zero_mul, add_zero, mul_eq_zero, ofReal_eq_zero,
      hA0 t, or_false] at e
    have := Real.cos_sq_add_sin_sq (2 * π * t)
    simp [e, (mul_eq_zero.1 him).resolve_left hs0] at this
  have hk1 : HasLogShift (F 1) (kA + σ * s) := by
    obtain ⟨θ, hθc, hθe, hθp⟩ := hkA
    refine ⟨fun t => θ t + t * (((σ * s : ℤ) : ℂ) * (2 * π * I)), by fun_prop, fun t => ?_,
      fun t => ?_⟩
    · rw [exp_add, hθe, show (t : ℂ) * (((σ * s : ℤ) : ℂ) * (2 * π * I)) =
        ((σ * s : ℝ) * (2 * π * t) : ℝ) * I by push_cast; ring, exp_mul_I]
      rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;>
        simp [F, Complex.ext_iff] <;>
        constructor <;> ring
    · simp only [hθp]; push_cast; ring
  have hFc : Continuous (uncurry F) := by
    simp only [F, uncurry_def]
    fun_prop
  have h := hturn _ hv (kA + σ * s) (by
    have h := hasLogShift_of_homotopy hFc hFp hF0 hk1 0
    simpa [F, A, B, shadowNormalCoord_add, shadowNormalCoord_smul] using h)
  rwa [← add_assoc, hK, zero_add] at h

end IsShadowImmersed

end Canon
