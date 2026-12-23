/-
Late functions on a wide strip along a curve and along its limit.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalComodes

/-!
# Late functions on a wide strip

A holomorphic curve comes to rest at an end of the time. At late times the modes of a function on
the strip are near those along the limit of the curve. The modes at a time see the function only
near this time.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_mode_congr`: the modes at a time.
* `SeibergWitten.VortexSurface.WideCurve.IsEnd.exists_pathMean_sub_le`: **late modes.**
-/

open Complex Filter FloerAnalysis Manifold FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {X X' : WideCurve Y g}

/-- **The modes at a time** see functions on the strip only near this time. -/
theorem IsWide.exists_mode_congr {K κ A r ℓ α β h c : ℝ} {p q q' : Fin g → Bool → ℝ}
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') {I : Fin g → Set ℝ}
    (hI : ∃ M, ∀ p ∈ stripZeros X.σ X.π X.L X.L' I, |c * (X.π p).im - p.1| ≤ M) :
    ∃ M, ∀ {b b' : ℂ → EuclideanSpace ℂ (Fin g)} {κ₀ : ℝ} {f : ℂ → ℝ} {ρ t : ℝ} {y : Y},
      (∀ z j, z.re ∉ I j → b z j = 0 ∧ b' z j = 0) → (∀ z : ℂ, |c * z.im - t| ≤ M → b z = b' z) →
        X.mode he u κ₀ f ρ b t y = X.mode he u κ₀ f ρ b' t y ∧
          X.comode he u κ₀ f ρ b t y = X.comode he u κ₀ f ρ b' t y := by
  obtain ⟨M, hM⟩ := hI
  obtain ⟨C, hC⟩ := hX.isCurveSetting.exists_abs_fst_sub_foot_le hX.isTransverseSection
  have hR := hX.isCurveSetting.isRetraction
  refine ⟨M + |C| * X.d, fun {b b' κ₀ f ρ t y} h0 h => ?_⟩
  have key {N : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (hN : ∀ p v, N p v ≠ 0 → X.L p v ≠ 0 ∨ X.L' p v ≠ 0) :
      spread X.σ X.d X.foot (fun t y => N (t, y) (b (X.π (t, y)))) t y =
        spread X.σ X.d X.foot (fun t y => N (t, y) (b' (X.π (t, y)))) t y := by
    rcases lt_or_ge ‖X.σ t y‖ X.d with h1 | h1
    · refine congrArg (tubeCutoff X.σ X.d t y • ·) ?_
      change N (X.foot (t, y)) (b (X.π (X.foot (t, y)))) =
        N (X.foot (t, y)) (b' (X.π (X.foot (t, y))))
      generalize hq : X.foot (t, y) = q
      by_cases h2 : q ∈ stripZeros X.σ X.π X.L X.L' I
      · rw [h (X.π q)]
        have h3 := hM q h2
        have h4 := (hC (t, y) h1).trans (mul_le_mul (le_abs_self C) h1.le (norm_nonneg _)
          (abs_nonneg C))
        rw [hq] at h4
        calc |c * (X.π q).im - t| = |(c * (X.π q).im - q.1) - (t - q.1)| := by congr 1; ring
          _ ≤ M + |C| * X.d := (abs_sub _ _).trans (add_le_add h3 h4)
      · classical
        have h3 {b : ℂ → EuclideanSpace ℂ (Fin g)} (hb : ∀ z j, z.re ∉ I j → b z j = 0) :
            N q (b (X.π q)) = 0 := by
          by_contra h3
          refine h2 (IsSeen.mem_stripZeros (χ := fun j z => if z.re ∈ I j then 1 else 0)
            ⟨b (X.π q), ?_⟩ (hq ▸ hR.eq_zero (t, y) h1) fun j z hz => by_contra fun h4 => hz
              (if_neg h4))
          have h4 : (.toLp 2 fun j => (if (X.π q).re ∈ I j then (1 : ℝ) else 0) • b (X.π q) j :
              EuclideanSpace ℂ (Fin g)) = b (X.π q) := PiLp.ext fun j => by
            by_cases h5 : (X.π q).re ∈ I j
            · simp [h5]
            · simp [h5, hb _ j h5]
          rw [h4]
          exact hN _ _ h3
        rw [h3 fun z j hz => (h0 z j hz).1, h3 fun z j hz => (h0 z j hz).2]
    · rw [spread, spread, tubeCutoff_eq_zero hR.pos (by linarith [hR.pos]), zero_smul, zero_smul]
  obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u X.v κ₀ f X.σ X.d X.foot ρ t y
  rw [mode, mode, comode, comode, (hT _).1, (hT _).1, (hT _).2, (hT _).2,
    key fun p v => .inl, key fun p v => .inr]
  exact ⟨rfl, rfl⟩

/-- Cut-off functions of the strip have bounded derivatives. -/
theorem _root_.FloerAnalysis.IsEdgeCutoff.exists_norm_fderiv_mul_le {d : ℕ} {p q : Fin d → Bool → ℝ}
    {η : Fin d → ℝ → ℝ} (hη : IsEdgeCutoff p q η) (D : ℝ) : ∃ M, ∀ {τ : ℂ → ℝ}, ContDiff ℝ ∞ τ →
      (∀ z, |τ z| ≤ 1 ∧ ‖fderiv ℝ τ z‖ ≤ D) →
        ∀ j z, ‖fderiv ℝ (fun z : ℂ => η j z.re * τ z) z‖ ≤ M := by
  have h1 (j : Fin d) : ∃ C, ∀ s, ‖deriv (η j) s‖ ≤ C :=
    ((hη.contDiff j).continuous_deriv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.deriv (.intro isCompact_Icc fun s hs => hη.eq_zero fun h =>
        hs (Ioo_subset_Icc_self h)))
  choose C hC using h1
  refine ⟨∑ j, |C j| + D, fun {τ} hτ hτ1 j z => ?_⟩
  have h2 : HasFDerivAt (fun z : ℂ => η j z.re) (deriv (η j) z.re • reCLM) z :=
    ((hη.contDiff j).differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun z : ℂ => η j z.re * τ z) _ z :=
    h2.mul (hτ.differentiable (by simp) z).hasFDerivAt
  rw [h3.fderiv, add_comm]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, norm_smul, reCLM_norm, mul_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hτ1 z).1).trans
      ((hC j _).trans ((le_abs_self _).trans ?_))
    exact Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη.mem_Icc j _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη.mem_Icc j _).2).trans (hτ1 z).2

/-- Cut-off functions of late places. -/
theorem exists_fderiv_neckPath_le : ∃ D, ∀ {ς b : ℝ}, |ς| = 1 →
    ContDiff ℝ ∞ (fun z : ℂ => neckPath (-ς) b z.im) ∧ ∀ z : ℂ, |neckPath (-ς) b z.im| ≤ 1 ∧
      ‖fderiv ℝ (fun z : ℂ => neckPath (-ς) b z.im) z‖ ≤ D := by
  obtain ⟨D, -, hD⟩ := exists_abs_deriv_neck_le
  refine ⟨D, fun {ς b} hς => ⟨contDiff_neckLeft.comp ((contDiff_const.mul imCLM.contDiff).add
    contDiff_const), fun z => ⟨abs_neckPath_le _ _ _, ?_⟩⟩⟩
  have h1 : HasFDerivAt (fun z : ℂ => neckPath (-ς) b z.im)
      (deriv neckLeft (-ς * z.im + b) • -ς • imCLM) z :=
    (contDiff_neckLeft.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
      ((imCLM.hasFDerivAt.const_mul (-ς)).add_const b)
  rw [h1.fderiv, norm_smul, norm_smul, imCLM_norm, mul_one, norm_neg, Real.norm_eq_abs ς, hς,
    mul_one]
  exact (hD _).1

variable {Z : StripSize g} {ς T κ ε : ℝ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

/-- The curve and its limit at late times. -/
private theorem IsEnd.exists_late (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hς : |ς| = 1)
    (hT : ∀ z ∈ X.Z, ς * z.im ≤ T) (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    let χ (j : Fin g) (z : ℂ) : ℝ := η j z.re * neckPath (-ς) (T + Z.r + 1 / 2) z.im
    (∃ T', ∀ p : ℝ × Y, T' ≤ ς * p.1 → X.σ p.1 p.2 = 0 ∧ IsSeen χ X.π X.L X.L' p ∨
      X'.σ p.1 p.2 = 0 ∧ IsSeen χ X'.π X'.L X'.L' p → 4 ≤ X.w p.1 p.2 ∧ 4 ≤ X'.w p.1 p.2) ∧
    ∀ {κ ε : ℝ} {f : ℂ → ℝ}, IsProfile κ f → 0 < κ → 0 < ε →
      ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ →
      (∀ᶠ t in atTop, ∀ y, 0 < X.w (ς * t) y → 0 < X'.w (ς * t) y →
        ‖√(X.μ (ς * t) y) • vortexSpinor κ f ρ X.σ X.B (ς * t) y -
          √(X'.μ (ς * t) y) • vortexSpinor κ f ρ X'.σ X'.B (ς * t) y‖ ≤ δ * ρ) →
      ∃ T, ∀ a : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ z ∈ tsupport a, T ≤ ς * z.im) →
        let b (z : ℂ) : EuclideanSpace ℂ (Fin g) := .toLp 2 fun j => χ j z • a z j
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc Z.α Z.β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        pathMean e (fun t y => X.mode he u κ f ρ b t y - X'.mode he u κ f ρ b t y) ≤ ε * E ∧
          pathMean e (fun t y => X.comode he u κ f ρ b t y - X'.comode he u κ f ρ b t y) ≤
            ε * E := by
  obtain ⟨Q, hQ, hne, hQX⟩ := h.exists_liftEnd
  obtain ⟨D, hD⟩ := exists_fderiv_neckPath_le
  obtain ⟨hD1, hD2⟩ := hD (b := T + Z.r + 1 / 2) hς
  obtain ⟨M, hM⟩ := hη.exists_norm_fderiv_mul_le D
  intro χ
  have hX' := h.isWide
  have hσ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (X'.σ 0) := hX'.isTransverseSection.contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)
  have hv' : Continuous fun y => imQ (X'.v 0 y) := imQCLM.continuous.comp
    (hX'.isCurveSetting.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
  have hend {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ t, σ t = x) : HasEnd e x σ :=
    ⟨1, one_pos, fun l => ⟨0, fun t _ y => by simp [hσ, pathDerivs_zero]⟩⟩
  have hZ : ∀ z ∈ X.Z ∪ X'.Z, ς * z.im + Z.r ≤ T + Z.r := by
    rw [h.eq_empty, union_empty]
    exact fun z hz => add_le_add_left (hT z hz) _
  have hχ (j : Fin g) : ContDiff ℝ ∞ (χ j) := ((hη.contDiff j).comp reCLM.contDiff).mul hD1
  have hχT (j : Fin g) : ∀ z ∈ tsupport (χ j), T + Z.r ≤ ς * z.im ∧
      z.re ∈ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2) := by
    refine closure_minimal (fun z hz => ⟨?_, ?_⟩)
      ((isClosed_le continuous_const (continuous_const.mul continuous_im)).inter
        (isClosed_Icc.preimage continuous_re))
    · by_contra h1
      refine right_ne_zero_of_mul hz (neckLeft_eq_zero ?_)
      linarith [not_le.1 h1]
    · by_contra h1
      refine left_ne_zero_of_mul hz (hη.eq_zero fun h2 => h1 ⟨?_, ?_⟩)
      · linarith [h2.1, (hX.hasBarriers.left j).2.1, Z.r_pos]
      · linarith [h2.2, (hX.hasBarriers.right j).2.2.1, Z.r_pos]
  refine ⟨hX.exists_four_le_weight hX' Z.r_pos (hQX X (by simp)) (hQX X' (by simp)) Z.c_pos hς
    hσ'.continuous h.hasEnd_section hσ' (hend fun t => h.isStatic.section_eq _)
    (fun _ _ => .of_forall fun _ => .rfl) hv' hv' h.hasEnd_field
    (hend fun t => by simp only [h.isStatic.field_eq (ς * t)]) (fun _ _ => rfl) hQ hne hZ hχT,
    fun {κ ε f} hf hκ hε => ?_⟩
  have hχ1 (j : Fin g) (z : ℂ) : |χ j z| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hη.mem_Icc j _).1]
    exact mul_le_one₀ (hη.mem_Icc j _).2 (abs_nonneg _) (hD2 z).1
  obtain ⟨ρ₀, δ, hδ, h1⟩ := hX.exists_pathMean_turned_sub_le hX' Z.r_pos (hQX X (by simp))
    (hQX X' (by simp)) Z.c_pos hς hσ'.continuous h.hasEnd_section hσ'
    (hend fun t => h.isStatic.section_eq _) (fun _ _ => .of_forall fun _ => .rfl) hv' hv'
    h.hasEnd_field (hend fun t => by simp only [h.isStatic.field_eq (ς * t)]) (fun _ _ => rfl) hQ
    hne hZ hf hκ hχ hχT ⟨max 1 M, fun j z => ⟨(hχ1 j z).trans (le_max_left _ _),
      (hM hD1 hD2 j z).trans (le_max_right _ _)⟩⟩ hε
  have hS (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) : spinorSMul n 1 φ = φ := by simp [spinorSMul]
  refine ⟨ρ₀, δ, hδ, fun ρ hρ h2 => ?_⟩
  have h3 := h1 ρ (fun _ => 1) hρ continuous_const (by simp) (by simpa only [hS] using h2)
  simp only [hS] at h3
  exact h3

/-- At late times the weight of the curve is large where its limit is seen by functions on the
strip. -/
theorem IsEnd.exists_four_le_weight (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hς : |ς| = 1)
    (hT : ∀ z ∈ X.Z, ς * z.im ≤ T) (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ T, ∀ (t : ℝ) (y : Y) (b : ℂ → EuclideanSpace ℂ (Fin g)), T ≤ ς * t → X'.σ t y = 0 →
      X'.L' (t, y) (cutStrip η (fun _ => 1) b (X'.π (t, y))) ≠ 0 → 4 ≤ X.w t y := by
  obtain ⟨⟨T', h1⟩, -⟩ := h.exists_late hX hς hT hη
  refine ⟨max T' (Z.c * (T + Z.r + 1)), fun t y b ht h0 hb => ?_⟩
  refine (h1 (t, y) ((le_max_left _ _).trans ht) (.inr ⟨h0, b (X'.π (t, y)), .inr ?_⟩)).1
  have hQ := h.isStatic
  have h2 : (X'.π (t, y)).im = t / Z.c := by
    have h3 : X'.σ 0 y = 0 := by rw [← hQ.section_eq t, h0]
    rw [hQ.proj_eq t y h3 (.inr fun h4 => hb (by rw [(hQ.lift_eq t y h3).2, h4]; rfl))]
  have h3 : T + Z.r + 1 ≤ ς * (t / Z.c) := by
    rw [← mul_div_assoc, le_div_iff₀' Z.c_pos]
    exact (le_max_right _ _).trans ht
  have h4 : (.toLp 2 fun j => (η j (X'.π (t, y)).re * neckPath (-ς) (T + Z.r + 1 / 2)
      (X'.π (t, y)).im) • b (X'.π (t, y)) j : EuclideanSpace ℂ (Fin g)) =
        cutStrip η (fun _ => 1) b (X'.π (t, y)) := by
    rw [h2, neckPath_apply, neckLeft_eq_one (by linarith)]
    rfl
  rwa [h4]

/-- **Late modes.** At late times the modes of a function on the strip are near those along the
limit of the curve. -/
theorem IsEnd.exists_pathMean_sub_le (h : X.IsEnd he u Z ς X')
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hς : |ς| = 1)
    (hT : ∀ z ∈ X.Z, ς * z.im ≤ T) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ∀ z, T ≤ ς * z.im → τ z = 1) (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ {ρ : ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}, ρ₀ ≤ ρ →
      X.IsNear he u κ f δ ρ A φ → X'.IsNear he u κ f δ ρ A' φ' →
      (∀ᶠ t in atTop, φ (ς * t) = φ' (ς * t)) →
      ∃ T, ∀ a : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ z ∈ tsupport a, T ≤ ς * z.im) →
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc Z.α Z.β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        pathMean e (fun t y => X.mode he u κ f ρ (cutStrip η τ a) t y -
            X'.mode he u κ f ρ (cutStrip η (fun _ => 1) a) t y) ≤ ε * E ∧
          pathMean e (fun t y => X.comode he u κ f ρ (cutStrip η τ a) t y -
            X'.comode he u κ f ρ (cutStrip η (fun _ => 1) a) t y) ≤ ε * E := by
  obtain ⟨ρ₀, δ, hδ, h1⟩ := (h.exists_late hX hς hT hη).2 hf hκ hε
  refine ⟨max ρ₀ 2, δ, hδ, fun {ρ A φ A' φ'} hρ h2 h3 h4 => ?_⟩
  obtain ⟨hρ₀, hρ2⟩ := max_le_iff.1 hρ
  obtain ⟨T', h1⟩ := h1 ρ hρ₀ (h4.mono fun t h4 y h5 h6 => by
    have h7 := (h2.norm_sub_le (ς * t, y) (hX.mem_of_weight_pos _ y h5)).2
    have h8 := (h3.norm_sub_le (ς * t, y) (h.isWide.mem_of_weight_pos _ y h6)).2
    dsimp only at h7 h8
    rw [← h4] at h8
    rw [norm_sub_rev] at h7
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h7 h8).trans ?_)
    nlinarith)
  refine ⟨max T' (T + Z.r + 1), fun a ha hac hT' => ?_⟩
  have h5 {τ' : ℂ → ℝ} (hτ' : ∀ z, T ≤ ς * z.im → τ' z = 1) : cutStrip η τ' a = fun z =>
      .toLp 2 fun j => (η j z.re * neckPath (-ς) (T + Z.r + 1 / 2) z.im) • a z j := by
    refine funext fun z => PiLp.ext fun j => ?_
    by_cases hz : a z = 0
    · simp [cutStrip, hz]
    · have h6 := (le_max_right _ _).trans (hT' z (subset_tsupport a hz))
      change (η j z.re * τ' z) • a z j = (η j z.re * _) • a z j
      rw [hτ' z (by linarith [Z.r_pos]), neckPath_apply, neckLeft_eq_one (by linarith)]
  rw [h5 hτ, h5 fun _ _ => rfl]
  exact h1 a ha hac fun z hz => (le_max_left _ _).trans (hT' z hz)

end SeibergWitten.VortexSurface.WideCurve
