/-
Bounds for the coefficients of the wall behind an edge.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeRate

/-!
# Bounds for walls

The coefficients of the wall behind an edge are near those in the linearised equation, and they
change slowly with the time.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueezedStrip.exists_edgeMass_bounds`
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {σ K κ ℓ η k d δ w c μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {X : ℂ → ℂ} {ξ : ℝ × ℝ → ℂ}
  {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}

theorem IsEdgeField.fderiv_guideField (N : IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J)
    (H : IsSqueezedStrip w δ k d ν r) (hℓ : 0 < ℓ) (hq : (edgeTime c z).2 ∈ Ioo 0 D) (a : ℂ) :
    fderiv ℝ (fun z => (guideField ξ U (edgeTime c z)).2) z a =
      fderiv ℝ (fun q => (guideField ξ V q).2) (edgeTime c z) (edgeTime c a) := by
  have h1 : (fun z => (guideField ξ U (edgeTime c z)).2) =ᶠ[𝓝 z]
      fun z => (guideField ξ V (edgeTime c z)).2 := by
    filter_upwards [eventually_edgeTime_mem hq] with x hx
      using congrArg Prod.snd (N.guideField_eq hx)
  rw [h1.fderiv_eq]
  exact fderiv_comp_edgeTime (f := fun q => (guideField ξ V q).2)
    ((N.toIsSqueezedGuide.contDiffAt_guideField H hℓ hq).snd.differentiableAt (by simp)) a

end

variable {σ K κ ℓ k d δ w : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ} {X : ℂ → ℂ}

/-- In the neck the logarithmic derivative of the field changes slowly with the time. -/
theorem IsSqueezedStrip.exists_quotient_bound (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ},
      IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V → μ ≤ μ₀ →
      ∀ q : ℝ × ℝ, q.2 ∈ Ico (D - μ * (d + 1)) D →
      let v (q : ℝ × ℝ) : ℝ := (guideField ξ V q).2
      let f (q : ℝ × ℝ) : ℝ := fderiv ℝ v q (0, 1) / v q
      DifferentiableAt ℝ f q ∧ |fderiv ℝ f q (1, 0)| ≤ C / μ * Real.exp (-κ * |q.1|) := by
  obtain ⟨F, μ₁, hF, hμ₁, h1⟩ := H.exists_frame_bounds hσ hK hκ hℓ
  obtain ⟨P, μ₂, hP, hμ₂, h2⟩ := H.exists_isGraphPoint_guide hσ hK hκ hℓ
  have hd := H.one_le
  refine ⟨2 * (K + 2 * F * (K * (d + 1))), min μ₁ μ₂, ?_, lt_min hμ₁ hμ₂,
    fun {η μ D h ξ V} G hμ q hq => ?_⟩
  · have : 0 ≤ 2 * F * (K * (d + 1)) := by positivity
    linarith
  obtain ⟨m1, m2⟩ := le_min_iff.1 hμ
  have hμ0 := G.isStripHeight.pos
  have hμ1 := G.isStripHeight.le_one
  have hq' : q.2 ∈ Ioo μ D := ⟨by linarith [G.isStripHeight.lt, hq.1], hq.2⟩
  have hq0 : q.2 ∈ Ioo 0 D := ⟨hμ0.trans hq'.1, hq.2⟩
  intro v f
  have e1 := (h2 G m2 q hq0).1.mem
  have e2 := G.abs_fderiv_guideField_le H hℓ (by linarith) hq
  have e3 := G.isGuide.abs_fderiv_le q.1 q.2 hq'
  have e4 : |fderiv ℝ v q (0, 1)| ≤ 2 * F / μ := by
    obtain ⟨-, -, -, e5, -⟩ := h1 G m1 q hq0 (0, 1) (by simp) (by simp)
    rw [← G.fderiv_guideField H hℓ hq0 (0, 1)] at e5
    refine e5.trans ?_
    rw [mul_comm 2 F, mul_div_assoc]
    gcongr
    split_ifs
    · rw [le_div_iff₀ hμ0]
      linarith
    · rw [abs_one, le_div_iff₀ hμ0, add_mul, div_mul_cancel₀ _ hμ0.ne']
      linarith
  have e5 : |fderiv ℝ (fun q => fderiv ℝ v q (0, 1)) q (1, 0)| ≤ K / μ * Real.exp (-κ * |q.1|) := by
    refine e3.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    split_ifs
    exacts [le_div_self (by linarith) hμ0 hμ1, le_rfl]
  have e6 : ContDiffAt ℝ ∞ v q := (G.contDiffAt_guideField H hℓ hq0).snd
  have e7 : DifferentiableAt ℝ (fun q => fderiv ℝ v q (0, 1)) q :=
    ((e6.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have e8 : DifferentiableAt ℝ v q := e6.differentiableAt (by simp)
  have e9 : v q ≠ 0 := by linarith [e1.1]
  have f1 := e7.hasFDerivAt.hasLineDerivAt ((1 : ℝ), (0 : ℝ))
  have f2 := e8.hasFDerivAt.hasLineDerivAt ((1 : ℝ), (0 : ℝ))
  have e14 : DifferentiableAt ℝ f q := by
    simp only [f, div_eq_mul_inv]
    exact e7.mul (e8.inv e9)
  have f3 := HasDerivAt.unique (e14.hasFDerivAt.hasLineDerivAt ((1 : ℝ), (0 : ℝ)))
    (HasDerivAt.div f1 f2 (by simpa using e9))
  simp only [zero_smul, add_zero] at f3
  have e10 : |v q| ≤ 1 := by rw [abs_of_pos] <;> linarith [e1.1, e1.2]
  have e11 : 1 / 2 ≤ v q ^ 2 :=
    (by norm_num : (1 / 2 : ℝ) ≤ (15 / 16) ^ 2).trans (pow_le_pow_left₀ (by norm_num) e1.1 2)
  refine ⟨e14, (congrArg abs f3).trans_le ?_⟩
  rw [abs_div, abs_of_pos (by linarith : 0 < v q ^ 2), div_le_iff₀ (by linarith)]
  have e12 : |fderiv ℝ (fun q => fderiv ℝ v q (0, 1)) q (1, 0) * v q| ≤
      K / μ * Real.exp (-κ * |q.1|) * 1 := by
    rw [abs_mul]
    gcongr
  have e13 : |fderiv ℝ v q (0, 1) * fderiv ℝ v q (1, 0)| ≤
      2 * F / μ * (K * (d + 1) * Real.exp (-κ * |q.1|)) := by
    rw [abs_mul]
    gcongr
  refine ((abs_sub _ _).trans (add_le_add e12 e13)).trans ?_
  calc _ = 2 * (K + 2 * F * (K * (d + 1))) / μ * Real.exp (-κ * |q.1|) * (1 / 2) := by ring
    _ ≤ _ := by gcongr

/-- The coefficients of the wall change slowly with the time. -/
theorem IsSqueezedStrip.exists_edgeMass_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) :
    ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η c μ D : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V U : ℝ × ℂ × ℝ → ℂ × ℝ} {W : Set (ℝ × ℂ × ℝ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ},
      IsEdgeField σ K κ ℓ η k d δ c μ D ν r h X ξ V U W J → μ ≤ μ₀ → ∀ z ∈ edgeStrip ℓ c μ D,
      z.re < 0 →
      let ν' := stripTurn μ ν h
      let q := edgeTime c z
      let u := (guideField ξ V q).2
      let g := turnRate (guideTurn ν' ξ q) (fderiv ℝ ν' (ξ q, q.2) (fderiv ℝ ξ q (0, -c), -c))
      let u' := (fderiv ℝ V (q.1, ξ q, q.2) (0, fderiv ℝ ξ q (0, -c), -c)).2
      let m := edgeMass c d μ D ν' ξ U
      let c' := edgeShear c ν' ξ
      |m z - (g.im / 2 + u' / u)| ≤ C ∧ |2 * c' z - g.re| ≤ C ∧ |m z| ≤ C / μ ∧ |c' z| ≤ C / μ ∧
        |fderiv ℝ m z I| ≤ C / μ * Real.exp (-κ / 2 * |z.im|) ∧
        |fderiv ℝ c' z I| ≤ C / μ * Real.exp (-κ / 2 * |z.im|) := by
  obtain ⟨A, μ₁, hA, hμ₁, h1⟩ := H.exists_edgeRate_bounds (ℓ := ℓ) (X := X) hσ hK hκ
  obtain ⟨F, μ₂, hF, hμ₂, h2⟩ := H.exists_frame_bounds hσ hK hκ hℓ
  obtain ⟨P, μ₃, hP, hμ₃, h3⟩ := H.exists_isGraphPoint_guide hσ hK hκ hℓ
  obtain ⟨B, μ₄, hB, hμ₄, h4⟩ := H.exists_quotient_bound hσ hK hκ hℓ
  refine ⟨A + 4 * F + B, min μ₁ (min μ₂ (min μ₃ μ₄)), by linarith, by positivity,
    fun {η c μ D h ξ V U W J} N hμ z hz hz0 => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ ∧ μ ≤ μ₄ := by simpa using hμ
  have hc := N.scale_pos
  have hG := N.toIsSqueezedGuide
  have hμ0 := hG.isStripHeight.pos
  intro ν' q u g u' m c'
  have hq : q.2 ∈ Ioo 0 D := N.edgeTime_mem_pos hz hz0
  obtain ⟨a1, a2, a3⟩ := h1 N m1 z hz hz0
  obtain ⟨-, -, -, b1, -⟩ := h2 hG m2 q hq (0, -c) (by simp) (by
    simpa [abs_of_pos hc] using N.scale_mem.2)
  have c1 := (h3 hG m3 q hq).1.mem
  set R : ℂ → ℂ := fun z => stripRate ν' (ξ (edgeTime c z), (edgeTime c z).2)
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = Real.smoothTransition ((q.2 - D) / μ + d + 1) := ⟨_, rfl⟩
  have hχ0 : 0 ≤ χ := hχ ▸ Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := hχ ▸ Real.smoothTransition.le_one _
  have i1 : edgeTime c 1 = (0, -c) := by simp [edgeTime]
  have d1 : fderiv ℝ (fun z => (guideField ξ U (edgeTime c z)).2) z 1 = u' := by
    rw [N.fderiv_guideField H hℓ hq, hG.fderiv_guideField H hℓ hq, i1]
  have d2 : (guideField ξ U (edgeTime c z)).2 = u := congrArg Prod.snd (N.guideField_eq hq)
  have d3 : m z = -(c / 2) * (R z).im + χ * (u' / u) := by
    simp only [m, edgeMass, d1, d2, hχ]
    rfl
  have hu : |u⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith [c1.1] : 0 < u)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [c1.1])
  have d4 : |u' / u| ≤ 4 * F / μ := by
    have e1 : |u'| ≤ F * (2 / μ) := by
      refine b1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have := hG.isStripHeight.le_one
      split_ifs
      · rw [le_div_iff₀ hμ0]
        linarith
      · rw [abs_neg, abs_of_pos hc, le_div_iff₀ hμ0, add_mul, div_mul_cancel₀ _ hμ0.ne']
        linarith [N.scale_mem.2]
    rw [div_eq_mul_inv, abs_mul]
    calc _ ≤ F * (2 / μ) * 2 := by gcongr
      _ = _ := by ring
  have d5 : |(χ - 1) * (u' / u)| ≤ 2 * F := by
    obtain ht | ht := le_or_gt q.2 (D - μ * d)
    · rw [if_pos ht, mul_one] at b1
      rw [abs_mul, div_eq_mul_inv, abs_mul]
      calc _ ≤ 1 * (F * 2) := by
            gcongr
            rw [abs_le]
            constructor <;> linarith
        _ = _ := by ring
    · rw [hχ, Real.smoothTransition.one_of_one_le, sub_self, zero_mul, abs_zero]
      · linarith
      · have : -d ≤ (q.2 - D) / μ := by
          rw [le_div_iff₀ hμ0]
          linarith
        linarith
  have d6 : |c| ≤ 1 := by rw [abs_of_pos hc]; exact N.scale_mem.2
  have hU (z : ℂ) (hz : z ∈ edgeStrip ℓ c μ D) : (guideField ξ U (edgeTime c z)).2 ≠ 0 := by
    obtain hz' | hz' := lt_or_ge z.re 0
    · have ht := N.edgeTime_mem_pos hz hz'
      rw [N.guideField_eq ht]
      linarith [(h3 hG m3 _ ht).1.mem.1]
    · rw [(N.guideField_page H hz hz').2.1]
      exact one_ne_zero
  have hO := (isOpen_edgeStrip ℓ c μ D).mem_nhds hz
  obtain ⟨f1, f2⟩ := N.contDiffOn_edgeMass H hU
  have f3 : HasDerivAt (fun s : ℝ => m (z + s • I)) (fderiv ℝ m z I) 0 :=
    ((f1.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt I
  have f4 : HasDerivAt (fun s : ℝ => c' (z + s • I)) (fderiv ℝ c' z I) 0 :=
    ((f2.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt I
  have f5 : HasDerivAt (fun s : ℝ => R (z + s • I)) (fderiv ℝ R z I) 0 :=
    (((N.contDiffOn_edgeRate H).contDiffAt hO).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : m z - (g.im / 2 + u' / u) = -((g + c * R z).im / 2) + (χ - 1) * (u' / u) := by
      rw [d3, add_im, im_ofReal_mul]
      ring
    have e2 : |(g + c * R z).im / 2| ≤ A := by
      rw [abs_div, abs_two]
      linarith [(abs_im_le_norm _).trans a2]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  · have e1 : 2 * c' z - g.re = -(g + c * R z).re := by
      rw [add_re, re_ofReal_mul]
      simp only [c', edgeShear]
      ring
    rw [e1, abs_neg]
    linarith [(abs_re_le_norm _).trans a2]
  · rw [d3]
    have e1 : |-(c / 2) * (R z).im| ≤ 1 * (A / μ) := by
      rw [abs_mul]
      gcongr
      · rw [abs_neg, abs_div, abs_two]
        linarith
      · exact (abs_im_le_norm _).trans a1
    have e2 : |χ * (u' / u)| ≤ 1 * (4 * F / μ) := by
      rw [abs_mul, abs_of_nonneg hχ0]
      gcongr
    refine ((abs_add_le _ _).trans (add_le_add e1 e2)).trans ?_
    rw [one_mul, one_mul, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hμ0.le
  · have e1 : |c' z| ≤ 1 * (A / μ) := by
      simp only [c', edgeShear]
      rw [abs_mul]
      gcongr
      · rw [abs_neg, abs_div, abs_two]
        linarith
      · exact (abs_re_le_norm _).trans a1
    rw [one_mul] at e1
    refine e1.trans ?_
    gcongr
    linarith
  · have e2 := imCLM.hasFDerivAt.comp_hasDerivAt 0 f5
    have e3 (s : ℝ) : edgeTime c (z + s • I) = q + s • (c, (0 : ℝ)) := by
      simp [edgeTime, q]
      ring
    have e8 (s : ℝ) : Real.smoothTransition (((edgeTime c (z + s • I)).2 - D) / μ + d + 1) = χ := by
      rw [hχ, e3]
      simp
    obtain ⟨L, e4, e5⟩ : ∃ L, HasDerivAt (fun s : ℝ => χ *
        (fderiv ℝ (fun z => (guideField ξ U (edgeTime c z)).2) (z + s • I) 1 /
          (guideField ξ U (edgeTime c (z + s • I))).2)) L 0 ∧
        |L| ≤ B / μ * Real.exp (-κ / 2 * |z.im|) := by
      obtain ht | ht := lt_or_ge q.2 (D - μ * (d + 1))
      · have e9 : χ = 0 := by
          rw [hχ, Real.smoothTransition.zero_of_nonpos]
          rw [add_assoc, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hμ0]
          linarith
        refine ⟨0, ?_, by rw [abs_zero]; positivity⟩
        simp only [e9, zero_mul]
        exact hasDerivAt_const 0 0
      · obtain ⟨e9, e10⟩ := h4 hG m4 q ⟨ht, hq.2⟩
        set f : ℝ × ℝ → ℝ := fun q =>
          fderiv ℝ (fun q => (guideField ξ V q).2) q (0, 1) / (guideField ξ V q).2
        have e11 : HasDerivAt (fun s : ℝ => f (q + s • (c, (0 : ℝ)))) (fderiv ℝ f q (c, 0)) 0 :=
          e9.hasFDerivAt.hasLineDerivAt (c, 0)
        have e12 (s : ℝ) : fderiv ℝ (fun z => (guideField ξ U (edgeTime c z)).2) (z + s • I) 1 /
            (guideField ξ U (edgeTime c (z + s • I))).2 = -c * f (q + s • (c, (0 : ℝ))) := by
          have e13 : (edgeTime c (z + s • I)).2 ∈ Ioo 0 D := by rw [e3]; simpa using hq
          have e14 : edgeTime c 1 = -c • ((0 : ℝ), (1 : ℝ)) := by simp [edgeTime]
          rw [N.fderiv_guideField H hℓ e13, N.guideField_eq e13, e14, map_smul, e3, smul_eq_mul,
            mul_div_assoc]
        refine ⟨_, ((e11.const_mul (-c)).const_mul χ).congr_of_eventuallyEq (.of_forall fun s => by
          beta_reduce
          rw [e12]), ?_⟩
        have e13 : fderiv ℝ f q (c, 0) = c * fderiv ℝ f q (1, 0) := by
          rw [← smul_eq_mul, ← map_smul]
          simp
        rw [e13, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hχ0]
        calc _ ≤ 1 * (1 * (1 * (B / μ * Real.exp (-κ * |q.1|)))) := by gcongr
          _ ≤ _ := by
            rw [one_mul, one_mul, one_mul]
            exact mul_le_mul_of_nonneg_left (exp_edgeTime_le hκ N.scale_mem.1 z) (by positivity)
    have e6 := f3.unique (((e2.const_mul (-(c / 2))).add e4).congr_of_eventuallyEq
      (.of_forall fun s => by
        simp only [m, edgeMass, e8]
        rfl))
    rw [e6]
    have e7 : |-(c / 2) * (fderiv ℝ R z I).im| ≤ 1 * (A / μ * Real.exp (-κ / 2 * |z.im|)) := by
      rw [abs_mul]
      gcongr
      · rw [abs_neg, abs_div, abs_two]
        linarith
      · exact (abs_im_le_norm _).trans a3
    refine ((abs_add_le _ _).trans (add_le_add e7 e5)).trans ?_
    rw [one_mul, ← add_mul, ← add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hμ0.le)
      (Real.exp_pos _).le
  · have e1 := f4.unique ((reCLM.hasFDerivAt.comp_hasDerivAt 0 f5).const_mul (-(c / 2)))
    have e7 : |-(c / 2) * (fderiv ℝ R z I).re| ≤ 1 * (A / μ * Real.exp (-κ / 2 * |z.im|)) := by
      rw [abs_mul]
      gcongr
      · rw [abs_neg, abs_div, abs_two]
        linarith
      · exact (abs_re_le_norm _).trans a3
    rw [e1]
    refine e7.trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hμ0.le)
      (Real.exp_pos _).le

end SeibergWitten.HeegaardPlug
