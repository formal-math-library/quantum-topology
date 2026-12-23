/-
The one-forms of guides change slowly.
-/
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckChange

/-!
# The one-forms of guides change slowly

A guide leads a moving curve from the edge of a holomorphic disc to a handle of the size `μ`. The
one-form that turns the lines changes with the edge. We show that its change in the time is of the
order `μ`, and that it falls exponentially.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_abs_fderiv_cutForm_le`
-/

open FloerAnalysis Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The change of a one-form in the neck, if the angle is `b`, its derivative in the neck is `g` and
the edge has the speed `v`. -/
private theorem abs_deriv_neck_le {b g θ v : ℝ → ℝ} {s b' g' v' B e m q c F w x y : ℝ} (hw : 0 < w)
    (hm : 0 < m) (hb : HasDerivAt b b' s) (hg : HasDerivAt g g' s) (hθ : HasDerivAt θ (v s) s)
    (hv : HasDerivAt v v' s) (hB : |b s| ≤ B) (hgB : |g s| ≤ B) (he : |b'| ≤ e) (hge : |g'| ≤ e)
    (hve : |v s| ≤ e) (hve' : |v'| ≤ e) (hF : |F| ≤ 1) (hy : |y| ≤ m ^ 2) (hq : |q| ≤ c) :
    let a := deriv (fun s => ((1 - Real.cos (b s)) * y, -Real.sin (b s) / m * y -
      Real.sin (b s) * g s * (v s * q) * (w / (2 * π) * Real.sin (2 * π * (x - F * θ s) / w)))) s
    |a.1| / m + |a.2| ≤ (B + 1) * (m * |b'|) +
      B * c * e * ((2 * e + B) * (w / (2 * π)) + B * e) := by
  have hB0 := (abs_nonneg _).trans hB
  have he0 := (abs_nonneg _).trans he
  have hc0 := (abs_nonneg _).trans hq
  have h1 := (hb.cos.const_sub 1).mul_const y
  have h2 := ((hb.sin.fun_neg.div_const m).mul_const y).fun_sub (((hb.sin.fun_mul hg).fun_mul
    (hv.mul_const q)).fun_mul (((((hθ.const_mul F).const_sub x).const_mul (2 * π)).div_const
      w).sin.const_mul (w / (2 * π))))
  intro a
  have h3 : a = _ := (h1.prodMk h2).deriv
  have h4 := Real.abs_sin_le_abs.trans hB
  have h5 := Real.abs_cos_le_one (b s)
  have h6 := Real.abs_sin_le_one (2 * π * (x - F * θ s) / w)
  have h7 := Real.abs_cos_le_one (2 * π * (x - F * θ s) / w)
  have hπ := Real.pi_pos
  rw [h3]
  generalize Real.sin (2 * π * (x - F * θ s) / w) = S, Real.cos (2 * π * (x - F * θ s) / w) = C,
    Real.sin (b s) = S', Real.cos (b s) = C' at *
  have e1 : |(-(-S' * b')) * y| / m ≤ B * |b'| * m ^ 2 / m := by
    rw [neg_mul, neg_mul, neg_mul, neg_neg, abs_mul, abs_mul]
    gcongr
  have e2 : |-(C' * b') / m * y| ≤ 1 * |b'| / m * m ^ 2 := by
    rw [abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos hm]
    gcongr
  have e3 : |((C' * b' * g s + S' * g') * (v s * q) + S' * g s * (v' * q)) * (w / (2 * π) * S)| ≤
      ((1 * e * B + B * e) * (e * c) + B * B * (e * c)) * (w / (2 * π) * 1) := by
    rw [abs_mul, abs_mul _ S, abs_of_pos (by positivity : 0 < w / (2 * π))]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (S' * g s), abs_mul (v s), abs_mul v', abs_mul S']
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul C', abs_mul S']
    gcongr
  have e4 : |S' * g s * (v s * q) * (w / (2 * π) * (C * (2 * π * -(F * v s) / w)))| ≤
      B * B * (e * c) * (1 * (1 * e)) := by
    rw [show w / (2 * π) * (C * (2 * π * -(F * v s) / w)) = -(C * (F * v s)) by field_simp]
    rw [abs_mul, abs_mul (S' * g s), abs_mul (v s), abs_neg, abs_mul C, abs_mul F, abs_mul S']
    gcongr
  calc _ ≤ B * |b'| * m ^ 2 / m + (1 * |b'| / m * m ^ 2 +
        (((1 * e * B + B * e) * (e * c) + B * B * (e * c)) * (w / (2 * π) * 1) +
          B * B * (e * c) * (1 * (1 * e)))) :=
        add_le_add e1 ((abs_sub _ _).trans (add_le_add e2 ((abs_add_le _ _).trans
          (add_le_add e3 e4))))
    _ = _ := by
        field_simp
        ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ}
  {w δ σ κ ℓ : ℝ}

/-- The change of the one-forms behind the front. -/
private theorem exists_neck (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 3 ≤ d)
    (H : Handle w d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      ∀ s, ∀ p : ℂ × ℝ, |p.1.im| ≤ h p.2 → p.2 ∈ Ioo μ D →
        let a := deriv (fun s => (edgeGuide w σ μ d D ν h f).form (s, p)) s
        |a.1| / √(h p.2) + |a.2| ≤ K * μ * Real.exp (-κ * |s|) := by
  obtain ⟨K, hK1, hK⟩ := hν.exists_jetLE_neckAngle hδ hκ hℓ C hd H
  obtain ⟨K', hK1', hK'⟩ := H.exists_jetLE_stretch hd
  refine ⟨(K + 1) * K + K ^ 3 * K' * K * (3 * K * (w / (2 * π)) + K * K), by positivity, ?_⟩
  filter_upwards [hK, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with μ hK hμ hμ1 D f hf hD
  replace hμ : 0 < μ := hμ
  intro h s p hp hpt a
  have hθ := hf.contDiff_re hℓ
  have hθ1 := (contDiff_infty_iff_deriv.1 hθ).2
  have hS := H.stretch_pos
  obtain ⟨h1, h2⟩ := hK D f hf hD s
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 p.2 hpt
  have hE (s : ℝ) := form_edgeGuide (w := w) (d := d) (x := (s, p)) hf hℓ
    (by rcases hσ with rfl | rfl <;> norm_num) hμ H.contDiff_stretch hS
      (fun s t ht => ((hK D f hf hD s).2 t ht).2.1) hpt
  simp only [neckForm, shearForm] at hE
  simp only at h1 h3 h4 h5 h6 h7
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  set β := neckAngle H.stretch μ d θ
  set r := (D - p.2) / μ
  set B := if p.2 ≤ D - μ * d then K * μ else K
  have ha : a = deriv (fun s => ((1 - Real.cos (β (s, r))) * p.1.im,
      -Real.sin (β (s, r)) / (μ * H.stretch r) * p.1.im -
        Real.sin (β (s, r)) * fderiv ℝ β (s, r) (0, 1) *
          (deriv θ s * (σ * μ ^ 2 * neckArea H.stretch d r)) *
            (w / (2 * π) * Real.sin (2 * π * (p.1.re - neckFade d r * θ s) / w)))) s := by
    refine congrArg (deriv · s) (funext fun s => (hE s).trans (Prod.ext rfl ?_))
    field_simp
    rfl
  set q : ℝ × ℝ := (s, r)
  have hi : HasDerivAt (fun s : ℝ => (s, r)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s r)
  have e0 : 0 < Real.exp (-κ * |s|) := Real.exp_pos _
  have e1 : Real.exp (-κ * |s|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have e2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have e3 : K * Real.exp (-κ * |s|) ≤ K := mul_le_of_le_one_right (by linarith) e1
  have e4 : 0 < μ * H.stretch r := mul_pos hμ (hS r)
  have e5 : h p.2 = (μ * H.stretch r) ^ 2 := (mul_pow _ _ _).symm
  have hB : B ≤ K ∧ B * (μ * H.stretch r) ^ 2 ≤ K ^ 3 * μ := by
    simp only [B]
    split_ifs with h8
    · refine ⟨mul_le_of_le_one_right (by linarith) hμ1.2, ?_⟩
      calc _ ≤ K * μ * K ^ 2 := by gcongr
        _ = _ := by ring
    · have h9 : r ≤ d := by
        rw [div_le_iff₀ hμ]
        linarith
      refine ⟨le_rfl, ?_⟩
      rw [H.stretch_eq_one r h9, mul_one, sq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hμ.le
      exact (mul_le_of_le_one_right (by linarith) hμ1.2).trans (le_self_pow₀ hK1 (by norm_num))
  have h8 : |fderiv ℝ (fun y => fderiv ℝ β y (0, 1)) q (1, 0)| ≤ K * Real.exp (-κ * |s|) := by
    have h9 : fderiv ℝ (fun y => fderiv ℝ β y (0, 1)) q (1, 0) =
        fderiv ℝ (fun y => fderiv ℝ β y (1, 0)) q (0, 1) :=
      dirDeriv_comm (contDiffAt_infty.1 h6.1 2)
    rw [h9]
    exact (h5.abs_fderiv_le e2).trans_eq (mul_one _)
  have h9 := h1 0 (by norm_num)
  have h10 := h1 1 (by norm_num)
  rw [iteratedDeriv_zero] at h9
  rw [iteratedDeriv_one] at h10
  have h11 := ((h6.1.fderiv_right (m := ∞) (by norm_cast)).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).differentiableAt (by simp)
  rw [ha, e5, Real.sqrt_sq e4.le]
  have h13 : HasDerivAt (fun s => β (s, r)) (fderiv ℝ β q (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (l := β) (f := fun s => (s, r)) s
      (h6.1.differentiableAt (by simp)).hasFDerivAt hi
  have h14 := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, r)) s h11.hasFDerivAt hi
  have h12 := abs_deriv_neck_le (b := fun s => β (s, r)) (g := fun s => fderiv ℝ β (s, r) (0, 1))
    (θ := θ) (v := deriv θ) (q := σ * μ ^ 2 * neckArea H.stretch d r)
    (c := K' * (μ * H.stretch r) ^ 2) (F := neckFade d r) (x := p.1.re) hw e4
    h13 h14 (hθ.differentiable (by simp) s).hasDerivAt
    (hθ1.differentiable (by simp) s).hasDerivAt h6.abs_le
    ((h6.abs_fderiv_le e2).trans_eq (mul_one _)) h5.abs_le h8 h9 h10 ?_ (hp.trans_eq e5) ?_
  refine h12.trans ?_
  · have hB0 := h6.nonneg
    have h15 : μ * H.stretch r * |fderiv ℝ β q (1, 0)| ≤ μ * (K * Real.exp (-κ * |s|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h7 hμ.le
    have h16 : 0 ≤ B * (μ * H.stretch r) ^ 2 := by positivity
    rw [mul_left_comm B K', mul_comm K']
    generalize B * (μ * H.stretch r) ^ 2 = X at hB h16 ⊢
    obtain ⟨h17, h18⟩ := hB
    calc _ ≤ (K + 1) * (μ * (K * Real.exp (-κ * |s|))) + K ^ 3 * μ * K' *
          (K * Real.exp (-κ * |s|)) * ((2 * K + K) * (w / (2 * π)) + K * K) := by gcongr
      _ = _ := by ring
  · have h15 := neckFade_mem_Icc d r
    exact abs_le.2 ⟨by linarith [h15.1], h15.2⟩
  · have h15 : |neckArea H.stretch d r| ≤ K' * H.stretch r ^ 2 :=
      (hK' q (div_nonneg (by linarith [hpt.2]) hμ.le)).2.2.2.abs_le
    have h16 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_mul, abs_mul, h16, one_mul, abs_of_nonneg (sq_nonneg μ)]
    calc _ ≤ μ ^ 2 * (K' * H.stretch r ^ 2) := by gcongr
      _ = _ := by ring

/-- The change of the one-forms in the front. -/
private theorem exists_front (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      ∀ s, ∀ p : ℂ × ℝ, |p.1.im| ≤ h p.2 → p.2 ∈ Ioc 0 μ →
        let a := deriv (fun s => (edgeGuide w σ μ d D ν h f).form (s, p)) s
        |a.1| / √(h p.2) + |a.2| ≤ K * μ * Real.exp (-κ * |s|) := by
  obtain ⟨k, ε, hk, hε, A, hA, hE⟩ := hν.exists_form_edgeGuide_eq hw hδ hP hσ hκ hℓ C hd H
  have ho := isOpen_thinStrip (k + 1)
  have hA0 : HasUniformDerivBounds ⊤ A (thinStrip (k + 1)) := by
    simpa using hA 0 ⟨by linarith, hκ.le⟩
  obtain ⟨K₁, hK₁, h1⟩ :=
    (bounds_exp_smul_fderiv ho hA0 (hA κ ⟨by linarith, le_rfl⟩)).exists_norm_le
  obtain ⟨K₂, hK₂, h2⟩ :=
    (bounds_exp_smul_fderiv ho hA0 (hA (-κ) ⟨le_rfl, by linarith⟩)).exists_norm_le
  have h3 (i) (x) (hx : x ∈ thinStrip (k + 1)) :
      ‖fderiv ℝ (A i) x (1, 0)‖ ≤ (K₁ + K₂) * Real.exp (-κ * |x.1|) := by
    have h3 (c : ℝ) : ‖fderiv ℝ (A i) x (1, 0)‖ =
        ‖Real.exp (c * x.1) • fderiv ℝ (A i) x (1, 0)‖ * Real.exp (-(c * x.1)) := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_right_comm, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    rcases abs_cases x.1 with h4 | h4
    · rw [h3 κ, h4.1, ← neg_mul]
      exact mul_le_mul_of_nonneg_right ((h1 i x hx).trans (le_add_of_nonneg_right hK₂))
        (Real.exp_pos _).le
    · rw [h3 (-κ), h4.1, ← mul_neg]
      exact mul_le_mul_of_nonneg_right ((h2 i x hx).trans (le_add_of_nonneg_left hK₁))
        (Real.exp_pos _).le
  refine ⟨(K₁ + K₂) * ((√(k * Real.exp (-2)))⁻¹ + 1), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with μ hμ D f hf hD
  intro h s p hp hpt a
  let i : {q : ℝ × ℝ × (ℝ × ℝ → ℂ) // q.1 ∈ Ioo 0 ε ∧ IsEdge σ κ ℓ C ν q.2.2 ∧
    IsNeck H q.1 q.2.1 ν} := ⟨(μ, D, f), hμ, hf, hD⟩
  obtain ⟨hμ1, h4, h5, -⟩ := hE i
  have hμ0 : 0 < μ := hμ.1
  have h6 : p.2 / μ ∈ Ioc 0 1 := ⟨div_pos hpt.1 hμ0, (div_le_one hμ0).2 hpt.2⟩
  have h7 : h p.2 = k * Real.exp (-2 * (p.2 / μ)) := by
    have h7 := h4 (p.2 / μ) (by linarith [h6.2])
    rwa [show i.1.1 * (p.2 / μ) = p.2 from mul_div_cancel₀ _ hμ0.ne'] at h7
  have h8 (s : ℝ) : (s, p.1, p.2 / μ) ∈ thinStrip (k + 1) := by
    refine ⟨trivial, ?_, h6.1, by linarith [h6.2]⟩
    have h9 : k * Real.exp (-2 * (p.2 / μ)) ≤ k :=
      mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 (by linarith [h6.1]))
    exact hp.trans_lt (by linarith)
  have h9 (s : ℝ) : (edgeGuide w σ μ d D ν h f).form (s, p) =
      (μ ^ 2 * (A i (s, p.1, p.2 / μ)).1, μ * (A i (s, p.1, p.2 / μ)).2) := by
    have h9 := h5 (s, p.1, p.2 / μ) (h8 s)
    rwa [show i.1.1 * (p.2 / μ) = p.2 from mul_div_cancel₀ _ hμ0.ne'] at h9
  have h10 : HasDerivAt (fun s => A i (s, p.1, p.2 / μ))
      (fderiv ℝ (A i) (s, p.1, p.2 / μ) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.1, p.2 / μ)) s
      (((hA0.1 i).contDiffAt (ho.mem_nhds (h8 s))).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (p.1, p.2 / μ)))
  have h11 : a = (μ ^ 2 * (fderiv ℝ (A i) (s, p.1, p.2 / μ) (1, 0)).1,
      μ * (fderiv ℝ (A i) (s, p.1, p.2 / μ) (1, 0)).2) := by
    refine (congrArg (deriv · s) (funext h9)).trans ?_
    exact ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h10).const_mul
      (μ ^ 2)).prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        h10).const_mul μ)).deriv
  have h12 := h3 i (s, p.1, p.2 / μ) (h8 s)
  rw [h11]
  generalize fderiv ℝ (A i) (s, p.1, p.2 / μ) (1, 0) = v at h12 ⊢
  have h13 : √(k * Real.exp (-2)) ≤ √(h p.2) := by
    rw [h7]
    gcongr
    linarith [h6.2]
  have h14 : |μ ^ 2 * v.1| ≤ μ * ((K₁ + K₂) * Real.exp (-κ * |s|)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg μ)]
    exact mul_le_mul (by nlinarith) ((norm_fst_le v).trans h12) (abs_nonneg _) hμ0.le
  have h15 : |μ * v.2| ≤ μ * ((K₁ + K₂) * Real.exp (-κ * |s|)) := by
    rw [abs_mul, abs_of_pos hμ0]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le v).trans h12) hμ0.le
  calc _ ≤ μ * ((K₁ + K₂) * Real.exp (-κ * |s|)) / √(k * Real.exp (-2)) +
        μ * ((K₁ + K₂) * Real.exp (-κ * |s|)) :=
        add_le_add (div_le_div₀ (by positivity) h14 (by positivity) h13) h15
    _ = _ := by ring

/-- **The one-forms of guides change slowly.** -/
theorem IsSqueeze.exists_abs_fderiv_cutForm_le (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let φ := (edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2
        ∀ s, ∀ p ∈ guideStrip η D h, let a := fderiv ℝ φ (s, p) (1, 0)
          |a.1| / √(h p.2) + |a.2| ≤ K * μ * Real.exp (-κ * |s|) := by
  refine ⟨3, fun d hd H => ?_⟩
  obtain ⟨K₁, hK₁, h1⟩ := exists_front hν hw hδ hP hσ hκ hℓ C (show 2 < d by linarith) H
  obtain ⟨K₂, hK₂, h2⟩ := exists_neck hν hw hδ hσ hκ hℓ C hd H
  refine ⟨K₁ + K₂, 1, one_pos, fun η hη => ?_⟩
  filter_upwards [h1, h2, self_mem_nhdsWithin] with μ h1 h2 hμ D f hf hD
  replace hμ : 0 < μ := hμ
  intro h φ s p hp a
  set E := edgeGuide w σ μ d D ν h f
  have h0 : 0 < h p.2 := neckHeight_pos H.stretch_pos hμ.ne' p.2
  have h3 : |p.1.im| ≤ h p.2 := hp.2.le.trans (mul_le_of_le_one_left h0.le hη.2)
  have h4 : |(deriv (fun s => E.form (s, p)) s).1| / √(h p.2) +
      |(deriv (fun s => E.form (s, p)) s).2| ≤ (K₁ + K₂) * μ * Real.exp (-κ * |s|) := by
    rcases le_or_gt p.2 μ with h4 | h4
    · refine (h1 D f hf hD s p h3 ⟨hp.1.1, h4⟩).trans ?_
      gcongr
      linarith
    · refine (h2 D f hf hD s p h3 ⟨h4, hp.1.2⟩).trans ?_
      gcongr
      linarith
  by_cases h5 : DifferentiableAt ℝ φ (s, p)
  · have h6 : a = Real.smoothTransition (2 - (p.1.im / (η * h p.2 / 2)) ^ 2) •
        deriv (fun s => E.form (s, p)) s := by
      rw [← deriv_fun_const_smul_field]
      exact (h5.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))).deriv.symm
    have h7 := Real.smoothTransition.nonneg (2 - (p.1.im / (η * h p.2 / 2)) ^ 2)
    have h8 := Real.smoothTransition.le_one (2 - (p.1.im / (η * h p.2 / 2)) ^ 2)
    rw [h6]
    refine le_trans ?_ h4
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg h7]
    gcongr
    · exact mul_le_of_le_one_left (abs_nonneg _) h8
    · exact mul_le_of_le_one_left (abs_nonneg _) h8
  · have h6 : a = 0 := by simp [a, fderiv_zero_of_not_differentiableAt h5]
    rw [h6]
    refine le_trans ?_ h4
    simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, zero_div, add_zero]
    positivity

end SeibergWitten.HeegaardPlug
