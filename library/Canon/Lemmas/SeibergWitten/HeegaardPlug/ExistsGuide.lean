/-
Guides that lead from the edge of a disc to a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckChange

/-!
# Guides that lead to a handle

The curve from the edge of a disc to a handle turns the lines by a one-form. The field of this
one-form follows the curve: it is near the lines, has length one along the curve to second order,
and makes the surface of the curve holomorphic.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isGuide`: the field is a guide.
-/

open Complex Filter Manifold Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The field of a one-form, without its constant part, as a linear map of the derivative. -/
private def curlMap : (ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ) →L[ℝ] ℂ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => (⟨(f (0, I, 0)).2, (f (0, 0, 1)).1 - (f (0, 1, 0)).2⟩, -(f (0, I, 0)).1)
      map_add' := fun f g => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
      map_smul' := fun c f => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [mul_sub] }

private theorem curlField_eq (φ : ℝ × ℂ × ℝ → ℝ × ℝ) :
    curlField φ = fun x => (0, 1) + curlMap (fderiv ℝ φ x) := by
  ext x <;> simp [curlField, curlMap, sub_eq_add_neg]

/-- The field of a one-form has no divergence. -/
private theorem divergence_curlField {φ : ℝ × ℂ × ℝ → ℝ × ℝ} {q : ℝ × ℂ × ℝ}
    (h : ContDiffAt ℝ ∞ φ q) : let V' := fderiv ℝ (curlField φ) q
      (V' (0, 1, 0)).1.re + (V' (0, I, 0)).1.im + (V' (0, 0, 1)).2 = 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (h.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (curlField φ) (curlMap ∘L fderiv ℝ (fderiv ℝ φ) q) q := by
    rw [curlField_eq]
    exact (curlMap.hasFDerivAt.comp q h1.hasFDerivAt).const_add _
  have h3 := (contDiffAt_infty.1 h 2).isSymmSndFDerivAt (by simp)
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  simp only [curlMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [h3 (0, 1, 0) (0, I, 0), h3 (0, I, 0) (0, 0, 1)]
  ring

/-- Near the curve the one-form is not cut off. -/
private theorem Guide.cutForm_eventuallyEq (E : Guide) {r : ℝ → ℝ} (hr : Continuous r)
    {q : ℝ × ℂ × ℝ} (hq : |q.2.1.im| < r q.2.2) : E.cutForm r =ᶠ[𝓝 q] E.form := by
  have h1 : IsOpen {x : ℝ × ℂ × ℝ | |x.2.1.im| < r x.2.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  filter_upwards [h1.mem_nhds hq] with x hx
  have h2 : |x.2.1.im / r x.2.2| ≤ 1 := by
    rw [abs_div, abs_of_pos ((abs_nonneg _).trans_lt hx)]
    exact div_le_one_of_le₀ (le_of_lt hx) ((abs_nonneg _).trans_lt hx).le
  rw [Guide.cutForm, Real.smoothTransition.one_of_one_le, one_smul]
  linarith [(sq_le_one_iff_abs_le_one _).2 h2]

/-- The first part of the field does not change across the axis. -/
private theorem Guide.re_fderiv_curlField {E : Guide} {x : ℝ × ℝ} (hw : E.period ≠ 0)
    (hξ : ContDiffAt ℝ ∞ E.curve x) (hν : ContDiffAt ℝ ∞ E.turn (E.curve x, x.2))
    (hν0 : 0 < (E.turn (E.curve x, x.2)).im) (hv : 0 < (E.vector x).2)
    (hc : E.pairing x ((fderiv ℝ E.curve x (0, 1)).im * I, 1) ≠ 0) :
    (fderiv ℝ (curlField E.form) (x.1, E.curve x, x.2) (0, I, 0)).1.re = 0 := by
  have h1 (F : ℝ × ℂ × ℝ → ℂ × ℝ) (h : ContDiffAt ℝ ∞ F (x.1, E.curve x, x.2)) :=
    HasFDerivAt.comp (f := fun z => (x.1, z, x.2)) (E.curve x)
      (h.differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_const x.1 (E.curve x)).prodMk (hasFDerivAt_prodMk_left (E.curve x) x.2))
  obtain ⟨L, h2, -, h3⟩ := exists_hasFDerivAt_curlField hw (hξ.differentiableAt (by simp))
    ((contDiffAt_vector hξ hν hν0 hv).differentiableAt (by simp))
    ((contDiffAt_change hξ hν hν0 hv).differentiableAt (by simp))
    ((contDiffAt_tilt hξ hν hν0 hv hc).differentiableAt (by simp))
  have h4 := (h1 _ (contDiffAt_curlField (contDiffAt_form hξ hν hν0 hv hc _))).unique h2
  have h5 := congrArg (fun A : ℂ →L[ℝ] ℂ × ℝ => (A I).1.re) h4
  simp only [h3] at h5
  refine Eq.trans ?_ (h5.trans ?_)
  · simp
  · simp

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ}

/-- Near the edge of the disc the imaginary part is small. -/
theorem IsEdge.abs_im_le {C : ℕ → ℝ} {f : ℝ × ℝ → ℂ} (hf : IsEdge σ κ ℓ C ν f) (hκ : 0 < κ)
    (s : ℝ) {r : ℝ} (hr : r ∈ Ioo (-ℓ) ℓ) : |(f (s, r)).im| ≤ |C 1| * |r| := by
  have h0 : (0 : ℝ) ∈ Ioo (-ℓ) ℓ := ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
  have h1 : ‖f (s, r) - f (s, 0)‖ ≤ |C 1| * ‖(s, r) - (s, 0)‖ := by
    refine (convex_univ.prod (convex_Ioo (-ℓ) ℓ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx => (hf.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        hx)).differentiableAt (by simp)) (fun x hx => ?_) ⟨mem_univ _, h0⟩ ⟨mem_univ _, hr⟩
    rw [← norm_iteratedFDeriv_one]
    refine (hf.norm_iteratedFDeriv_le 0 x.1 x.2 hx.2).trans ((mul_le_mul_of_nonneg_right
      (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) ?_))
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.1])
  rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
    max_eq_right (abs_nonneg r)] at h1
  refine (abs_im_le_norm _).trans' ?_ |>.trans h1
  rw [sub_im, hf.im_eq_zero, sub_zero]

/-- Multiples of small numbers are smaller than their roots. -/
private theorem eventually_mul_le (K : ℝ) : ∀ᶠ μ in 𝓝[>] 0, K * μ ≤ min (1 / 16) √μ := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_le_of_continuous (g := fun μ => K * μ) (ε := 1 / 16) (by fun_prop) (by simp),
    eventually_le_of_continuous (g := fun μ => K * √μ) (ε := 1) (by fun_prop) (by simp)]
    with μ hμ h1 h2
  refine le_min h1 ?_
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg μ)
  rwa [mul_assoc, Real.mul_self_sqrt (le_of_lt hμ), one_mul] at h3

/-- **A guide from an edge to a handle.** -/
theorem IsSqueeze.exists_isGuide (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ D f,
      IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        let φ := E.cutForm fun t => η * h t / 2
        ContDiffOn ℝ ∞ φ (univ ×ˢ guideStrip η D h) ∧
          IsGuide σ K κ (ℓ / 2) η μ d D E.turn h E.curve (curlField φ) := by
  obtain ⟨d₀, hle⟩ := hν.exists_stripNorm_le_of_le hw hδ hσ hκ hℓ C
  refine ⟨max d₀ 3, fun d hd H => ?_⟩
  have hd3 : 3 ≤ d := (le_max_right d₀ 3).trans hd
  have hd2 : 2 < d := by linarith
  obtain ⟨K₃, hle⟩ := hle d ((le_max_left _ _).trans hd) H
  obtain ⟨K₁, hch⟩ := hν.exists_abs_fderiv_change_le hδ hσ hκ hℓ C hd3 H
  obtain ⟨K₂, hξ⟩ := hν.exists_edgeCurve_le hw hδ hP hσ hκ hℓ C hd2 H
  obtain ⟨K₄, η₁, hη₁, hge⟩ := hν.exists_stripNorm_le_of_ge hw hδ hP hσ hκ hℓ C hd2 H
  obtain ⟨k, hk, -, hh⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ : ∃ K, K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K :=
    ⟨max (max K₁ K₂) (max K₃ K₄), by simp, by simp, by simp, by simp⟩
  refine ⟨K, min η₁ 1, lt_min hη₁ one_pos, fun η hη => ?_⟩
  have hlim (c : ℝ) : Tendsto (fun μ : ℝ => c * μ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun μ : ℝ => c * μ) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  obtain ⟨K₅, hge⟩ := hge η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  filter_upwards [hξ, hle η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩, hge,
    eventually_mul_le K₃, eventually_mul_le K₅, hν.eventually_contDiffOn_stripTurn hδ H,
    hh (d + 2) 1 one_pos, self_mem_nhdsWithin, (hlim K₂).eventually (gt_mem_nhds (half_pos hη.1)),
    (hlim (K₂ * (k + 1))).eventually (gt_mem_nhds hδ), hch,
    (hlim (|C 1| * 2)).eventually (gt_mem_nhds hδ), (hlim 2).eventually (gt_mem_nhds hℓ)]
    with μ hξ hle hge hμ3 hμ5 hturn hh hμ hμη hμδ hch hμC hμℓ D f hf hN
  replace hμ : 0 < μ := hμ
  intro h E φ
  obtain ⟨hξ1, hξ2, hξ3, hξ4⟩ := hξ D f hf hN
  obtain ⟨hle1, hle2, hle3, hle4⟩ := hle D f hf hN
  obtain ⟨hge1, hge2, hge3, hge4⟩ := hge D f hf hN
  obtain ⟨hturn1, hturn2⟩ := hturn D hN
  obtain ⟨hh1, hh2, hh3⟩ := hh D hN
  have hpos (t : ℝ) : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  have hcont : Continuous h := (contDiff_neckHeight H.contDiff_stretch).continuous
  have hstrip (η : ℝ) : IsOpen (guideStrip η D h) :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (g := fun p => η * h p.2)
        (by fun_prop) (by fun_prop))
  have hφ : ∀ q ∈ univ ×ˢ guideStrip η D h, ContDiffAt ℝ ∞ φ q := by
    intro q hq
    rcases lt_or_ge μ q.2.2 with h1 | h1
    · exact hle1.contDiffAt ((isOpen_univ.prod ((hstrip η).inter
        (isOpen_lt continuous_const continuous_snd))).mem_nhds ⟨hq.1, hq.2, h1⟩)
    · refine hge1.contDiffAt ((isOpen_univ.prod ((hstrip η).inter
        (isOpen_lt continuous_snd continuous_const))).mem_nhds ⟨hq.1, hq.2, ?_⟩)
      change q.2.2 < 2 * μ
      linarith
  have hcurve (s t : ℝ) (ht : t ∈ Ioo 0 D) :
      |(E.curve (s, t)).im| < η * h t / 2 ∧ |(E.curve (s, t)).im| < δ := by
    have h1 : |(E.curve (s, t)).im| ≤ K₂ * μ * h t :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hξ4 s t ⟨ht.1.le, ht.2⟩).1
    have h2 : 0 ≤ K₂ * μ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) (hpos t)
    have h3 : h t ≤ k + 1 := by
      rcases le_total t (D - μ * (d + 1)) with h3 | h3
      · rw [show h t = _ from hh2 t h3]
        have h4 : Real.exp (-2 * t / μ) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hμ.le)
        nlinarith
      · exact (hh3 t h3).trans (by linarith)
    constructor
    · nlinarith [hpos t]
    · refine h1.trans_lt (lt_of_le_of_lt ?_ hμδ)
      nlinarith
  have hvec (s t : ℝ) (ht : t ∈ Ioo 0 D) : 0 < (E.vector (s, t)).2 ∧
      E.pairing (s, t) ((fderiv ℝ E.curve (s, t) (0, 1)).im * I, 1) ≠ 0 := by
    rcases lt_or_ge μ t with h1 | h1
    · exact ⟨(hle4 s t ⟨h1, ht.2⟩).1, (hle4 s t ⟨h1, ht.2⟩).2.1⟩
    · exact hge4 s t ⟨ht.1, h1⟩
  have hform (s t : ℝ) (ht : t ∈ Ioo 0 D) :
      curlField φ =ᶠ[𝓝 (s, E.curve (s, t), t)] curlField E.form := by
    have h1 : φ =ᶠ[𝓝 (s, E.curve (s, t), t)] E.form :=
      E.cutForm_eventuallyEq (by fun_prop) (hcurve s t ht).1
    filter_upwards [h1.fderiv (𝕜 := ℝ)] with q hq
    simp only [curlField, hq]
  have hc1 (s t : ℝ) (ht : t ∈ Ioo 0 D) : ContDiffAt ℝ ∞ E.curve (s, t) :=
    hξ1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith [ht.1], ht.2⟩)
  have hc2 (s t : ℝ) (ht : t ∈ Ioo 0 D) : ContDiffAt ℝ ∞ E.turn (E.curve (s, t), t) :=
    hturn1.contDiffAt (((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod
      isOpen_univ).mem_nhds ⟨(hcurve s t ht).2, mem_univ _⟩)
  have hvalue (s t : ℝ) (ht : t ∈ Ioo 0 D) := E.hasFDerivAt_turnSq (x := (s, t)) hw.ne'
    (hc1 s t ht) (hc2 s t ht) (hturn2 _ (hcurve s t ht).2).1 (hvec s t ht).1 (hvec s t ht).2
  have hV (s t : ℝ) (ht : t ∈ Ioo 0 D) : curlField φ (s, E.curve (s, t), t) = E.vector (s, t) :=
    (hform s t ht).eq_of_nhds.trans (hvalue s t ht).1
  refine ⟨fun q hq => (hφ q hq).contDiffWithinAt, ?_⟩
  refine
    { contDiffOn_curve := hξ1
      curve_eq_zero := fun s t ht => hξ2 s t ht
      exists_norm_le := hξ3
      norm_curve_le := fun s t ht => ?_
      fderiv_apply := fun s t ht => ?_
      contDiffOn_field := fun q hq => (contDiffAt_curlField (hφ q hq)).contDiffWithinAt
      divergence_eq_zero := fun s p hp => divergence_curlField (hφ (s, p) ⟨mem_univ _, hp⟩)
      exists_smul_eq := fun s t ht => ?_
      turnSq_eq_one := fun s t ht => ?_
      hasFDerivAt_turnSq := fun s t ht => ?_
      stripNorm_sub_le := fun s p hp => ?_
      stripNorm_sub_le_sqrt := fun s p hp ht => ?_
      stripNorm_sub_le_mul := fun s p hp ht => ?_
      stripNorm_fderiv_le := fun s p hp x u => ?_
      field_eq := fun s t ht => ⟨(hle4 s t ht).2.2.1, (hle4 s t ht).2.2.2, ?_⟩
      abs_fderiv_le := fun s t ht => ?_ }
  · obtain ⟨h1, h2, h3⟩ := hξ4 s t ht
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hμ.le)
      (hpos t).le), h2.trans (mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le), h3.trans ?_⟩
    split_ifs
    exacts [hK2, div_le_div_of_nonneg_right hK2 hμ.le]
  · have h1 : μ - t ∈ Ioo (-ℓ) ℓ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine (hν.fderiv_edgeGuide_curve hP hf hμ (x := (s, t)) (by linarith [h1.2]) ht.2
      ((hf.abs_im_le hκ s h1).trans_lt (lt_of_le_of_lt ?_ hμC))).2.2
    rw [mul_assoc, abs_of_pos (show 0 < μ - t by linarith [ht.2])]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) (abs_nonneg _)
  · have h1 := (hvec s t ht).1
    rw [hV s t ht]
    set v : ℂ × ℝ := (fderiv ℝ E.curve (s, t) (0, 1) +
      σ * quarterTurn (E.turn (E.curve (s, t), t)) (fderiv ℝ E.curve (s, t) (1, 0)),
      1 - σ * (conj (fderiv ℝ E.curve (s, t) (1, 0)) * fderiv ℝ E.curve (s, t) (0, 1)).im)
    have h2 : E.vector (s, t) = (√(turnSq (E.turn (E.curve (s, t), t)) v))⁻¹ • v := rfl
    have h3 : √(turnSq (E.turn (E.curve (s, t), t)) v) ≠ 0 := by
      intro h3
      rw [h2, h3] at h1
      simp at h1
    exact ⟨_, (Real.sqrt_nonneg _).lt_of_ne' h3, by rw [h2, smul_inv_smul₀ h3]⟩
  · rw [hV s t ht]
    exact (hvalue s t ht).2.1
  · refine (hvalue s t ht).2.2.congr_of_eventuallyEq ?_
    filter_upwards [hform s t ht] with q hq
    rw [hq]
  · rcases lt_or_ge μ p.2 with h1 | h1
    exacts [(hle2 s p hp h1).1, (hge2 s p hp h1).trans (hμ5.trans (min_le_left _ _))]
  · rcases lt_or_ge μ p.2 with h1 | h1
    exacts [((hle2 s p hp h1).2 ht).trans (hμ3.trans (min_le_right _ _)),
      (hge2 s p hp h1).trans (hμ5.trans (min_le_right _ _))]
  · rcases lt_or_ge μ p.2 with h1 | h1
    · have h2 : p ∈ guideStrip η D h := ⟨hp.1, hp.2.trans (by nlinarith [hpos p.2, hη.1])⟩
      exact ((hle2 s p h2 h1).2 ht).trans (mul_le_mul_of_nonneg_right hK3 hμ.le)
    · exact (hge3 s p hp h1).1.trans (mul_le_mul_of_nonneg_right hK4 hμ.le)
  · have h0 : 0 ≤ stripNorm (h p.2) u := by
      unfold stripNorm
      positivity
    rcases lt_or_ge μ p.2 with h1 | h1
    · refine (hle3 s p hp h1 x u).trans (add_le_add
        (mul_le_mul_of_nonneg_right hK3 (abs_nonneg _)) (mul_le_mul_of_nonneg_right ?_ h0))
      split_ifs
      exacts [hK3, div_le_div_of_nonneg_right hK3 hμ.le]
    · rw [if_pos (by linarith)]
      refine ((hge3 s p hp h1).2 x u).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right hK4 (add_nonneg (abs_nonneg _) h0)
  · have ht' : t ∈ Ioo 0 D := ⟨hμ.trans ht.1, ht.2⟩
    rw [(hform s t ht').fderiv_eq]
    exact Guide.re_fderiv_curlField hw.ne' (hc1 s t ht') (hc2 s t ht')
      (hturn2 _ (hcurve s t ht').2).1 (hvec s t ht').1 (hvec s t ht').2
  · have h1 : (fun x : ℝ × ℝ => (curlField φ (x.1, E.curve x, x.2)).2) =ᶠ[𝓝 (s, t)]
        fun x => (E.vector x).2 := by
      filter_upwards [continuous_snd.continuousAt.eventually
        (Ioo_mem_nhds (hμ.trans ht.1) ht.2)] with x hx
      exact congrArg Prod.snd (hV x.1 x.2 hx)
    have h2 : (fun x => fderiv ℝ (fun x : ℝ × ℝ => (curlField φ (x.1, E.curve x, x.2)).2) x
        (0, 1)) =ᶠ[𝓝 (s, t)] E.change :=
      (h1.fderiv (𝕜 := ℝ)).mono fun x hx => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hx
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => |L (1, 0)|) h2.fderiv_eq).trans_le
      ((hch D f hf hN s t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    split_ifs
    exacts [hK1, div_le_div_of_nonneg_right hK1 hμ.le]

end SeibergWitten.HeegaardPlug
