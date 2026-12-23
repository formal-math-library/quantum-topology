/-
The one-forms that vanish on the surface of a curve from an edge to a handle are smooth and bounded.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceArcs

/-!
# One-forms relative to a curve are smooth

The one-forms that vanish on the surface of a curve from an edge to a handle are smooth functions of
the curve, its derivative, and the vector that makes its surface holomorphic. All these are bounded,
with their derivatives. At the border of the strips, and near the handle, the one-forms do not
depend on the curve.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_contDiffOn_relativeForm`
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Smooth functions of the point, and of a curve that is bounded with its derivative. -/
private theorem exists_norm_comp_le {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℂ × ℝ × F → G} {k : ℝ × ℝ → F}
    {S : Set (ℝ × ℂ × ℝ)} {T : Set (ℂ × ℝ × F)} (hΦ : Differentiable ℝ Φ)
    (hT : DerivBoundOn 1 (fun _ => 1) Φ T) {C : ℝ}
    (hk : ∀ x ∈ S, (x.2.1, x.2.2, k (x.1, x.2.2)) ∈ T ∧ DifferentiableAt ℝ k (x.1, x.2.2) ∧
      ‖fderiv ℝ k (x.1, x.2.2)‖ ≤ C) : ∃ K, ∀ x ∈ S, ‖Φ (x.2.1, x.2.2, k (x.1, x.2.2))‖ +
        ‖fderiv ℝ (fun x : ℝ × ℂ × ℝ => Φ (x.2.1, x.2.2, k (x.1, x.2.2))) x‖ ≤ K := by
  obtain ⟨A, hA0, hA⟩ := hT.exists_le fun _ _ => zero_le_one
  refine ⟨A + A * max 1 C, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hk x hx
  have h4 := hA 0 zero_le_one _ h1
  have h5 := hA 1 le_rfl _ h1
  rw [norm_iteratedFDeriv_zero, mul_one] at h4
  rw [norm_iteratedFDeriv_one, mul_one] at h5
  let π₁ : ℝ × ℂ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))
  let π₂ : ℝ × ℂ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))
  let π₃ : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod π₂
  have h7 := π₁.hasFDerivAt.prodMk (π₂.hasFDerivAt.prodMk (h2.hasFDerivAt.comp x π₃.hasFDerivAt))
  refine add_le_add h4 ?_
  rw [show fderiv ℝ (fun x : ℝ × ℂ × ℝ => Φ (x.2.1, x.2.2, k (x.1, x.2.2))) x = _ from
    ((hΦ _).hasFDerivAt.comp x h7).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h5 ?_ (norm_nonneg _) hA0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h8 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have h9 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
  have h10 : ‖π₃ y‖ ≤ ‖y‖ := max_le (norm_fst_le y) h9
  have h11 : ‖fderiv ℝ k (x.1, x.2.2) (π₃ y)‖ ≤ C * ‖y‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans
      (mul_le_mul_of_nonneg_left h10 ((norm_nonneg _).trans h3))
  have h12 : ‖y‖ ≤ max 1 C * ‖y‖ := le_mul_of_one_le_left (norm_nonneg y) (le_max_left _ _)
  exact max_le (h8.trans h12) (max_le (h9.trans h12)
    (h11.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y))))

section Guide

variable {K κ ℓ η μ d D : ℝ} {h : ℝ → ℝ} {E : Guide} {V : ℝ × ℂ × ℝ → ℂ × ℝ} {J : Set ℝ}
  (hG : IsGuide E.sign K κ ℓ η μ d D E.turn h E.curve V)

include hG

/-- The curve of a guide is bounded, with its derivatives. -/
private theorem derivBoundOn_curve (hκ : 0 < κ) (hJ : IsCompact J) (hJD : J ⊆ Ioo (-ℓ) D) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) E.curve (univ ×ˢ J) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) D) := isOpen_univ.prod isOpen_Ioo
  have key (ς : ℝ) (hς : ς = 1 ∨ ς = -1) :
      DerivBoundOn N (fun _ => 1) E.curve (endStrip ς J) := by
    obtain ⟨L, hL⟩ := hG.exists_hasExpLimit hκ hς
    have h1 := hL J hJD
    have h2 : DerivBoundOn N (fun _ => 1) (fun x : ℝ × ℝ => L x.2) (endStrip ς J) :=
      .of_invariant hO h1.contDiffOn_limit ((isCompact_singleton (x := (0 : ℝ))).prod hJ)
        (prod_mono (subset_univ _) hJD) fun x hx => ⟨(x.1, 0), by simpa using hx.2, by simp⟩
    have h3 : DerivBoundOn N (fun _ => 1) (E.curve - fun x : ℝ × ℝ => L x.2) (endStrip ς J) :=
      (h1.derivBoundOn N).mono_weight (fun _ _ => (Real.exp_pos _).le) (K := 1) fun x hx => by
        rw [one_mul, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hκ.le hx.1
    exact (h3.add hO (HasExpLimit.endStrip_subset hJD)
      (h1.contDiffOn.sub h1.contDiffOn_limit) h1.contDiffOn_limit h2).congr_eventuallyEq
        fun x _ => .of_forall fun y => (sub_add_cancel _ _).symm
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C₁, h1⟩ := (key 1 (.inl rfl)).exists_bound k hk
  obtain ⟨C₂, h2⟩ := (key (-1) (.inr rfl)).exists_bound k hk
  refine ⟨max C₁ C₂, fun x hx => ?_⟩
  rw [mul_one]
  rcases le_total 0 x.1 with h3 | h3
  · exact (h1 x ⟨by simpa using h3, hx.2⟩).trans (by simp)
  · exact (h2 x ⟨by simpa using h3, hx.2⟩).trans (by simp)

/-- On the curve the field has the vector that makes the surface holomorphic. -/
private theorem field_curve {s t : ℝ} (ht : t ∈ Ioo 0 D) :
    V (s, E.curve (s, t), t) = E.vector (s, t) := by
  obtain ⟨c, hc, h1⟩ := hG.exists_smul_eq s t ht
  have h2 : E.vector (s, t) = (√(turnSq (E.turn (E.curve (s, t), t))
      (c • V (s, E.curve (s, t), t))))⁻¹ • (c • V (s, E.curve (s, t), t)) := by
    rw [h1]
    rfl
  rw [h2, turnSq_smul, hG.turnSq_eq_one s t ht, mul_one, Real.sqrt_sq hc.le, inv_smul_smul₀ hc.ne']

/-- The vector that makes the surface holomorphic is smooth and bounded, with its derivative. -/
private theorem contDiffOn_vector (hκ : 0 < κ) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hh : Continuous h)
    (hh0 : ∀ t, 0 < h t) (hξ : ∀ s, ∀ t ∈ Ioo 0 D, |(E.curve (s, t)).im| < η / 2 * h t) :
    ContDiffOn ℝ ∞ (fun x => (E.vector x).2) (univ ×ˢ Ioo 0 D) ∧
      ∃ C, ∀ s, ∀ t ∈ Ioc 0 (D - μ), |(E.vector (s, t)).2| ≤ C ∧
        ‖fderiv ℝ (fun x => (E.vector x).2) (s, t)‖ ≤ C := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo 0 D) := isOpen_univ.prod isOpen_Ioo
  have hη {t : ℝ} (ht : t ∈ Ioo 0 D) : 0 < η := by
    have h1 := (abs_nonneg _).trans_lt (hξ 0 t ht)
    have h2 := hh0 t
    by_contra! h3
    nlinarith
  have hstrip (s t : ℝ) (ht : t ∈ Ioo 0 D) : (E.curve (s, t), t) ∈ guideStrip (η / 2) D h :=
    ⟨ht, hξ s t ht⟩
  have hstrip' (s t : ℝ) (ht : t ∈ Ioo 0 D) : (E.curve (s, t), t) ∈ guideStrip η D h :=
    ⟨ht, (hξ s t ht).trans_le (mul_le_mul_of_nonneg_right (half_le_self (hη ht).le) (hh0 t).le)⟩
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ guideStrip η D h) :=
    isOpen_univ.prod ((isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (g := fun p => η * h p.2)
        (by fun_prop) (by fun_prop)))
  have hc (x : ℝ × ℝ) (hx : x.2 ∈ Ioo 0 D) : ContDiffAt ℝ ∞ E.curve x :=
    hG.contDiffOn_curve.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by linarith [hx.1], hx.2⟩)
  have hV (x : ℝ × ℝ) (hx : x.2 ∈ Ioo 0 D) : ContDiffAt ℝ ∞ V (x.1, E.curve x, x.2) :=
    hG.contDiffOn_field.contDiffAt (hopen.mem_nhds ⟨mem_univ _, hstrip' x.1 x.2 hx⟩)
  have heq (x : ℝ × ℝ) (hx : x.2 ∈ Ioo 0 D) : (E.vector x).2 = (V (x.1, E.curve x, x.2)).2 := by
    rw [field_curve hG (s := x.1) hx]
  refine ⟨fun x hx => ?_, ?_⟩
  · refine ContDiffWithinAt.congr (ContDiffAt.contDiffWithinAt ?_) (fun y hy => heq y hy.2)
      (heq x hx.2)
    exact ((hV x hx.2).comp x
      (contDiffAt_fst.prodMk ((hc x hx.2).prodMk contDiffAt_snd))).snd
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := 0) (b := D)).exists_bound_of_continuousOn
    (f := fun t => √(h t) + 1 / √(h t) + 1) (by
      have h1 (t : ℝ) : √(h t) ≠ 0 := (Real.sqrt_pos.2 (hh0 t)).ne'
      fun_prop (disch := exact fun t _ => h1 t))
  obtain ⟨C, hC0, hC⟩ := (derivBoundOn_curve hG hκ (isCompact_Icc (a := 0) (b := D - μ))
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) 1).exists_le fun _ _ => zero_le_one
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 D) (u : ℂ × ℝ) : stripNorm (h t) u ≤ Q * ‖u‖ := by
    have h1 := hQ t ht
    rw [Real.norm_eq_abs, abs_of_pos (by have := hh0 t; positivity)] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
    have h2 := (abs_re_le_norm u.1).trans (norm_fst_le u)
    have h3 := (abs_im_le_norm u.1).trans (norm_fst_le u)
    have h4 : |u.2| ≤ ‖u‖ := norm_snd_le u
    have h5 := Real.sqrt_nonneg (h t)
    rw [stripNorm, add_mul, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    gcongr
  have hQ0 {t : ℝ} (ht : t ∈ Icc 0 D) : 0 ≤ Q := (norm_nonneg _).trans (hQ t ht)
  have hsnd (t : ℝ) (u : ℂ × ℝ) : |u.2| ≤ stripNorm (h t) u :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨max 2 (|K| + (|K| + |K / μ|) * (Q * max C 1)), fun s t ht => ?_⟩
  have ht' : t ∈ Ioo 0 D := ⟨ht.1, by linarith [ht.2]⟩
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    have h1 := (hsnd t _).trans (hG.stripNorm_sub_le s _ (hstrip' s t ht'))
    rw [field_curve hG ht', Prod.snd_sub] at h1
    have h2 := abs_le.1 h1
    exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  refine le_trans ?_ (le_max_right _ _)
  have h1 := ((hc (s, t) ht').differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hV (s, t) ht').differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp (s, t) (hasFDerivAt_fst.prodMk (h1.prodMk hasFDerivAt_snd))).snd
  have h4 : (fun x => (E.vector x).2) =ᶠ[𝓝 (s, t)] fun x => (V (x.1, E.curve x, x.2)).2 :=
    eventually_of_mem (hO.mem_nhds ⟨mem_univ _, ht'⟩) fun x hx => heq x hx.2
  rw [(h3.congr_of_eventuallyEq h4).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := hQ0 ⟨ht.1.le, ht'.2.le⟩; positivity)
    fun y => ?_
  have h5 := (hsnd t _).trans (hG.stripNorm_fderiv_le s _ (hstrip s t ht') y.1
    (fderiv ℝ E.curve (s, t) y, y.2))
  refine (le_trans (le_of_eq ?_) h5).trans ?_
  · rfl
  have h6 : ‖(fderiv ℝ E.curve (s, t) y, y.2)‖ ≤ max C 1 * ‖y‖ := by
    have h7 := hC 1 le_rfl (s, t) ⟨mem_univ _, ht.1.le, ht.2⟩
    rw [norm_iteratedFDeriv_one, mul_one] at h7
    refine max_le ((ContinuousLinearMap.le_of_opNorm_le _ h7 y).trans ?_) ((norm_snd_le y).trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)
    · exact le_mul_of_one_le_left (norm_nonneg y) (le_max_right _ _)
  have h7 : stripNorm (h t) (fderiv ℝ E.curve (s, t) y, y.2) ≤ Q * (max C 1 * ‖y‖) :=
    (hnorm t ⟨ht.1.le, ht'.2.le⟩ _).trans
      (mul_le_mul_of_nonneg_left h6 (hQ0 ⟨ht.1.le, ht'.2.le⟩))
  have h8 : (if t ≤ D - μ * d then K else K / μ) ≤ |K| + |K / μ| := by
    split_ifs
    · exact (le_abs_self K).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have h9 : K * |y.1| ≤ |K| * ‖y‖ :=
    mul_le_mul (le_abs_self K) (norm_fst_le y) (abs_nonneg _) (abs_nonneg K)
  refine (add_le_add h9 (mul_le_mul h8 h7 ((abs_nonneg _).trans (hsnd t _))
    (by positivity))).trans_eq ?_
  ring

end Guide

/-- The one-form in dependence on the point, the curve, its derivative, and the vector that makes
its surface holomorphic. -/
private def relativeAt (w σ : ℝ) (r p q : ℝ → ℝ) (x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ) :
    (ℝ × ℝ) × ℝ :=
  let u := x.1 - x.2.2.1
  let χ := Real.smoothTransition (2 - (x.1.im / r x.2.1) ^ 2)
  let m := χ * x.2.2.2.2 * u.im
  let a := χ * x.1.im - m
  ((a, m * (x.2.2.2.1 (0, 1)).re), m * (x.2.2.2.1 (1, 0)).re + σ * (p x.2.1 * (x.1.im - a) ^ 2 -
    q x.2.1 * χ * (1 - Real.cos (2 * π * u.re / w))))

section Smooth

variable {w σ : ℝ} {r p q : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, r t ≠ 0)
  (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)

include hr hr0 hp hq

private theorem contDiff_relativeAt : ContDiff ℝ ∞ (relativeAt w σ r p q) := by
  have h1 {b : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ → ℂ} (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ fun x => (b x).re := reCLM.contDiff.comp hb
  have h2 {b : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ → ℂ} (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ fun x => (b x).im := imCLM.contDiff.comp hb
  have ht : ContDiff ℝ ∞ fun x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ => x.2.1 := by fun_prop
  have hz : ContDiff ℝ ∞ fun x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ => x.1 := contDiff_fst
  have hu : ContDiff ℝ ∞ fun x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ => x.1 - x.2.2.1 := by fun_prop
  have hd (y : ℝ × ℝ) :
      ContDiff ℝ ∞ fun x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ => x.2.2.2.1 y := by fun_prop
  have hv : ContDiff ℝ ∞ fun x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ => x.2.2.2.2 := by fun_prop
  have hχ : ContDiff ℝ ∞ fun x : ℂ × ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ =>
      Real.smoothTransition (2 - (x.1.im / r x.2.1) ^ 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (((h2 hz).div (hr.comp ht) fun _ => hr0 _).pow 2))
  have hm := (hχ.mul hv).mul (h2 hu)
  have ha := (hχ.mul (h2 hz)).sub hm
  exact (ha.prodMk (hm.mul (h1 (hd _)))).prodMk ((hm.mul (h1 (hd _))).add (contDiff_const.mul
    (((hp.comp ht).mul (((h2 hz).sub ha).pow 2)).sub (((hq.comp ht).mul hχ).mul
      (contDiff_const.sub ((contDiff_const.mul (h1 hu)).div_const w).cos)))))

private theorem derivBoundOn_relativeAt (hw : 0 < w) (Y : ℝ)
    {Q : Set (ℝ × ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ)} (hQ : IsCompact Q) :
    DerivBoundOn 1 (fun _ => 1) (relativeAt w σ r p q) {x | |x.1.im| ≤ Y ∧ x.2 ∈ Q} := by
  refine .of_invariant isOpen_univ (contDiff_relativeAt hr hr0 hp hq).contDiffOn
    ((isCompact_Icc.reProdIm isCompact_Icc).prod hQ (s := Icc 0 w ×ℂ Icc (-Y) Y)) (subset_univ _)
    fun x hx => ⟨((⌊x.1.re / w⌋ * w : ℝ), 0), ?_, fun y => ?_⟩
  · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simpa using hx.2⟩
    · simpa using Int.sub_floor_div_mul_nonneg x.1.re hw
    · simpa using (Int.sub_floor_div_mul_lt x.1.re hw).le
    · simpa using abs_le.1 hx.1
  · generalize ⌊x.1.re / w⌋ = n
    have h1 : 2 * π * (y.1 + (n * w : ℝ) - y.2.2.1).re / w =
        2 * π * (y.1 - y.2.2.1).re / w + n * (2 * π) := by
      simp only [sub_re, add_re, ofReal_re]
      field_simp
      ring
    have h2 : (y.1 + (n * w : ℝ) - y.2.2.1).im = (y.1 - y.2.2.1).im := by simp
    simp only [relativeAt, Prod.fst_add, Prod.snd_add, add_zero, h1, h2,
      Real.cos_add_int_mul_two_pi, add_im, ofReal_im]

variable {E : Guide} {I J : Set ℝ} (hI : IsOpen I) (hc : ContDiffOn ℝ ∞ E.curve (univ ×ˢ I))
  (hv : ContDiffOn ℝ ∞ (fun x => (E.vector x).2) (univ ×ˢ I))

include hI hc hv

omit hr hr0 hp hq hI hc hv in
private theorem relativeForm_eq : E.relativeForm r p q = fun x : ℝ × ℂ × ℝ =>
    relativeAt E.period E.sign r p q (x.2.1, x.2.2, E.curve (x.1, x.2.2),
      fderiv ℝ E.curve (x.1, x.2.2), (E.vector (x.1, x.2.2)).2) := rfl

/-- The one-form relative to a curve is smooth. -/
private theorem contDiffOn_relativeForm :
    ContDiffOn ℝ ∞ (E.relativeForm r p q) {x | x.2.2 ∈ I} := by
  have h1 := hc.prodMk ((hc.fderiv_of_isOpen (isOpen_univ.prod hI) (by simp)).prodMk hv)
  have h2 : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => (x.2.1, x.2.2, E.curve (x.1, x.2.2),
      fderiv ℝ E.curve (x.1, x.2.2), (E.vector (x.1, x.2.2)).2)) {x | x.2.2 ∈ I} :=
    contDiff_snd.fst.contDiffOn.prodMk (contDiff_snd.snd.contDiffOn.prodMk
      (h1.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn fun x hx => ⟨mem_univ _, hx⟩))
  rw [relativeForm_eq]
  exact (contDiff_relativeAt hr hr0 hp hq).comp_contDiffOn h2

/-- The one-form relative to a curve is bounded, with its derivative. -/
private theorem exists_norm_relativeForm_le (hw : 0 < E.period) (hJ : IsCompact J) (hJI : J ⊆ I)
    {C : ℝ} (hC : ∀ s, ∀ t ∈ J, ‖E.curve (s, t)‖ ≤ C ∧ ‖fderiv ℝ E.curve (s, t)‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ E.curve) (s, t)‖ ≤ C ∧ |(E.vector (s, t)).2| ≤ C ∧
        ‖fderiv ℝ (fun x => (E.vector x).2) (s, t)‖ ≤ C) (Y : ℝ) :
    ∃ K, ∀ x : ℝ × ℂ × ℝ, |x.2.1.im| ≤ Y → x.2.2 ∈ J →
      ‖E.relativeForm r p q x‖ + ‖fderiv ℝ (E.relativeForm r p q) x‖ ≤ K := by
  have hO := isOpen_univ.prod hI (X := ℝ)
  have hc' := hc.fderiv_of_isOpen hO (m := ∞) (by simp)
  obtain ⟨K, hK⟩ := exists_norm_comp_le (C := C) (S := {x | |x.2.1.im| ≤ Y ∧ x.2.2 ∈ J})
    (k := fun y => (E.curve y, fderiv ℝ E.curve y, (E.vector y).2))
    ((contDiff_relativeAt (w := E.period) (σ := E.sign) hr hr0 hp hq).differentiable (by simp))
    (derivBoundOn_relativeAt hr hr0 hp hq hw Y
      (hJ.prod (isCompact_closedBall (0 : ℂ × (ℝ × ℝ →L[ℝ] ℂ) × ℝ) C))) fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC x.1 x.2.2 hx.2
    have h6 : (x.1, x.2.2) ∈ (univ : Set ℝ) ×ˢ I := ⟨mem_univ _, hJI hx.2⟩
    have h7 := (((hc.contDiffAt (hO.mem_nhds h6)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (((hc'.contDiffAt (hO.mem_nhds h6)).differentiableAt (by simp)).hasFDerivAt.prodMk
        ((hv.contDiffAt (hO.mem_nhds h6)).differentiableAt (by simp)).hasFDerivAt))
    refine ⟨⟨hx.1, hx.2, ?_⟩, h7.differentiableAt, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact max_le h1 (max_le h2 h4)
    · rw [h7.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_mk, ContinuousLinearMap.opNorm_prod]
      exact max_le h2 (max_le h3 h5)
  refine ⟨K, fun x hx hx' => ?_⟩
  rw [relativeForm_eq]
  exact hK x ⟨hx, hx'⟩

end Smooth

/-- At the border of the strips the one-form does not depend on the curve. -/
private theorem relativeForm_of_le {E : Guide} {r p q : ℝ → ℝ} {x : ℝ × ℂ × ℝ} (hr : 0 < r x.2.2)
    (h : 3 / 2 * r x.2.2 ≤ |x.2.1.im|) :
    E.relativeForm r p q x = (0, E.sign * p x.2.2 * x.2.1.im ^ 2) := by
  have h1 : Real.smoothTransition (2 - (x.2.1.im / r x.2.2) ^ 2) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h2 : 3 / 2 ≤ |x.2.1.im / r x.2.2| := by rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr]
    rw [← sq_abs]
    nlinarith
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [Guide.relativeForm, h1, mul_assoc]

/-- If the curve is the axis, then the one-form does not depend on it. -/
private theorem relativeForm_of_eq {E : Guide} {r p q : ℝ → ℝ} {x : ℝ × ℂ × ℝ}
    (h : E.curve (x.1, x.2.2) = 0) (h' : fderiv ℝ E.curve (x.1, x.2.2) = 0) (hq : q x.2.2 = 0) :
    E.relativeForm r p q x = (0, E.sign * p x.2.2 * x.2.1.im ^ 2) := by
  have h1 : E.vector (x.1, x.2.2) = (0, 1) := by simp [Guide.vector, h', turnSq, quarterTurn]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [Guide.relativeForm, h, h', h1, hq, mul_assoc]

section Collar

variable {μ d D B : ℝ} {h : ℝ → ℝ}

private theorem contDiff_collarHeight (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (collarHeight μ h) := by
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold collarHeight
  fun_prop

private theorem collarHeight_pos (hh : ∀ t, 0 < h t) (t : ℝ) : 0 < collarHeight μ h t := by
  have h1 := Real.smoothTransition.nonneg (32 * t / μ - 1)
  have h2 := Real.smoothTransition.le_one (32 * t / μ - 1)
  have h3 : collarHeight μ h t = (1 - Real.smoothTransition (32 * t / μ - 1)) * h 0 +
      Real.smoothTransition (32 * t / μ - 1) * h t := by
    rw [collarHeight]
    ring
  rw [h3]
  rcases h1.eq_or_lt with h4 | h4
  · simpa [← h4] using hh 0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h2) (hh 0).le) (mul_pos h4 (hh t))

private theorem contDiff_collarWeight (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (collarWeight B μ d D h) := by
  have h1 (t : ℝ) := hasDerivAt_collarWeight (B := B) (μ := μ) (d := d) (D := D) (t := t)
    hh.continuous
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, ?_⟩
  rw [funext fun t => (h1 t).deriv]
  exact (contDiff_const.mul (contDiff_neckCut.mul (contDiff_collarHeight hh))).neg

private theorem collarWeight_eq_zero (hd : 2 < d) (hμ : 0 < μ) {t : ℝ} (ht : t ∈ Icc (D - μ) D) :
    collarWeight B μ d D h t = 0 := by
  rw [collarWeight, intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_]
  · simp
  · rw [uIcc_of_le ht.2] at hr
    simp only [neckCut_eq_zero hd hμ (ht.1.trans hr.1), zero_mul]

end Collar

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
  (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
  (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)

include hν hP hw hδ hσ hκ hℓ

/-- The one-forms relative to a curve are smooth, and static at the border of the strips. -/
theorem IsSqueeze.exists_contDiffOn_relativeForm : ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∀ B : ℝ,
    ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ ℓ₁ > 0, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f →
      IsNeck H μ D ν → ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p →
        let h := neckHeight H.stretch μ D
        let A := (edgeGuide w σ μ d D ν h f).edgeRelativeForm B η μ d D h p
        let U := {q : ℂ × ℝ | q.2 ∈ Ioo (-ℓ₁) D ∧ |q.1.im| < η * collarHeight μ h q.2}
        ContDiffOn ℝ ∞ A (univ ×ˢ U) ∧
        (∀ s, ∀ q ∈ U, 3 / 4 * (η * collarHeight μ h q.2) ≤ |q.1.im| ∨ D - μ ≤ q.2 →
          A (s, q) = (0, σ * p q.2 * q.1.im ^ 2)) ∧
        ∃ K, ∀ s, ∀ q ∈ U, q.2 ∈ Icc (-ℓ₁ / 2) (D - μ) → ‖A (s, q)‖ + ‖fderiv ℝ A (s, q)‖ ≤ K := by
  obtain ⟨d₀, hE⟩ := hν.exists_isGuide hP hw hδ hσ hκ hℓ C
  refine ⟨max d₀ 3, fun d hd H B => ?_⟩
  have hd2 : 2 < d := by linarith [(le_max_right d₀ 3).trans hd]
  obtain ⟨K, η₁, hη₁, hE⟩ := hE d ((le_max_left _ _).trans hd) H
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  obtain ⟨ℓ₁, hℓ₁, hℓℓ, hℓδ⟩ : ∃ ℓ₁ > 0, ℓ₁ ≤ ℓ / 4 ∧ |C 1| * ℓ₁ < δ / 2 := by
    refine ⟨min (ℓ / 4) (δ / (2 * (|C 1| + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans_lt ?_
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg (C 1)]
  have hlim (c : ℝ) : Tendsto (fun μ : ℝ => c * μ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun μ : ℝ => c * μ) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine ⟨ℓ₁, hℓ₁, ?_⟩
  filter_upwards [hE η hη, self_mem_nhdsWithin, (hlim K).eventually (gt_mem_nhds (half_pos hη.1)),
    (hlim |C 1|).eventually (gt_mem_nhds (half_pos hδ)),
    (hlim 1).eventually (gt_mem_nhds (show 0 < ℓ / 4 by positivity))]
    with μ hE hμ hμK hμC hμℓ D f hf hN p hp
  replace hμ : 0 < μ := hμ
  rw [one_mul] at hμℓ
  intro h A U
  set E := edgeGuide w σ μ d D ν h f
  have hG : IsGuide E.sign K κ (ℓ / 2) η μ d D E.turn h E.curve _ := (hE D f hf hN).2
  have hD : μ * (d + 2) ≤ D := hN.le
  have hμD : 2 * μ < D := by nlinarith
  have hh : ContDiff ℝ ∞ h := contDiff_neckHeight H.contDiff_stretch
  have hh0 (t : ℝ) : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  have hξ (s t : ℝ) (ht : t ∈ Ioo 0 D) : |(E.curve (s, t)).im| < η / 2 * h t :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (hG.norm_curve_le s t ⟨ht.1.le, ht.2⟩).1).trans_lt (mul_lt_mul_of_pos_right hμK (hh0 t))
  have hvec (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-ℓ₁) (μ / 16)) : E.vector x = (0, 1) := by
    have h1 : |μ - x.2| ≤ μ + ℓ₁ := by
      rw [abs_of_pos (by linarith [hx.2])]
      linarith [hx.1]
    have h2 : |(f (x.1, μ - x.2)).im| < δ := by
      refine (hf.abs_im_le hκ x.1 ⟨by linarith [hx.2], by linarith [hx.1]⟩).trans_lt ?_
      refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_lt ?_
      rw [mul_add]
      linarith
    obtain ⟨-, h3, h4⟩ := hν.fderiv_edgeGuide_curve (d := d) (D := D) (h := h) hP hf hμ
      (by linarith [hx.1]) hx.2 h2
    refine Guide.vector_eq ?_ h3 h4
    show σ ^ 2 = 1
    rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hv1, C₁, hC₁⟩ := contDiffOn_vector hG hκ (half_pos hℓ) hμ hh.continuous hh0 hξ
  have hone (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-ℓ₁) (μ / 16)) :
      (fun x => (E.vector x).2) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ x.1, hx⟩] with y hy
    rw [hvec y hy.2]
  have hv : ContDiffOn ℝ ∞ (fun x => (E.vector x).2) (univ ×ˢ Ioo (-ℓ₁) D) := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge x.2 (μ / 16) with h1 | h1
    · exact contDiffAt_const.congr_of_eventuallyEq (hone x ⟨hx.2.1, h1⟩)
    · exact hv1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, by linarith, hx.2.2⟩)
  have hc : ContDiffOn ℝ ∞ E.curve (univ ×ˢ Ioo (-ℓ₁) D) :=
    hG.contDiffOn_curve.mono (prod_mono_right (Ioo_subset_Ioo_left (by linarith)))
  have hr : ContDiff ℝ ∞ fun t => η * collarHeight μ h t / 2 :=
    (contDiff_const.mul (contDiff_collarHeight hh)).div_const 2
  have hr0 (t : ℝ) : 0 < η * collarHeight μ h t := mul_pos hη.1 (collarHeight_pos hh0 t)
  have hq := contDiff_collarWeight (B := B) (μ := μ) (d := d) (D := D) hh
  refine ⟨?_, fun s x hx h1 => ?_, ?_⟩
  · exact (contDiffOn_relativeForm hr (fun t => (half_pos (hr0 t)).ne') hp hq isOpen_Ioo hc
      hv).mono fun x hx => hx.2.1
  · rcases h1 with h1 | h1
    · exact relativeForm_of_le (half_pos (hr0 _)) (by linarith)
    · have h2 : x.2 ∈ Ico (D - μ) D := ⟨h1, hx.1.2⟩
      refine relativeForm_of_eq (hG.curve_eq_zero s x.2 h2) ?_
        (collarWeight_eq_zero hd2 hμ ⟨h1, hx.1.2.le⟩)
      have h3 := ((hc.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (x := (s, x.2))
        ⟨mem_univ _, hx.1⟩)).differentiableAt (by simp)).hasFDerivAt
      refine ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ico (D - μ) D)) (s, x.2) ⟨mem_univ _, h2⟩).eq
        h3.hasFDerivWithinAt ((hasFDerivWithinAt_const (0 : ℂ) _ _).congr
          (fun y hy => hG.curve_eq_zero y.1 y.2 hy.2) (hG.curve_eq_zero s x.2 h2))
  · obtain ⟨Y, hY⟩ := (isCompact_Icc (a := -ℓ₁ / 2) (b := D - μ)).exists_bound_of_continuousOn
      hr.continuous.continuousOn
    have hJ : Icc (-ℓ₁ / 2) (D - μ) ⊆ Ioo (-ℓ₁) D :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨C₂, -, hC₂⟩ := (derivBoundOn_curve hG hκ isCompact_Icc (hJ.trans
      (Ioo_subset_Ioo_left (neg_le_neg (by linarith)))) 2).exists_le fun _ _ => zero_le_one
    obtain ⟨K', hK'⟩ := exists_norm_relativeForm_le hr (fun t => (half_pos (hr0 t)).ne') hp hq
      isOpen_Ioo hc hv hw isCompact_Icc hJ (C := max C₂ (max 1 C₁)) (fun s t ht => by
        have h1 (k : ℕ) (hk : k ≤ 2) := hC₂ k hk (s, t) ⟨mem_univ _, ht⟩
        simp only [mul_one] at h1
        have h2 := h1 0 (by norm_num)
        have h3 := h1 1 (by norm_num)
        have h4 := h1 2 le_rfl
        rw [norm_iteratedFDeriv_zero] at h2
        rw [norm_iteratedFDeriv_one] at h3
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h4
        refine ⟨h2.trans (le_max_left _ _), h3.trans (le_max_left _ _), h4.trans (le_max_left _ _),
          ?_⟩
        rcases lt_or_ge t (μ / 16) with h5 | h5
        · have h6 := hone (s, t) ⟨(hJ ht).1, h5⟩
          rw [h6.fderiv_eq, hvec (s, t) ⟨(hJ ht).1, h5⟩]
          simp
        · obtain ⟨h6, h7⟩ := hC₁ s t ⟨by linarith, ht.2⟩
          exact ⟨h6.trans (by simp), h7.trans (by simp)⟩) (2 * Y)
    refine ⟨K', fun s x hx hx' => hK' (s, x) ?_ hx'⟩
    have h1 := (le_abs_self _).trans (hY x.2 hx')
    linarith [hx.2]

end SeibergWitten.HeegaardPlug
