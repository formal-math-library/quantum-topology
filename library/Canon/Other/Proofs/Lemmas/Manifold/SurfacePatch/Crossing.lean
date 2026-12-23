import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Transversal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Chords cut out by a transverse circle

In logarithmic coordinates round a transverse circle the edge of a region is near each meeting
point the graph of an angle over the log radius. An arc of the circle in the region between two
consecutive meeting points is therefore a chord with a strip round it.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric Real

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S Ω C : Set V}

/-- The logarithmic polar coordinates round the circle of radius `r` of a patch. -/
def polarPatch (φ₁ : SurfacePatch S) (r : ℝ) (w : ℂ) : V := φ₁ ((r : ℂ) * Complex.exp w)

variable {φ₁ : SurfacePatch S} {r : ℝ}

lemma contDiff_polarPatch : ContDiff ℝ ∞ (polarPatch φ₁ r) :=
  φ₁.contDiff.comp (contDiff_const.mul (Complex.contDiff_exp (n := ∞) (𝕜 := ℝ)))

lemma injective_fderiv_polarPatch (hr : 0 < r) (w : ℂ) :
    Injective (fderiv ℝ (polarPatch φ₁ r) w) := by
  have hm : HasFDerivAt (fun w : ℂ => (r : ℂ) * Complex.exp w)
      (((r : ℂ) * Complex.exp w) • (1 : ℂ →L[ℝ] ℂ)) w :=
    ((Complex.hasDerivAt_exp w).const_mul (r : ℂ)).complexToReal_fderiv
  have h := (φ₁.contDiff.differentiable (by simp) ((r : ℂ) * Complex.exp w)).hasFDerivAt.comp w hm
  rw [show fderiv ℝ (polarPatch φ₁ r) w = _ from h.fderiv]
  refine (φ₁.injective_fderiv _).comp fun u v huv => ?_
  simpa [hr.ne', Complex.exp_ne_zero] using huv

lemma norm_polarCoord (hr : 0 < r) (w : ℂ) :
    ‖(r : ℂ) * Complex.exp w‖ = r * Real.exp w.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp]

lemma polarPatch_mem_sphere (hr : 0 < r) (θ : ℝ) :
    polarPatch φ₁ r (θ * Complex.I) ∈ φ₁ '' sphere 0 r :=
  mem_image_of_mem _ (by rw [mem_sphere_zero_iff_norm, norm_polarCoord hr]; simp)

lemma polarPatch_periodic (w : ℂ) :
    polarPatch φ₁ r (w + 2 * π * Complex.I) = polarPatch φ₁ r w := by
  rw [polarPatch, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, polarPatch]

/-- The plane is carried onto a neighbourhood of the band between two graphs over an interval,
the strip `0 ≤ im z ≤ 1` onto the band itself. -/
lemma exists_bandEmbedding {δ A B m : ℝ} (hδ : 0 < δ) (hm : 0 < m) {ga gb : ℝ → ℝ}
    (hg : ∀ s, |s| < δ → ContDiffAt ℝ ∞ ga s ∧ ContDiffAt ℝ ∞ gb s ∧
      A + m ≤ ga s ∧ ga s < gb s ∧ gb s + m ≤ B) :
    ∃ Φ : ℂ → ℂ, IsPlaneEmbedding Φ ∧ ∀ z, |(Φ z).re| < δ ∧ (Φ z).im ∈ Ioo A B ∧
      ((Φ z).re = 0 ↔ z.re = 0) ∧ ((Φ z).re < 0 ↔ z.re < 0) ∧ (0 < (Φ z).re ↔ 0 < z.re) ∧
      (ga (Φ z).re ≤ (Φ z).im ↔ 0 ≤ z.im) ∧ ((Φ z).im ≤ gb (Φ z).re ↔ z.im ≤ 1) ∧
      ((Φ z).im = ga (Φ z).re ↔ z.im = 0) ∧ ((Φ z).im = gb (Φ z).re ↔ z.im = 1) := by
  -- the coordinates of the strip
  set e := m / (4 * (B - A)) with he
  have he0 : 0 < e := div_pos hm (by linarith [(hg 0 (by simpa using hδ)).2.2.1,
    (hg 0 (by simpa using hδ)).2.2.2.1, (hg 0 (by simpa using hδ)).2.2.2.2])
  set R : ℝ := 1 + 2 * e with hR
  have hR1 : 0 < R ^ 2 - 1 := by nlinarith
  set k₁ : ℝ := (√(R ^ 2 - 1))⁻¹ with hk₁
  set q := OpenPartialHomeomorph.univBall (0 : ℝ) R with hq
  set p := OpenPartialHomeomorph.univBall (0 : ℝ) δ with hp
  have hR0 : 0 < R := by linarith
  have hqmem : ∀ u : ℝ, q u ∈ ball (0 : ℝ) R := fun u => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hR0]
    exact q.map_source (by simp [hq])
  have hpmem : ∀ u : ℝ, p u ∈ ball (0 : ℝ) δ := fun u => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ]
    exact p.map_source (by simp [hp])
  have happ : ∀ (ρ : ℝ), 0 < ρ → ∀ u : ℝ,
      OpenPartialHomeomorph.univBall (0 : ℝ) ρ u = ρ * ((√(1 + u ^ 2))⁻¹ * u) := fun ρ hρ u => by
    rw [OpenPartialHomeomorph.univBall, dif_pos hρ]
    change ρ • ((√(1 + ‖u‖ ^ 2))⁻¹ • u) + 0 = _
    rw [add_zero, Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul]
  set f : ℝ → ℝ := fun u => 1 / 2 + q (k₁ * (2 * u - 1)) / 2 with hf
  have hfd : ContDiff ℝ ∞ f := contDiff_const.add ((OpenPartialHomeomorph.contDiff_univBall.comp
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const 2)
  have hf01 : f 0 = 0 ∧ f 1 = 1 := by
    have h1 : R * ((√(1 + k₁ ^ 2))⁻¹ * k₁) = 1 := by
      have h2 : 1 + k₁ ^ 2 = (R * k₁) ^ 2 := by
        rw [hk₁, mul_pow, inv_pow, Real.sq_sqrt hR1.le]
        field_simp
        ring
      have hk0 : 0 < k₁ := by positivity
      rw [h2, Real.sqrt_sq (by positivity)]
      field_simp
    constructor <;> simp only [hf, hq, happ R hR0]
    · rw [show k₁ * (2 * 0 - 1) = -k₁ by ring, neg_sq]
      linarith
    · rw [show k₁ * (2 * 1 - 1) = k₁ by ring]
      linarith
  have hfmono : StrictMono f := by
    refine (hfd.continuous.strictMono_of_inj fun u v huv => ?_).resolve_right fun hanti =>
      absurd (hanti zero_lt_one) (by rw [hf01.1, hf01.2]; norm_num)
    simp only [hf] at huv
    have h1 := congrArg q.symm (show q (k₁ * (2 * u - 1)) = q (k₁ * (2 * v - 1)) by linarith)
    rw [q.left_inv (by simp [hq]), q.left_inv (by simp [hq])] at h1
    have hk0 : 0 < k₁ := by positivity
    linarith [mul_left_cancel₀ hk0.ne' h1]
  have hfmem : ∀ u, f u ∈ Ioo (-e) (1 + e) := fun u => by
    have := hqmem (k₁ * (2 * u - 1))
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at this
    exact ⟨by simp only [hf]; linarith, by simp only [hf]; linarith⟩
  set Θ : ℂ → ℝ := fun z => ga (p z.re) + f z.im * (gb (p z.re) - ga (p z.re)) with hΘ
  set Φ : ℂ → ℂ := fun z => (p z.re : ℂ) + (Θ z : ℂ) * Complex.I with hΦ
  have hps : ∀ z : ℂ, |p z.re| < δ := fun z => by simpa using hpmem z.re
  have hΘmem : ∀ z, Θ z ∈ Ioo A B := fun z => by
    obtain ⟨-, -, h1, h2, h3⟩ := hg _ (hps z)
    have h4 := hfmem z.im
    have h5 : e * (gb (p z.re) - ga (p z.re)) ≤ m / 4 := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    constructor <;> simp only [hΘ] <;> nlinarith [h4.1, h4.2]
  have hpd : ContDiff ℝ ∞ p := OpenPartialHomeomorph.contDiff_univBall
  have hgd : ∀ z : ℂ, ContDiffAt ℝ ∞ ga (p z.re) ∧ ContDiffAt ℝ ∞ gb (p z.re) := fun z =>
    ⟨(hg _ (hps z)).1, (hg _ (hps z)).2.1⟩
  have hΦd : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun z => by
    have hre : ContDiffAt ℝ ∞ (fun z : ℂ => p z.re) z :=
      (hpd.comp Complex.reCLM.contDiff).contDiffAt
    have hga' := (hgd z).1.comp z hre
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hga'.add
        ((hfd.comp Complex.imCLM.contDiff).contDiffAt.mul
          (((hgd z).2.comp z hre).sub hga')))).mul contDiffAt_const)
  have hΦre : ∀ z, (Φ z).re = p z.re := fun z => by simp [hΦ]
  have hΦim : ∀ z, (Φ z).im = Θ z := fun z => by simp [hΦ]
  have hk0 : 0 < k₁ := by positivity
  set back : ℂ → ℂ := fun w => (p.symm w.re : ℂ) +
    (((q.symm (2 * ((w.im - ga w.re) / (gb w.re - ga w.re)) - 1)) / k₁ + 1) / 2 : ℝ) * Complex.I
    with hback
  have hinv : ∀ z, back (Φ z) = z := fun z => by
    simp only [hback, hΦre, hΦim, hΘ]
    rw [p.left_inv (by simp [hp]), add_sub_cancel_left,
      mul_div_cancel_right₀ _ (sub_pos.2 (hg _ (hps z)).2.2.2.1).ne']
    simp only [hf]
    rw [show 2 * (1 / 2 + q (k₁ * (2 * z.im - 1)) / 2) - 1 = q (k₁ * (2 * z.im - 1)) by ring,
      q.left_inv (by simp [hq]), mul_div_cancel_left₀ _ hk0.ne',
      show (2 * z.im - 1 + 1) / 2 = z.im by ring]
    exact Complex.re_add_im z
  have hΦemb : IsPlaneEmbedding Φ := .of_leftInverse hΦd (g := back) (fun z => by
    have hre : DifferentiableAt ℝ (fun w : ℂ => w.re) (Φ z) := Complex.reCLM.differentiableAt
    have him : DifferentiableAt ℝ (fun w : ℂ => w.im) (Φ z) := Complex.imCLM.differentiableAt
    have hga' : DifferentiableAt ℝ (fun w : ℂ => ga w.re) (Φ z) :=
      DifferentiableAt.comp (g := ga) (f := fun w : ℂ => w.re) _
        (by rw [hΦre]; exact (hgd z).1.differentiableAt (by simp)) hre
    have hgb' : DifferentiableAt ℝ (fun w : ℂ => gb w.re) (Φ z) :=
      DifferentiableAt.comp (g := gb) (f := fun w : ℂ => w.re) _
        (by rw [hΦre]; exact (hgd z).2.differentiableAt (by simp)) hre
    have hsymm : ∀ {ρ : ℝ}, 0 < ρ → ∀ y ∈ ball (0 : ℝ) ρ,
        DifferentiableAt ℝ (OpenPartialHomeomorph.univBall (0 : ℝ) ρ).symm y := fun _ y hy =>
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
        (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have h1 : DifferentiableAt ℝ (fun w : ℂ => p.symm w.re) (Φ z) :=
      DifferentiableAt.comp (g := p.symm) (f := fun w : ℂ => w.re) _
        (hsymm hδ _ (by rw [hΦre]; exact hpmem _)) hre
    have hden' : gb (Φ z).re - ga (Φ z).re ≠ 0 := by
      rw [hΦre]
      exact (sub_pos.2 (hg _ (hps z)).2.2.2.1).ne'
    have hquot : DifferentiableAt ℝ
        (fun w : ℂ => 2 * ((w.im - ga w.re) / (gb w.re - ga w.re)) - 1) (Φ z) := by
      simp only [div_eq_mul_inv]
      exact (((him.sub hga').mul ((hgb'.sub hga').inv hden')).const_mul 2).sub_const 1
    have h2 : DifferentiableAt ℝ (fun w : ℂ =>
        q.symm (2 * ((w.im - ga w.re) / (gb w.re - ga w.re)) - 1)) (Φ z) :=
      DifferentiableAt.comp (g := q.symm) _ (hsymm hR0 _ (by
        simp only [hΦre, hΦim, hΘ]
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 (hg _ (hps z)).2.2.2.1).ne']
        simp only [hf]
        rw [show 2 * (1 / 2 + q (k₁ * (2 * z.im - 1)) / 2) - 1 = q (k₁ * (2 * z.im - 1)) by ring]
        exact hqmem _)) hquot
    have h3 : DifferentiableAt ℝ (fun w : ℂ => ((q.symm
        (2 * ((w.im - ga w.re) / (gb w.re - ga w.re)) - 1) / k₁ + 1) / 2 : ℝ)) (Φ z) := by
      fun_prop
    show DifferentiableAt ℝ back (Φ z)
    simp only [hback]
    fun_prop) hinv
  have hpsign : ∀ u : ℝ, (p u = 0 ↔ u = 0) ∧ (p u < 0 ↔ u < 0) ∧ (0 < p u ↔ 0 < u) := fun u => by
    rw [hp, happ _ hδ, ← mul_assoc]
    have : 0 < δ * (√(1 + u ^ 2))⁻¹ := by positivity
    exact ⟨by simp [this.ne'], ⟨fun h1 => by nlinarith, mul_neg_of_pos_of_neg this⟩,
      mul_pos_iff_of_pos_left this⟩
  refine ⟨Φ, hΦemb, fun z => ?_⟩
  have hlt := sub_pos.2 (hg _ (hps z)).2.2.2.1
  rw [hΦre, hΦim]
  refine ⟨hps z, hΘmem z, (hpsign _).1, (hpsign _).2.1, (hpsign _).2.2, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hΘ]
  · rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_right hlt, ← hf01.1, hfmono.le_iff_le,
      hf01.1]
  · rw [← le_sub_iff_add_le', mul_le_iff_le_one_left hlt, ← hf01.2, hfmono.le_iff_le, hf01.2]
  · rw [add_eq_left, mul_eq_zero, or_iff_left hlt.ne', ← hf01.1, hfmono.injective.eq_iff, hf01.1]
  · rw [← eq_sub_iff_add_eq', mul_eq_right₀ hlt.ne', ← hf01.2, hfmono.injective.eq_iff, hf01.2]

variable [FiniteDimensional ℝ V]

namespace IsRegion

variable (h : IsRegion S Ω C)
include h

/-- Where a transverse circle meets the edge, the edge is a graph over the log radius. -/
theorem exists_graph (hr : 0 < r) (ht : IsTransversal C φ₁ r) {θ₀ : ℝ}
    (hθ₀ : polarPatch φ₁ r (θ₀ * Complex.I) ∈ C) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η ∈ Ioc 0 η₀, ∃ δ > (0 : ℝ), ∃ g : ℝ → ℝ, g 0 = θ₀ ∧
      (∀ s, |s| < δ → |g s - θ₀| < η / 2 ∧ ContDiffAt ℝ ∞ g s ∧ ∀ θ, |θ - θ₀| ≤ η →
        (polarPatch φ₁ r (s + θ * Complex.I) ∈ C ↔ θ = g s)) ∧
      ((∀ s, |s| < δ → ∀ θ, |θ - θ₀| ≤ η →
          (polarPatch φ₁ r (s + θ * Complex.I) ∈ Ω ↔ g s ≤ θ)) ∨
        ∀ s, |s| < δ → ∀ θ, |θ - θ₀| ≤ η →
          (polarPatch φ₁ r (s + θ * Complex.I) ∈ Ω ↔ θ ≤ g s)) := by
  set E := polarPatch φ₁ r with hE
  set w₀ : ℂ := θ₀ * Complex.I with hw₀
  obtain ⟨χ, hχ0, hχ⟩ := h.exists_patch _ hθ₀
  have hev : ∀ᶠ w in 𝓝 w₀, E w ∈ range χ :=
    (tendsto_nhdsWithin_iff.2 ⟨contDiff_polarPatch.continuous.continuousAt,
      Eventually.of_forall fun w => φ₁.mem _⟩).eventually (χ.range_mem_nhdsWithin ⟨0, hχ0⟩)
  set G : ℂ → ℂ := χ.inv ∘ E with hG
  have hG0 : G w₀ = 0 := by
    show χ.inv (E w₀) = 0
    rw [← hχ0, χ.inv_apply]
  have hGs : ContDiffAt ℝ ∞ G w₀ := χ.contDiffAt_inv_comp contDiff_polarPatch.contDiffAt hev
  have hGinj : Injective (fderiv ℝ G w₀) := χ.injective_fderiv_inv_comp
    contDiff_polarPatch.contDiffAt hev (injective_fderiv_polarPatch hr _)
  set H : ℂ → ℝ := fun w => (G w).im with hH
  have hHs : ContDiffAt ℝ ∞ H w₀ := Complex.imCLM.contDiff.contDiffAt.comp w₀ hGs
  set c := fderiv ℝ H w₀ Complex.I with hc
  have hHd : fderiv ℝ H w₀ = Complex.imCLM.comp (fderiv ℝ G w₀) :=
    (Complex.imCLM.hasFDerivAt.comp w₀ (hGs.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hc0 : c ≠ 0 := fun h0 => by
    have him : (fderiv ℝ G w₀ Complex.I).im = 0 := by simpa [hc, hHd] using h0
    have hx1 : χ 0 ∈ range φ₁ := hχ0 ▸ mem_range_self _
    have hev₁ : ∀ᶠ z in 𝓝 (0 : ℂ), χ z ∈ range φ₁ :=
      (tendsto_nhdsWithin_iff.2 ⟨χ.continuous.continuousAt, Eventually.of_forall χ.mem⟩).eventually
        (φ₁.range_mem_nhdsWithin hx1)
    set N : ℂ → ℝ := fun z => Complex.normSq (φ₁.inv (χ z)) with hN
    have hNd : DifferentiableAt ℝ N 0 := by
      have h1 := (φ₁.contDiffAt_inv_comp χ.contDiff.contDiffAt hev₁).differentiableAt (by simp)
      simp only [hN, Complex.normSq_apply]
      exact ((Complex.reCLM.differentiableAt.comp _ h1).mul
        (Complex.reCLM.differentiableAt.comp _ h1)).add
        ((Complex.imCLM.differentiableAt.comp _ h1).mul
          (Complex.imCLM.differentiableAt.comp _ h1))
    have hne := ht _ ⟨hθ₀, polarPatch_mem_sphere hr θ₀⟩ χ hχ0
      (Eventually.of_forall fun z => (hχ z).2)
    have hline : HasDerivAt (radiusSq φ₁ χ) (fderiv ℝ N 0 1) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := N) (by simpa using hNd.hasFDerivAt)
        Complex.ofRealCLM.hasDerivAt
    have hid : (N ∘ G) =ᶠ[𝓝 w₀] fun w => r ^ 2 * (Real.exp w.re) ^ 2 := hev.mono fun w hw => by
      show Complex.normSq (φ₁.inv (χ (χ.inv (E w)))) = _
      rw [χ.apply_inv hw, hE, polarPatch, φ₁.inv_apply, Complex.normSq_eq_norm_sq,
        norm_polarCoord hr]
      ring
    have hrad : HasFDerivAt (fun w : ℂ => r ^ 2 * (Real.exp w.re) ^ 2)
        ((r ^ 2 * (2 * Real.exp w₀.re * Real.exp w₀.re)) • Complex.reCLM) w₀ :=
      (((Real.hasDerivAt_exp w₀.re).pow 2).const_mul (r ^ 2)).comp_hasFDerivAt w₀
        Complex.reCLM.hasFDerivAt |>.congr_fderiv (by simp)
    have hcompd : HasFDerivAt (N ∘ G) ((fderiv ℝ N 0).comp (fderiv ℝ G w₀)) w₀ :=
      HasFDerivAt.comp w₀ (hG0.symm ▸ hNd.hasFDerivAt)
        (hGs.differentiableAt (by simp)).hasFDerivAt
    have hz : fderiv ℝ N 0 (fderiv ℝ G w₀ Complex.I) = 0 := by
      have := congrArg (fun A : ℂ →L[ℝ] ℝ => A Complex.I)
        (hcompd.unique (hrad.congr_of_eventuallyEq hid))
      simpa using this
    have ha : fderiv ℝ G w₀ Complex.I = (fderiv ℝ G w₀ Complex.I).re • (1 : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    rw [ha, map_smul, smul_eq_mul, ← hline.deriv, mul_eq_zero, or_iff_left hne] at hz
    exact Complex.I_ne_zero (hGinj (by rw [map_zero, ha, hz, zero_smul]))
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * c := by
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  have hcev : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ 1 H w ∧ 0 < ε * fderiv ℝ H w Complex.I ∧ E w ∈ range χ :=
    ((hHs.of_le (m := 1) (by simp)).eventually (by simp)).and
      ((((hHs.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).const_mul
        ε |>.eventually_const_lt hεc).and hev)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hcev
  set η := min (e / 2) η₀ with hη
  have hη0 : 0 < η := lt_min (half_pos he) hη₀
  have hHsm : ∀ w, dist w w₀ < e → ContDiffAt ℝ ∞ H w := fun w hw =>
    Complex.imCLM.contDiff.contDiffAt.comp w (χ.contDiffAt_inv_comp contDiff_polarPatch.contDiffAt
      (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball.2 hw)) fun y hy => (hball hy).2.2))
  have hdist : ∀ s θ : ℝ, |s| < η → |θ - θ₀| ≤ η → dist (s + θ * Complex.I : ℂ) w₀ < e := by
    intro s θ hs hθ
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [hw₀, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im, mul_zero, sub_zero, add_zero, mul_one, zero_add]
    linarith [min_le_left (e / 2) η₀]
  set F : ℝ → ℝ → ℝ := fun s θ => ε * H (s + θ * Complex.I) with hF
  have hFd : ∀ s θ : ℝ, |s| < η → |θ - θ₀| ≤ η → HasDerivAt (F s)
      (ε * fderiv ℝ H (s + θ * Complex.I) Complex.I) θ := fun s θ hs hθ => by
    have h1 : HasDerivAt (fun θ : ℝ => (s : ℂ) + θ * Complex.I) Complex.I θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add (s : ℂ)
    exact ((hHsm _ (hdist s θ hs hθ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ h1
      |>.const_mul ε
  have hmono : ∀ s, |s| < η → StrictMonoOn (F s) (Icc (θ₀ - η) (θ₀ + η)) := fun s hs => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun θ hθ => (hFd s θ hs
      (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).continuousAt.continuousWithinAt)
      fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hθ' : |θ - θ₀| ≤ η := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [(hFd s θ hs hθ').deriv]
    exact (hball (hdist s θ hs hθ')).2.1
  have hF0 : F 0 θ₀ = 0 := by simp [hF, hH, ← hw₀, hG0]
  have hmem : ∀ a : ℝ, |a - θ₀| ≤ η → a ∈ Icc (θ₀ - η) (θ₀ + η) := fun a ha =>
    ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩
  -- the strict signs a quarter off the meeting point persist
  obtain ⟨δ, hδ, hδη, hsign⟩ : ∃ δ > (0 : ℝ), δ ≤ η ∧ ∀ s, |s| < δ →
      F s (θ₀ - η / 3) < 0 ∧ 0 < F s (θ₀ + η / 3) := by
    have hct : ∀ a, |a - θ₀| ≤ η → ContinuousAt (fun s => F s a) 0 := fun a ha => by
      have := (hHsm _ (hdist 0 a (by simpa using hη0) ha)).continuousAt
      exact (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) + a * Complex.I) this
        (by fun_prop)).const_mul ε
    have h0 : |(0 : ℝ)| < η := by simpa using hη0
    have hm : θ₀ ∈ Icc (θ₀ - η) (θ₀ + η) := hmem θ₀ (by simpa using hη0.le)
    have ha₁ : |θ₀ - η / 3 - θ₀| ≤ η := by rw [abs_le]; constructor <;> linarith
    have ha₂ : |θ₀ + η / 3 - θ₀| ≤ η := by rw [abs_le]; constructor <;> linarith
    have hneg := hF0 ▸ hmono 0 h0 (hmem _ ha₁) hm (by linarith)
    have hpos := hF0 ▸ hmono 0 h0 hm (hmem _ ha₂) (by linarith)
    obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.1
      (((hct _ ha₁).eventually_lt_const hneg).and ((hct _ ha₂).eventually_const_lt hpos))
    exact ⟨min d η, lt_min hd hη0, min_le_right _ _,
      fun s hs => hds (by simpa using hs.trans_le (min_le_left _ _))⟩
  have hzero : ∀ s, |s| < δ → ∃ θ ∈ Ioo (θ₀ - η / 3) (θ₀ + η / 3), F s θ = 0 := fun s hs =>
    intermediate_value_Ioo (by linarith) (fun θ hθ => (hFd s θ (hs.trans_le hδη)
      (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).continuousAt.continuousWithinAt)
      ⟨(hsign s hs).1, (hsign s hs).2⟩
  choose! g hg hgF using hzero
  have hgη : ∀ s, |s| < δ → |g s - θ₀| < η / 2 := fun s hs =>
    abs_lt.2 ⟨by linarith [(hg s hs).1], by linarith [(hg s hs).2]⟩
  have hgle : ∀ s, |s| < δ → |g s - θ₀| ≤ η := fun s hs => (hgη s hs).le.trans (by linarith)
  have huniq : ∀ s, |s| < δ → ∀ θ, |θ - θ₀| ≤ η → (0 ≤ F s θ ↔ g s ≤ θ) ∧ (F s θ = 0 ↔ θ = g s) :=
    fun s hs θ hθ => by
      have hm := hmono s (hs.trans_le hδη)
      rw [← hgF s hs]
      exact ⟨hm.le_iff_le (hmem _ (hgle s hs)) (hmem _ hθ),
        hm.injOn.eq_iff (hmem _ hθ) (hmem _ (hgle s hs))⟩
  have hgc : ∀ s, |s| < δ → ContinuousAt g s := fun s hs => by
    rw [Metric.continuousAt_iff]
    intro e' he'
    set k := min (e' / 2) (η / 8) with hk
    have hk0 : 0 < k := lt_min (by linarith) (by linarith)
    have hka : ∀ σ' : ℝ, |σ'| ≤ k → |g s + σ' - θ₀| ≤ η := fun σ' hσ => by
      have := abs_lt.1 (hgη s hs)
      have := abs_le.1 hσ
      exact abs_le.2 ⟨by linarith [min_le_right (e' / 2) (η / 8)],
        by linarith [min_le_right (e' / 2) (η / 8)]⟩
    have hct : ∀ a, |a - θ₀| ≤ η → ContinuousAt (fun s => F s a) s := fun a ha => by
      have := (hHsm _ (hdist s a (hs.trans_le hδη) ha)).continuousAt
      exact (ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) + a * Complex.I) this
        (by fun_prop)).const_mul ε
    have hk' : |-k| ≤ k := by rw [abs_neg, abs_of_pos hk0]
    have hk'' : |k| ≤ k := (abs_of_pos hk0).le
    have hm := hmono s (hs.trans_le hδη)
    have hneg : F s (g s + -k) < 0 :=
      hgF s hs ▸ hm (hmem _ (hka _ hk')) (hmem _ (hgle s hs)) (by linarith)
    have hpos : 0 < F s (g s + k) :=
      hgF s hs ▸ hm (hmem _ (hgle s hs)) (hmem _ (hka _ hk'')) (by linarith)
    obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.1
      (((hct _ (hka _ hk')).eventually_lt_const hneg).and
        (((hct _ (hka _ hk'')).eventually_const_lt hpos).and
          (continuous_abs.continuousAt.eventually_lt_const hs)))
    refine ⟨d, hd, fun s' hs' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hds hs'
    have hl : g s + -k < g s' := not_le.1 fun hle =>
      h1.not_ge ((huniq s' h3 _ (hka _ hk')).1.2 hle)
    have hu : g s' ≤ g s + k := (huniq s' h3 _ (hka _ hk'')).1.1 h2.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (e' / 2) (η / 8)]
  have hgs : ∀ s, |s| < δ → ContDiffAt ℝ ∞ g s := fun s hs => by
    set w : ℂ := s + g s * Complex.I
    have hw : dist w w₀ < e := hdist s (g s) (hs.trans_le hδη) (hgle s hs)
    set Ψ : ℂ → ℂ := fun v => (v.re : ℂ) + (H v : ℂ) * Complex.I
    have hΨ : ContDiffAt ℝ ∞ Ψ w :=
      (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt.add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp w (hHsm w hw)).mul contDiffAt_const)
    have hΨd : HasFDerivAt Ψ (Complex.ofRealCLM.comp Complex.reCLM +
        Complex.I • Complex.ofRealCLM.comp (fderiv ℝ H w)) w :=
      (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.add
        ((Complex.ofRealCLM.hasFDerivAt.comp w
          ((hHsm w hw).differentiableAt (by simp)).hasFDerivAt).mul_const Complex.I)
    have hΨinj : Injective (fderiv ℝ Ψ w) := by
      rw [hΨd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.re = 0 := by simpa using congrArg Complex.re hv
      have h2 : fderiv ℝ H w v = 0 := by simpa using congrArg Complex.im hv
      rw [show v = v.im • Complex.I from Complex.ext (by simp [h1]) (by simp), map_smul,
        smul_eq_mul, mul_eq_zero] at h2
      have h3 : fderiv ℝ H w Complex.I ≠ 0 := fun h0 =>
        (hball hw).2.1.ne' (by rw [h0, mul_zero])
      exact Complex.ext (by simp [h1]) (by simpa using h2.resolve_right h3)
    obtain ⟨L, hL, hLev⟩ := exists_contDiffAt_leftInverse hΨ hΨinj
    have hval : ∀ s', |s'| < δ → Ψ (s' + g s' * Complex.I) = s' := fun s' hs' => by
      have hz := hgF s' hs'
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hz' : H (s' + g s' * Complex.I) = 0 := (mul_eq_zero.1 hz).resolve_left hε0
      simp [Ψ, hz']
    rw [show Ψ w = (s : ℂ) from hval s hs] at hL
    have hLs : ContDiffAt ℝ ∞ (fun s' : ℝ => (L s').im) s :=
      Complex.imCLM.contDiff.contDiffAt.comp s
        (hL.comp s Complex.ofRealCLM.contDiff.contDiffAt)
    refine hLs.congr_of_eventuallyEq ?_
    have htend : Tendsto (fun s' : ℝ => (s' : ℂ) + g s' * Complex.I) (𝓝 s) (𝓝 w) :=
      Complex.continuous_ofReal.continuousAt.add
        ((Complex.continuous_ofReal.continuousAt.comp (hgc s hs)).mul continuousAt_const)
    filter_upwards [htend.eventually hLev,
      continuous_abs.continuousAt.eventually_lt_const hs] with s' h1 h2
    rw [hval s' h2] at h1
    simp [h1]
  refine ⟨η, ⟨hη0, min_le_right _ _⟩, δ, hδ, g, ?_, fun s hs => ⟨hgη s hs, hgs s hs,
    fun θ hθ => ?_⟩, ?_⟩
  · exact ((huniq 0 (by simpa using hδ) θ₀ (by simpa using hη0.le)).2.1 hF0).symm
  · obtain ⟨-, h2⟩ := huniq s hs θ hθ
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨-, -, hr'⟩ := hball (hdist s θ (hs.trans_le hδη) hθ)
    rw [← h2, hF, hH, mul_eq_zero, or_iff_right hε0, ← (hχ _).2, hG, Function.comp_apply,
      χ.apply_inv hr']
  · have hΩiff : ∀ s θ : ℝ, |s| < δ → |θ - θ₀| ≤ η →
        (E (s + θ * Complex.I) ∈ Ω ↔ 0 ≤ H (s + θ * Complex.I)) := fun s θ hs hθ => by
      obtain ⟨-, -, hr'⟩ := hball (hdist s θ (hs.trans_le hδη) hθ)
      show _ ↔ 0 ≤ (χ.inv (E _)).im
      rw [← (hχ _).1, χ.apply_inv hr']
    rcases hε with rfl | rfl
    · exact .inl fun s hs θ hθ => by rw [hΩiff s θ hs hθ, ← (huniq s hs θ hθ).1]; simp [hF]
    · refine .inr fun s hs θ hθ => ?_
      rw [hΩiff s θ hs hθ]
      obtain ⟨h1, h2⟩ := huniq s hs θ hθ
      simp only [hF, neg_one_mul, Left.nonneg_neg_iff, neg_eq_zero] at h1 h2
      constructor
      · intro hH'
        rcases le_total θ (g s) with hle | hle
        · exact hle
        · exact (h2.1 (le_antisymm (h1.2 hle) hH')).le
      · exact fun hle => le_of_not_gt fun hlt => by
          rw [← h2.2 (le_antisymm hle (h1.1 hlt.le))] at hlt
          exact lt_irrefl _ hlt

/-- Between two neighbouring meeting points the region is, for all small log radii, the band
between the two graphs. -/
theorem exists_band (hr : 0 < r) (ht : IsTransversal C φ₁ r)
    (hne : (C ∩ φ₁ '' sphere 0 r).Nonempty) :
    ∃ δ > (0 : ℝ), ∃ A B m : ℝ, ∃ ga gb : ℝ → ℝ, 0 < m ∧ B - A < 2 * π ∧ ∀ s, |s| < δ →
      ContDiffAt ℝ ∞ ga s ∧ ContDiffAt ℝ ∞ gb s ∧ A + m ≤ ga s ∧ ga s < gb s ∧ gb s + m ≤ B ∧
      ∀ θ ∈ Icc A B,
        (polarPatch φ₁ r (s + θ * Complex.I) ∈ Ω ↔ θ ∈ Icc (ga s) (gb s)) ∧
        (polarPatch φ₁ r (s + θ * Complex.I) ∈ C ↔ θ = ga s ∨ θ = gb s) := by
  set E := polarPatch φ₁ r with hE
  have hEI : Continuous fun θ : ℝ => E (θ * Complex.I) :=
    contDiff_polarPatch.continuous.comp (by fun_prop)
  have hper : ∀ θ : ℝ, E ((θ + 2 * π : ℝ) * Complex.I) = E (θ * Complex.I) := fun θ => by
    rw [Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact polarPatch_periodic _
  set X : Set ℝ := {θ | E (θ * Complex.I) ∈ C} with hX
  have hXc : IsClosed X := h.isClosed_boundary.preimage hEI
  -- a meeting point, and next to it a point of the circle in the interior
  obtain ⟨θa, hθa⟩ : X.Nonempty := by
    obtain ⟨x, hxC, z, hz, rfl⟩ := hne
    refine ⟨Complex.arg z, ?_⟩
    show φ₁ ((r : ℂ) * Complex.exp (Complex.arg z * Complex.I)) ∈ C
    rwa [← mem_sphere_zero_iff_norm.1 hz, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨θm, hθmΩ, hθmX⟩ : ∃ θ : ℝ, E (θ * Complex.I) ∈ Ω ∧ θ ∉ X := by
    obtain ⟨η, hη, δ, hδ, g, hg0, hg, hside⟩ := h.exists_graph hr ht hθa one_pos
    have hδ0 : |(0 : ℝ)| < δ := by simpa using hδ
    have key : ∀ θ, |θ - θa| ≤ η → θ ≠ θa → θ ∉ X := fun θ hθ hne' hX' => hne'
      (hg0 ▸ ((hg 0 hδ0).2.2 θ hθ).1 (by simpa [hX] using hX'))
    rcases hside with hs | hs
    · refine ⟨θa + η, ?_, key _ (by simp [abs_of_pos hη.1]) (by linarith [hη.1])⟩
      simpa using (hs 0 hδ0 (θa + η) (by simp [abs_of_pos hη.1])).2 (by linarith [hη.1, hg0])
    · refine ⟨θa - η, ?_, key _ (by simp [abs_of_pos hη.1]) (by linarith [hη.1])⟩
      simpa using (hs 0 hδ0 (θa - η) (by simp [abs_of_pos hη.1])).2 (by linarith [hη.1, hg0])
  -- the neighbouring meeting points on either side
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θa + k * (2 * π) ∈ Icc θm (θm + 2 * π) :=
    ⟨-toIcoDiv two_pi_pos θm θa, by
      have h1 := toIcoMod_mem_Ico two_pi_pos θm θa
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at h1
      push_cast
      constructor <;> linarith [h1.1, h1.2]⟩
  have hXk : ∀ θ ∈ X, ∀ n : ℤ, θ + n * (2 * π) ∈ X := fun θ hθ n => by
    have hp : Periodic (fun t : ℝ => E (t * Complex.I)) (2 * π) := hper
    show E (_ * Complex.I) ∈ C
    rw [show E (((θ + n * (2 * π) : ℝ) : ℂ) * Complex.I) = E (θ * Complex.I) from hp.int_mul n θ]
    exact hθ
  obtain ⟨b, ⟨hbI, hbX⟩, hbmin⟩ :=
    (isCompact_Icc.inter_right hXc : IsCompact (Icc θm (θm + 2 * π) ∩ X)).exists_isLeast
      ⟨_, hk, hXk θa hθa k⟩
  obtain ⟨a, ⟨haI, haX⟩, hamax⟩ :=
    (isCompact_Icc.inter_right hXc : IsCompact (Icc (b - 2 * π) θm ∩ X)).exists_isGreatest
      ⟨b - 2 * π, ⟨⟨le_rfl, by linarith [hbI.2]⟩, by simpa [sub_eq_add_neg] using hXk b hbX (-1)⟩⟩
  have ham : a < θm := haI.2.lt_of_ne fun he => hθmX (he ▸ haX)
  have hmb : θm < b := hbI.1.lt_of_ne fun he => hθmX (he ▸ hbX)
  have hmid : ∀ θ ∈ Ioo a b, θ ∉ X := fun θ hθ hθX => by
    rcases le_total θ θm with hle | hle
    · exact (hamax ⟨⟨by linarith [haI.1, hθ.1], hle⟩, hθX⟩).not_gt hθ.1
    · exact (hbmin ⟨⟨hle, by linarith [hbI.2, hθ.2]⟩, hθX⟩).not_gt hθ.2
  have hmidΩ : ∀ θ ∈ Ioo a b, E (θ * Complex.I) ∈ Ω := by
    rcases h.subset_or_disjoint (isPreconnected_Ioo.image _ hEI.continuousOn)
      (image_subset_iff.2 fun θ _ => φ₁.mem _)
      (disjoint_left.2 fun _ ⟨θ, hθ, hx⟩ hC => hmid θ hθ (by rw [← hx] at hC; exact hC))
      with hsub | hdis
    · exact fun θ hθ => hsub ⟨θ, hθ, rfl⟩
    · exact absurd hθmΩ (disjoint_left.1 hdis ⟨θm, ⟨ham, hmb⟩, rfl⟩)
  -- the two graphs and the side of the region at each
  have hab : a < b := ham.trans hmb
  obtain ⟨ηb, hηb, δb, hδb, gb, hgb0, hgb, hsb⟩ :=
    h.exists_graph hr ht hbX (η₀ := (b - a) / 2) (by linarith)
  have hsideb : ∀ s, |s| < δb → ∀ θ, |θ - b| ≤ ηb →
      (E (s + θ * Complex.I) ∈ Ω ↔ θ ≤ gb s) := hsb.resolve_left fun hs => by
    have h0 : |(0 : ℝ)| < δb := by simpa using hδb
    have := (hs 0 h0 (b - ηb / 2) (by rw [abs_le]; constructor <;> linarith [hηb.1])).1
      (by simpa using hmidΩ (b - ηb / 2) ⟨by linarith [hηb.1, hηb.2], by linarith [hηb.1]⟩)
    linarith [hηb.1, hgb0 ▸ this]
  have hwidth : b - a < 2 * π := by
    refine lt_of_le_of_ne (by linarith [haI.1]) fun he => ?_
    have h0 : |(0 : ℝ)| < δb := by simpa using hδb
    have h1 := hmidΩ (a + ηb / 2) ⟨by linarith [hηb.1], by linarith [hηb.1, hηb.2]⟩
    rw [← hper, show a + ηb / 2 + 2 * π = b + ηb / 2 by linarith] at h1
    have := (hsideb 0 h0 (b + ηb / 2) (by rw [abs_le]; constructor <;> linarith [hηb.1])).1
      (by simpa using h1)
    linarith [hηb.1, hgb0 ▸ this]
  obtain ⟨ηa, hηa, δa, hδa, ga, hga0, hga, hsa⟩ := h.exists_graph hr ht haX
    (η₀ := min ((b - a) / 2) ((2 * π - (b - a)) / 4)) (lt_min (by linarith) (by linarith))
  have hηa2 : ηa ≤ (b - a) / 2 := hηa.2.trans (min_le_left _ _)
  have hsidea : ∀ s, |s| < δa → ∀ θ, |θ - a| ≤ ηa →
      (E (s + θ * Complex.I) ∈ Ω ↔ ga s ≤ θ) := hsa.resolve_right fun hs => by
    have h0 : |(0 : ℝ)| < δa := by simpa using hδa
    have := (hs 0 h0 (a + ηa / 2) (by rw [abs_le]; constructor <;> linarith [hηa.1])).1
      (by simpa using hmidΩ (a + ηa / 2) ⟨by linarith [hηa.1], by linarith [hηa.1]⟩)
    linarith [hηa.1, hga0 ▸ this]
  set ηb' := min ηb ((2 * π - (b - a)) / 4) with hηb'
  have hηb0 : 0 < ηb' := lt_min hηb.1 (by linarith)
  -- between the graphs the points are interior, uniformly in the log radius
  obtain ⟨δm, hδm, hmidU⟩ : ∃ δ > (0 : ℝ), ∀ s, |s| < δ → ∀ θ ∈ Icc (a + ηa) (b - ηb'),
      E (s + θ * Complex.I) ∈ Ω ∧ E (s + θ * Complex.I) ∉ C := by
    have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ θ ∈ Icc (a + ηa) (b - ηb'),
        E (s + θ * Complex.I) ∈ Ω ∧ E (s + θ * Complex.I) ∉ C := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
      have hθ' : θ ∈ Ioo a b := ⟨by linarith [hθ.1, hηa.1], by linarith [hθ.2, hηb0]⟩
      have hC : E (θ * Complex.I) ∉ C := hmid θ hθ'
      have htend : Tendsto (fun q : ℝ × ℝ => E (q.1 + q.2 * Complex.I)) (𝓝 (0, θ))
          (𝓝[S] E (θ * Complex.I)) :=
        tendsto_nhdsWithin_iff.2 ⟨(contDiff_polarPatch.continuous.comp (by fun_prop)).tendsto'
          _ _ (by simp [hE]), Eventually.of_forall fun q => φ₁.mem _⟩
      exact (htend.eventually (h.mem_nhdsWithin _ (hmidΩ θ hθ') hC)).and
        (htend.eventually (mem_nhdsWithin_of_mem_nhds
          (h.isClosed_boundary.isOpen_compl.mem_nhds hC)))
    obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨d, hd, fun s hs => hds (by simpa using hs)⟩
  -- margins
  set m := min ηa ηb' / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hηa.1 hηb0)
  obtain ⟨δ₁, hδ₁, hclose⟩ : ∃ δ > (0 : ℝ), ∀ s, |s| < δ →
      |s| < δa ∧ |s| < δb ∧ |s| < δm ∧ |ga s - a| < m ∧ |gb s - b| < m := by
    have hca := (hga 0 (by simpa using hδa)).2.1.continuousAt
    have hcb := (hgb 0 (by simpa using hδb)).2.1.continuousAt
    obtain ⟨d₁, hd₁, hds₁⟩ := Metric.continuousAt_iff.1 hca m hm0
    obtain ⟨d₂, hd₂, hds₂⟩ := Metric.continuousAt_iff.1 hcb m hm0
    refine ⟨min (min δa δb) (min δm (min d₁ d₂)),
      lt_min (lt_min hδa hδb) (lt_min hδm (lt_min hd₁ hd₂)), fun s hs => ?_⟩
    simp only [lt_min_iff] at hs
    refine ⟨hs.1.1, hs.1.2, hs.2.1, ?_, ?_⟩
    · simpa [Real.dist_eq, hga0] using hds₁ (by simpa using hs.2.2.1)
    · simpa [Real.dist_eq, hgb0] using hds₂ (by simpa using hs.2.2.2)
  have hband : ∀ s, |s| < δ₁ → ga s < gb s ∧ gb s - ga s ≤ 4 * π ∧ ∀ θ ∈ Icc (a - ηa) (b + ηb'),
      (E (s + θ * Complex.I) ∈ Ω ↔ θ ∈ Icc (ga s) (gb s)) ∧
      (E (s + θ * Complex.I) ∈ C ↔ θ = ga s ∨ θ = gb s) := fun s hs => by
    obtain ⟨hsa', hsb', hsm, h1, h2⟩ := hclose s hs
    rw [abs_lt] at h1 h2
    have hma : m ≤ ηa / 2 := by rw [hm]; linarith [min_le_left ηa ηb']
    have hmb : m ≤ ηb' / 2 := by rw [hm]; linarith [min_le_right ηa ηb']
    have hb2 : ηb' ≤ (b - a) / 2 := (min_le_left _ _).trans hηb.2
    refine ⟨by linarith, by linarith [pi_pos], fun θ hθ => ?_⟩
    rcases le_or_gt θ (a + ηa) with hle | hgt
    · have hθa' : |θ - a| ≤ ηa := abs_le.2 ⟨by linarith [hθ.1], by linarith⟩
      rw [hsidea s hsa' θ hθa', (hga s hsa').2.2 θ hθa']
      exact ⟨⟨fun hg => ⟨hg, by linarith⟩, And.left⟩,
        Or.inl, fun hor => hor.resolve_right fun he => by linarith⟩
    rcases le_or_gt (b - ηb') θ with hge | hlt
    · have hθb' : |θ - b| ≤ ηb := abs_le.2 ⟨by linarith [min_le_left ηb ((2 * π - (b - a)) / 4)],
        by linarith [hθ.2, min_le_left ηb ((2 * π - (b - a)) / 4)]⟩
      rw [hsideb s hsb' θ hθb', (hgb s hsb').2.2 θ hθb']
      exact ⟨⟨fun hg => ⟨by linarith, hg⟩, And.right⟩,
        Or.inr, fun hor => hor.resolve_left fun he => by linarith⟩
    · obtain ⟨h3, h4⟩ := hmidU s hsm θ ⟨hgt.le, hlt.le⟩
      exact ⟨iff_of_true h3 ⟨by linarith, by linarith⟩,
        iff_of_false h4 (by rintro (rfl | rfl) <;> linarith)⟩
  refine ⟨δ₁, hδ₁, a - ηa, b + ηb', m, ga, gb, hm0, ?_, fun s hs => ?_⟩
  · linarith [hηa.2.trans (min_le_right _ _), min_le_right ηb ((2 * π - (b - a)) / 4)]
  · obtain ⟨hsa', hsb', -, h1, h2⟩ := hclose s hs
    obtain ⟨hlt, -, hiff⟩ := hband s hs
    rw [abs_lt] at h1 h2
    exact ⟨(hga s hsa').2.1, (hgb s hsb').2.1,
      by linarith [min_le_left ηa ηb'], hlt, by linarith [min_le_right ηa ηb'], hiff⟩

/-- An arc of a transverse circle in the region between neighbouring meeting points is a chord
with a strip round it, whose left side lies inside the circle. -/
theorem exists_chord (hS : IsSmoothSurface S) (hr : 0 < r) (ht : IsTransversal C φ₁ r)
    (hne : (C ∩ φ₁ '' sphere 0 r).Nonempty) :
    ∃ σ : SurfacePatch S, IsChordPatch Ω C σ ∧
      (∀ z, σ z ∈ φ₁ '' sphere 0 r ↔ z.re = 0) ∧
      (∀ z, z.re < 0 → σ z ∈ φ₁ '' ball 0 r) ∧
      ∀ z, 0 < z.re → σ z ∉ φ₁ '' closedBall 0 r := by
  obtain ⟨δ, hδ, A, B, m, ga, gb, hm, hwid, hg⟩ := h.exists_band hr ht hne
  obtain ⟨Φ, hΦemb, hΦ⟩ := exists_bandEmbedding hδ hm fun s hs =>
    ⟨(hg s hs).1, (hg s hs).2.1, (hg s hs).2.2.1, (hg s hs).2.2.2.1, (hg s hs).2.2.2.2.1⟩
  set E := polarPatch φ₁ r with hE
  have hinjE : Injective (E ∘ Φ) := fun z w hzw => by
    have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (φ₁.injective hzw)
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero] at him
    have hz := (hΦ z).2.1
    have hw := (hΦ w).2.1
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [pi_pos, hz.1, hz.2, hw.1, hw.2]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
        nlinarith [pi_pos, hz.1, hz.2, hw.1, hw.2]
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
    exact hΦemb.injective hn
  set σ := SurfacePatch.ofImmersion hS (E ∘ Φ) (contDiff_polarPatch.comp hΦemb.contDiff) hinjE
    (fun z => by
      rw [fderiv_comp z (contDiff_polarPatch.differentiable (by simp) _)
        (hΦemb.contDiff.differentiable (by simp) _)]
      exact (injective_fderiv_polarPatch hr _).comp (hΦemb.injective_fderiv z))
    fun z => φ₁.mem _
  have hΩ : ∀ z, (σ z ∈ Ω ↔ z.im ∈ Icc (0 : ℝ) 1) ∧ (σ z ∈ C ↔ z.im = 0 ∨ z.im = 1) := fun z => by
    obtain ⟨hs, hI, -, -, -, h1, h2, h3, h4⟩ := hΦ z
    obtain ⟨-, -, -, -, -, hiff⟩ := hg _ hs
    obtain ⟨h5, h6⟩ := hiff _ (Ioo_subset_Icc_self hI)
    rw [Complex.re_add_im] at h5 h6
    exact ⟨h5.trans (and_congr h1 h2), h6.trans (or_congr h3 h4)⟩
  have hσim : ∀ (z : ℂ) (T : Set ℂ), σ z ∈ φ₁ '' T ↔ (r : ℂ) * Complex.exp (Φ z) ∈ T :=
    fun z T => φ₁.injective.mem_set_image
  refine ⟨σ, ⟨fun z => (hΩ z).1, fun z => (hΩ z).2⟩, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hσim, mem_sphere_zero_iff_norm, norm_polarCoord hr, mul_eq_left₀ hr.ne',
      Real.exp_eq_one_iff, (hΦ z).2.2.1]
  · rw [hσim, mem_ball_zero_iff, norm_polarCoord hr]
    exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.2 ((hΦ z).2.2.2.1.2 hz))
  · rw [hσim, mem_closedBall_zero_iff, norm_polarCoord hr, not_le]
    exact lt_mul_of_one_lt_right hr (Real.one_lt_exp_iff.2 ((hΦ z).2.2.2.2.1.2 hz))

end IsRegion

end Canon
