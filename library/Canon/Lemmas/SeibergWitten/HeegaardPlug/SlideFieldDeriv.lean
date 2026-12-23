/-
Covariant derivatives of the fields of a slide along the moving line.
-/
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideNeck
import Canon.Lemmas.SeibergWitten.VortexSurface.CoordinateDeriv

/-!
# Derivatives of the fields of a slide

A slide moves a line in the neck of a handle. Along this line the covariant derivatives of its
fields are bounded in the scale of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.Slide.IsFlat.exists_norm_fieldDeriv_le`
-/

open Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ} {E : Slide}

/-- The metric of a slide. -/
private def slideSq (E : Slide) (q X : ℂ × ℝ) : ℝ :=
  ((X.1.re + E.shear (q.1.re, q.2) * X.2) / E.width (q.1.re, q.2)) ^ 2 + X.1.im ^ 2 + X.2 ^ 2

/-- The fields of a slide are smooth in all variables. -/
private theorem Slide.IsFlat.contDiff_vector (hE : E.IsFlat w d) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => E.vector p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => E.slope p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ E.curve p (0, 1) :=
      (hE.contDiff_curve.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    refine (funext fun p => ?_ : (fun p : ℝ × ℝ => E.slope p.1 p.2) = _) ▸ h1
    exact ((hE.contDiff_curve.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  let ρ (p : ℝ × ℝ × ℝ) : ℝ := E.density p.1 p.2.1 p.2.2
  have h2 (p : ℝ × ℝ × ℝ) : (E.slope p.1 p.2.2 + E.shear p.2) ^ 2 + E.width p.2 ^ 2 ≠ 0 := by
    have := (abs_le.1 (hE.abs_width_sub_le p.2.1 p.2.2)).1
    have h3 : 0 < E.width p.2 := by linarith
    positivity
  have h3 : ContDiff ℝ ∞ ρ := by
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => E.slope p.1 p.2.2 :=
      h1.comp (contDiff_fst.prodMk contDiff_snd.snd)
    exact ((((h4.add (hE.contDiff_shear.comp contDiff_snd)).pow 2).add
      ((hE.contDiff_width.comp contDiff_snd).pow 2)).sqrt h2).inv fun p =>
        (Real.sqrt_pos.2 ((by positivity : (0 : ℝ) ≤ _).lt_of_ne' (h2 p))).ne'
  have h4 (s x t : ℝ) : HasFDerivAt ρ (fderiv ℝ ρ (s, x, t)) (s, x, t) :=
    (h3.differentiable (by simp) _).hasFDerivAt
  have h5 (s x t : ℝ) : deriv (fun t => E.density s x t) t = fderiv ℝ ρ (s, x, t) (0, 0, 1) := by
    have h := (h4 s x t).comp_hasDerivAt t ((hasDerivAt_const t s).prodMk
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
    exact h.deriv
  have h6 (s x t : ℝ) : deriv (fun x => E.density s x t) x = fderiv ℝ ρ (s, x, t) (0, 1, 0) := by
    have h := (h4 s x t).comp_hasDerivAt x ((hasDerivAt_const x s).prodMk
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)))
    exact h.deriv
  have h7 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => (p.1, p.2.1.re, p.2.2) :=
    contDiff_fst.prodMk ((Complex.reCLM.contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  have h8 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => E.slope p.1 p.2.2 :=
    h1.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have h9 (v : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ =>
      fderiv ℝ ρ (p.1, p.2.1.re, p.2.2) v :=
    ((h3.fderiv_right (m := ∞) le_rfl).comp h7).clm_apply contDiff_const
  have h10 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => -(p.2.1.im *
      (fderiv ℝ ρ (p.1, p.2.1.re, p.2.2) (0, 0, 1) +
        E.slope p.1 p.2.2 * fderiv ℝ ρ (p.1, p.2.1.re, p.2.2) (0, 1, 0))) :=
    ((Complex.imCLM.contDiff.comp contDiff_snd.fst).mul ((h9 _).add (h8.mul (h9 _)))).neg
  have h11 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => E.slope p.1 p.2.2 * ρ (p.1, p.2.1.re, p.2.2) :=
    h8.mul (h3.comp h7)
  refine ContDiff.smul (hE.contDiff_width.comp ((Complex.reCLM.contDiff.comp
    contDiff_snd.fst).prodMk contDiff_snd.snd)) (ContDiff.prodMk ?_ (h3.comp h7))
  convert (Complex.ofRealCLM.contDiff.comp h11).add
    ((Complex.ofRealCLM.contDiff.comp h10).mul (contDiff_const (c := Complex.I))) using 2 with p
  exact Complex.ext (by simp [ρ]) (by simp [h5, h6])

/-- The derivatives of the metric and of the field along the line. -/
private theorem Slide.IsFlat.exists_slideSq_le (hE : E.IsFlat w d) : ∃ C : ℝ,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, let p : ℂ × ℝ := (E.curve (s, t), t)
      slideSq E p (E.vector s p) = 1 ∧
      (∀ X W, |fderiv ℝ (fun q => slideSq E q W) p X| ≤ C * √(slideSq E p X) * slideSq E p W) ∧
      ∀ X, √(slideSq E p (fderiv ℝ (E.vector s) p X)) ≤ C * √(slideSq E p X) := by
  have hV := hE.contDiff_vector
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (E.curve q, q.2) := hE.contDiff_curve.prodMk contDiff_snd
  have h2 : Continuous fun q : ℝ × ℝ => (q.1, (E.curve q : ℂ), q.2) :=
    continuous_fst.prodMk ((Complex.continuous_ofReal.comp hE.contDiff_curve.continuous).prodMk
      continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := 0) (b := d))
    |>.exists_bound_of_continuousOn (f := fun q : ℝ × ℝ => (E.shear (E.curve q, q.2),
      fderiv ℝ E.shear (E.curve q, q.2), fderiv ℝ E.width (E.curve q, q.2),
      fderiv ℝ (fun p : ℝ × ℂ × ℝ => E.vector p.1 p.2) (q.1, (E.curve q : ℂ), q.2)))
      ((hE.contDiff_shear.continuous.comp h1.continuous).prodMk
        (((hE.contDiff_shear.continuous_fderiv (by simp)).comp h1.continuous).prodMk
          (((hE.contDiff_width.continuous_fderiv (by simp)).comp h1.continuous).prodMk
            ((hV.continuous_fderiv (by simp)).comp h2)))).continuousOn
  refine ⟨(5 * C + (4 + 2 * C) * C) * (3 + C), fun s hs t ht => ?_⟩
  obtain ⟨hb, hDb, hDk, hDV⟩ : |E.shear (E.curve (s, t), t)| ≤ C ∧
      ‖fderiv ℝ E.shear (E.curve (s, t), t)‖ ≤ C ∧ ‖fderiv ℝ E.width (E.curve (s, t), t)‖ ≤ C ∧
      ‖fderiv ℝ (fun p : ℝ × ℂ × ℝ => E.vector p.1 p.2) (s, (E.curve (s, t) : ℂ), t)‖ ≤ C := by
    have h3 := hC (s, t) ⟨hs, ht⟩
    exact ⟨(norm_fst_le _).trans h3, (norm_fst_le _).trans ((norm_snd_le _).trans h3),
      (norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans h3)),
      (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans h3))⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hb
  have hk := abs_le.1 (hE.abs_width_sub_le (E.curve (s, t)) t)
  have hk0 : 0 < E.width (E.curve (s, t), t) := by linarith
  have h3 (X : ℂ × ℝ) : let G := slideSq E (E.curve (s, t), t) X
      |(X.1.re + E.shear (E.curve (s, t), t) * X.2) / E.width (E.curve (s, t), t)| ≤ √G ∧
        |X.1.im| ≤ √G ∧ |X.2| ≤ √G := by
    simp only [slideSq, Complex.ofReal_re]
    exact ⟨Real.abs_le_sqrt (by nlinarith), Real.abs_le_sqrt (by nlinarith),
      Real.abs_le_sqrt (by nlinarith)⟩
  have h4 (X : ℂ × ℝ) : ‖X‖ ≤ (3 + C) * √(slideSq E (E.curve (s, t), t) X) := by
    obtain ⟨h6, h7, h8⟩ := h3 X
    have h9 := Real.sqrt_nonneg (slideSq E (E.curve (s, t), t) X)
    have h10 : |X.1.re| ≤ 9 / 8 * √(slideSq E (E.curve (s, t), t) X) +
        C * √(slideSq E (E.curve (s, t), t) X) := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hk0.ne'), abs_of_pos hk0] at h6
      have h11 : |X.1.re| ≤ |X.1.re + E.shear (E.curve (s, t), t) * X.2| +
          |E.shear (E.curve (s, t), t)| * |X.2| := by
        rw [← abs_mul]
        calc |X.1.re| = |X.1.re + E.shear (E.curve (s, t), t) * X.2 -
              E.shear (E.curve (s, t), t) * X.2| := by ring_nf
          _ ≤ _ := abs_sub _ _
      have h12 := mul_le_mul hb h8 (abs_nonneg _) hC0
      nlinarith
    refine norm_prod_le_iff.2 ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, ?_⟩
    · linarith
    · rw [Real.norm_eq_abs]
      nlinarith
  have h5 (X : ℂ × ℝ) : √(slideSq E (E.curve (s, t), t) X) ≤ (4 + 2 * C) * ‖X‖ := by
    have h6 := (Complex.abs_re_le_norm X.1).trans (norm_fst_le X)
    have h7 := (Complex.abs_im_le_norm X.1).trans (norm_fst_le X)
    have h8 : |X.2| ≤ ‖X‖ := norm_snd_le X
    have h9 : |(X.1.re + E.shear (E.curve (s, t), t) * X.2) / E.width (E.curve (s, t), t)| ≤
        (2 + 2 * C) * ‖X‖ := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hk0.ne'), abs_of_pos hk0]
      have h10 := abs_add_le X.1.re (E.shear (E.curve (s, t), t) * X.2)
      rw [abs_mul] at h10
      have h11 := mul_le_mul hb h8 (abs_nonneg _) hC0
      have h12 : 0 ≤ (1 + C) * ‖X‖ := by positivity
      nlinarith
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [slideSq, Complex.ofReal_re]
    have h13 := pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add h9 h7) h8) 2
    rw [← sq_abs (_ / _), ← sq_abs X.1.im, ← sq_abs X.2]
    refine le_trans ?_ (h13.trans_eq (by ring))
    nlinarith [mul_nonneg (abs_nonneg ((X.1.re + E.shear (E.curve (s, t), t) * X.2) /
      E.width (E.curve (s, t), t))) (abs_nonneg X.1.im), mul_nonneg (abs_nonneg ((X.1.re +
        E.shear (E.curve (s, t), t) * X.2) / E.width (E.curve (s, t), t))) (abs_nonneg X.2),
      mul_nonneg (abs_nonneg X.1.im) (abs_nonneg X.2)]
  refine ⟨?_, fun X W => ?_, fun X => ?_⟩
  · have h6 : E.density s (E.curve (s, t)) t ^ 2 * ((E.slope s t +
        E.shear (E.curve (s, t), t)) ^ 2 + E.width (E.curve (s, t), t) ^ 2) = 1 := by
      rw [Slide.density, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    simp only [slideSq, Slide.vector, Prod.smul_fst, Prod.smul_snd, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, zero_mul, neg_zero,
      mul_zero]
    rw [← h6]
    field_simp
    ring
  · let L : ℂ × ℝ →L[ℝ] ℝ × ℝ :=
      (Complex.reCLM.comp (.fst ℝ ℂ ℝ)).prod (.snd ℝ ℂ ℝ)
    have hL (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : HasFDerivAt (fun q : ℂ × ℝ => f (q.1.re, q.2))
        ((fderiv ℝ f (E.curve (s, t), t)).comp L) ((E.curve (s, t) : ℂ), t) :=
      HasFDerivAt.comp (f := L) ((E.curve (s, t) : ℂ), t)
        (hf.differentiable (by simp) _).hasFDerivAt L.hasFDerivAt
    have h6 := ((hL _ hE.contDiff_shear).mul_const W.2).const_add W.1.re |>.fun_mul
      (HasDerivAt.comp_hasFDerivAt (f := fun q : ℂ × ℝ => E.width (q.1.re, q.2))
        ((E.curve (s, t) : ℂ), t) (hasDerivAt_inv hk0.ne') (hL _ hE.contDiff_width))
    have h7 := (h6.fun_mul h6).add_const (W.1.im ^ 2 + W.2 ^ 2)
    have h8 : (fun q => slideSq E q W) = fun q => (W.1.re + E.shear (q.1.re, q.2) * W.2) *
        (Inv.inv ∘ fun q : ℂ × ℝ => E.width (q.1.re, q.2)) q *
          ((W.1.re + E.shear (q.1.re, q.2) * W.2) *
            (Inv.inv ∘ fun q : ℂ × ℝ => E.width (q.1.re, q.2)) q) + (W.1.im ^ 2 + W.2 ^ 2) := by
      funext q
      simp [slideSq, div_eq_mul_inv, add_assoc, sq]
    rw [h8, h7.fderiv]
    obtain ⟨h9, -, h10⟩ := h3 W
    have h11 : ‖L X‖ ≤ ‖X‖ := norm_prod_le_iff.2
      ⟨(Complex.abs_re_le_norm _).trans (norm_fst_le X), norm_snd_le X⟩
    have h12 := ((fderiv ℝ E.shear (E.curve (s, t), t)).le_opNorm (L X)).trans
      (mul_le_mul hDb h11 (norm_nonneg _) hC0)
    have h13 := ((fderiv ℝ E.width (E.curve (s, t), t)).le_opNorm (L X)).trans
      (mul_le_mul hDk h11 (norm_nonneg _) hC0)
    obtain ⟨a, ha⟩ : ∃ a, a = (W.1.re + E.shear (E.curve (s, t), t) * W.2) /
      E.width (E.curve (s, t), t) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = √(slideSq E (E.curve (s, t), t) W) := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
    have hS2 : slideSq E (E.curve (s, t), t) W = S ^ 2 := by
      rw [hS, Real.sq_sqrt]
      simp only [slideSq]
      positivity
    rw [← ha, ← hS] at h9
    rw [← hS] at h10
    have h14 : |W.2 * fderiv ℝ E.shear (E.curve (s, t), t) (L X) -
        a * fderiv ℝ E.width (E.curve (s, t), t) (L X)| ≤ 2 * (S * (C * ‖X‖)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add (mul_le_mul h10 h12 (abs_nonneg _) hS0)
        (mul_le_mul h9 h13 (abs_nonneg _) hS0)
    have h15 : |(E.width (E.curve (s, t), t))⁻¹| ≤ 8 / 7 := by
      rw [abs_of_pos (inv_pos.2 hk0), inv_le_comm₀ hk0 (by norm_num)]
      linarith
    have h16 := mul_le_mul h9 (mul_le_mul h15 h14 (abs_nonneg _) (by norm_num)) (by positivity) hS0
    rw [← abs_mul, ← abs_mul] at h16
    have h17 := mul_le_mul_of_nonneg_left (h4 X) (by positivity : 0 ≤ 5 * C * S ^ 2)
    rw [hS2]
    have h18 : 0 ≤ (4 + 2 * C) * C * (3 + C) * √(slideSq E (E.curve (s, t), t) X) * S ^ 2 := by
      positivity
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h16 zero_le_two).trans ?_)
    · rw [← abs_two, ← abs_mul, ha]
      congr 1
      simp
      field_simp
      ring
    · have h19 : 0 ≤ C * ‖X‖ * S ^ 2 := by positivity
      linarith
  · have h6 : fderiv ℝ (E.vector s) (E.curve (s, t), t) X =
        fderiv ℝ (fun p : ℝ × ℂ × ℝ => E.vector p.1 p.2) (s, (E.curve (s, t) : ℂ), t) (0, X) := by
      have h7 := (hV.differentiable (by simp) (s, (E.curve (s, t) : ℂ), t)).hasFDerivAt.comp
        ((E.curve (s, t) : ℂ), t) ((hasFDerivAt_const s _).prodMk (hasFDerivAt_id _))
      exact congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A X) h7.fderiv
    rw [h6]
    have h7 := (fderiv ℝ (fun p : ℝ × ℂ × ℝ => E.vector p.1 p.2)
      (s, (E.curve (s, t) : ℂ), t)).le_opNorm (0, X)
    rw [show ‖((0 : ℝ), X)‖ = ‖X‖ by simp [Prod.norm_def]] at h7
    have h8 := h7.trans (mul_le_mul hDV (h4 X) (norm_nonneg _) hC0)
    refine (h5 _).trans ((mul_le_mul_of_nonneg_left h8 (by positivity)).trans ?_)
    have h9 : 0 ≤ 5 * C * ((3 + C) * √(slideSq E (E.curve (s, t), t) X)) := by positivity
    linarith

section Fields

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- The fields of a slide along the moving line. -/
private theorem AlignedField.IsSlide.norm_fieldDeriv_le {C : ℝ} (h : N.IsSlide j E Θ K) (hw : 0 ≤ w)
    (hμ : 0 < μ)
    (hB : H.radius d + 1 ≤ B) {s t : ℝ} (ht : t ∈ Ioo 0 d)
    (hC0 : slideSq E (E.curve (s, t), t) (E.vector s (E.curve (s, t), t)) = 1)
    (hC : ∀ X W, |fderiv ℝ (fun q => slideSq E q W) (E.curve (s, t), t) X| ≤
      C * √(slideSq E (E.curve (s, t), t) X) * slideSq E (E.curve (s, t), t) W)
    (hC' : ∀ X, √(slideSq E (E.curve (s, t), t) (fderiv ℝ (E.vector s) (E.curve (s, t), t) X)) ≤
      C * √(slideSq E (E.curve (s, t), t) X)) (i : Fin 3) :
    ‖imQ (fieldDeriv (K 0).isFrame (K s).field (N.neck j (E.curve (s, t), t)) i)‖ ≤
      5 / 2 * C / μ := by
  obtain ⟨r, hr, hmetric, hslide⟩ := h.exists_pos
  set p : ℂ × ℝ := (E.curve (s, t), t) with hp
  have hp1 : |p.1.im| ≤ 1 := by simp [hp]
  have hpB : neckPoint w H.radius p ∈ ball 0 B := by
    have h1 := H.norm_neckPoint_le hw (s₀ := d) ⟨ht.1.le, ht.2.le⟩ (K := 0) (z := p.1)
      (by simp [hp])
    rw [mul_zero, zero_div, add_zero] at h1
    exact mem_ball_zero_iff.2 (h1.trans_lt (by linarith))
  have hn : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.neck j) p :=
    N.contMDiffAt_neck j ⟨ht.1, ht.2.le⟩ hp1 hpB
  have hn' : (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) p).IsInvertible := by
    have h2 : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) p) := fun v =>
      N.exists_mfderiv_neck_eq j hμ (q := p) ⟨ht.1, ht.2.le⟩ hp1 hpB v
    have h3 : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    exact isInvertible_mfderiv_of_bijective
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).2 h2, h2⟩
  have hev : ∀ᶠ q in 𝓝 p, q.2 ∈ Ioo 0 d ∧ |q.1.im| < r ∧ |q.1.re - E.curve (s, q.2)| < r := by
    have h1 : Continuous fun q : ℂ × ℝ => |q.1.re - E.curve (s, q.2)| :=
      ((Complex.continuous_re.comp continuous_fst).sub (h.isFlat.contDiff_curve.continuous.comp
        (continuous_const.prodMk continuous_snd))).abs
    have h2 : Continuous fun q : ℂ × ℝ => |q.1.im| := by fun_prop
    exact (continuous_snd.continuousAt.eventually_mem (Ioo_mem_nhds ht.1 ht.2)).and
      ((h2.continuousAt.eventually_lt_const (by simpa [hp])).and
        (h1.continuousAt.eventually_lt_const (by simpa [hp])))
  have hV : Differentiable ℝ (E.vector s) :=
    (h.isFlat.contDiff_vector.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hσ : zeroSign j ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hsq (X : ℂ × ℝ) (l : ℝ) : slideSq E p (l • X) = l ^ 2 * slideSq E p X := by
    simp only [slideSq, Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hsq' (X : ℂ × ℝ) : √(μ ^ 2 * slideSq E p X) = μ * √(slideSq E p X) := by
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have h1 := VortexSurface.norm_fieldDeriv_le (he := (K 0).isFrame) (v := (K s).field)
    (V := fun q => (zeroSign j / μ) • E.vector s q) (G := fun q X => μ ^ 2 * slideSq E q X)
    (C := C / μ) (C' := C / μ) hn hn' ?_ ?_ ?_ ?_ ?_ ?_ i
  · refine h1.trans (le_of_eq ?_)
    rw [hsq, hC0, div_pow, hσ, one_div, mul_one, mul_inv_cancel₀ (by positivity), Real.sqrt_one]
    ring
  · exact (K s).contMDiff.mdifferentiableAt (by simp)
  · exact (hV p).fun_const_smul _
  · filter_upwards [hev] with q hq
    refine (map_smul (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q) _ _).trans
      (((hslide s q.1 q.2 hq.1 hq.2.1).2 hq.2.2).symm.trans ?_)
    simp only [ExactField.vector, h.frame_eq s]
  · filter_upwards [hev] with q hq X
    have h2 := (K 0).vector_coord (N.neck j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q X)
    have h3 (k : Fin 3) : (K 0).isFrame.coeff k (N.neck j q)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q X) =
          (K 0).coord (N.neck j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) q X) k :=
      (congrArg _ h2.symm).trans ((K 0).isFrame.coeff_sum_smul (mem_univ _) _ k)
    exact (congrArg (fun a => a ⬝ᵥ a) (funext h3)).trans
      ((hmetric q.1 q.2 hq.1 hq.2.1 X _ h2.symm).trans (by simp only [slideSq, add_assoc]))
  · intro X W
    have h2 : fderiv ℝ (fun q => μ ^ 2 * slideSq E q W) p X =
        μ ^ 2 * fderiv ℝ (fun q => slideSq E q W) p X := by
      let _ := invertibleOfNonzero (pow_ne_zero 2 hμ.ne')
      exact congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A X)
        (fderiv_const_smul_of_invertible (f := fun q => slideSq E q W) (μ ^ 2))
    rw [h2, hsq', abs_mul, abs_of_nonneg (sq_nonneg μ)]
    refine (mul_le_mul_of_nonneg_left (hC X W) (sq_nonneg μ)).trans_eq ?_
    field_simp
  · intro X
    have h2 : fderiv ℝ (fun q => (zeroSign j / μ) • E.vector s q) p X =
        (zeroSign j / μ) • fderiv ℝ (E.vector s) p X := by
      rw [fderiv_fun_const_smul (hV p), smul_apply]
    rw [h2, hsq, hsq', div_pow, hσ, ← mul_assoc, mul_one_div, div_self (by positivity), one_mul]
    refine (hC' X).trans_eq ?_
    field_simp

end Fields

/-- **The fields of a slide** along the moving line: their covariant derivatives are bounded in the
scale of the handles, by a constant that belongs to the slide. -/
theorem Slide.IsFlat.exists_norm_fieldDeriv_le (hE : E.IsFlat w d) (hw : 0 ≤ w) : ∃ C : ℝ,
    ∀ {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
      {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
      {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {j : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o},
      N.IsSlide j E Θ K → 0 < μ → H.radius d + 1 ≤ B → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 d, ∀ i,
        ‖imQ (fieldDeriv (K 0).isFrame (K s).field (N.neck j (E.curve (s, t), t)) i)‖ ≤ C / μ := by
  obtain ⟨C, hC⟩ := hE.exists_slideSq_le
  refine ⟨5 / 2 * C, fun h hμ hB s hs t ht i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC s hs t (Ioo_subset_Icc_self ht)
  exact h.norm_fieldDeriv_le hw hμ hB ht h1 h2 h3 i

end SeibergWitten.HeegaardPlug
