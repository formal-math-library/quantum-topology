/-
An auxiliary knot in a box that links one strand and the crossing circle.
-/
import Canon.Lemmas.Kirby.CrossingCircle.Linking
import Canon.Lemmas.Knot.LinkUnion

/-!
# An auxiliary knot in a box

In a box the ellipse `(l sin t, 4 - l (2 + 2 cos t) + l sin t i)`, shrunk from `l = 1` to the
point `(0, 4)`, passes once over the strand `z = 1`, at `l = 3 / 4`, once over the crossing
circle, at `l = 1 / 4`, and never over `z = -1`.  So at `l = 1` it is a knot in the complement of
the link and the circle that links the circle once, the component through `z = 1` once and every
other component zero times; in all it links the link once.

## Main results

* `Kirby.CrossingCircle.IsBox.exists_auxiliary`: the link with the knot and the circle.
-/

open Set Function GaussLinking
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The ellipse of size `l`. -/
private def auxPoint (l t : ℝ) : ℝ × ℂ :=
  (l * Real.sin t,
    ((4 - l * (2 + 2 * Real.cos t) : ℝ) : ℂ) + ((l * Real.sin t : ℝ) : ℂ) * Complex.I)

private theorem auxPoint_re (l t : ℝ) : (auxPoint l t).2.re = 4 - l * (2 + 2 * Real.cos t) := by
  simp only [auxPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

private theorem auxPoint_im (l t : ℝ) : (auxPoint l t).2.im = l * Real.sin t := by
  simp only [auxPoint, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

private theorem auxPoint_re_mem {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (t : ℝ) :
    (auxPoint l t).2.re ∈ Icc (0 : ℝ) 4 := by
  have hc := abs_le.1 (Real.abs_cos_le_one t)
  rw [auxPoint_re]
  constructor <;> nlinarith

private theorem auxPoint_mem_window {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (t : ℝ) :
    auxPoint l t ∈ window := by
  have hs : |l * Real.sin t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_one₀ h1 (abs_nonneg _) (Real.abs_sin_le_one t)
  refine ⟨hs.trans_lt one_lt_two, ?_⟩
  obtain ⟨hr0, hr1⟩ := auxPoint_re_mem h0 h1 t
  have him := auxPoint_im l t
  rw [Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply, him]
  nlinarith [abs_le.1 hs]

/-- Where the ellipse meets the line `z = 1`. -/
private theorem eq_of_auxPoint_one {l t : ℝ} (h : (auxPoint l t).2 = 1) :
    l = 3 / 4 ∧ ∃ m : ℤ, t = m * (2 * Real.pi) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [auxPoint_re, Complex.one_re] at hre
  rw [auxPoint_im, Complex.one_im] at him
  have hl : l ≠ 0 := fun e => by rw [e] at hre; norm_num at hre
  have hsin : Real.sin t = 0 := (mul_eq_zero.1 him).resolve_left hl
  have hcs := Real.sin_sq_add_cos_sq t
  rw [hsin] at hcs
  rcases mul_eq_zero.1 (by linear_combination hcs :
    (Real.cos t - 1) * (Real.cos t + 1) = 0) with hc | hc
  · have hc1 : Real.cos t = 1 := by linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff t).1 hc1
    rw [hc1] at hre
    exact ⟨by linarith, m, hm.symm⟩
  · rw [show Real.cos t = -1 by linarith] at hre
    norm_num at hre

/-- Where the ellipse meets the crossing circle. -/
private theorem eq_of_auxPoint_circle {l t s : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (h : auxPoint l t = (0, 3 * Complex.exp (s * Complex.I))) :
    l = 1 / 4 ∧ (∃ m : ℤ, t = m * (2 * Real.pi)) ∧ ∃ m : ℤ, s = m * (2 * Real.pi) := by
  have hu : l * Real.sin t = 0 := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  obtain ⟨hr0, -⟩ := auxPoint_re_mem h0 h1 t
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  rw [auxPoint_re] at hr0 hre
  rw [auxPoint_im, hu] at him
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  have hs1 : Real.cos s = 1 := by
    have hcs := Real.sin_sq_add_cos_sq s
    rw [him] at hcs
    rcases mul_eq_zero.1 (by linear_combination hcs :
      (Real.cos s - 1) * (Real.cos s + 1) = 0) with hc | hc
    · linarith
    · rw [show Real.cos s = -1 by linarith] at hre
      linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff s).1 hs1
  rw [hs1] at hre
  have hl : l ≠ 0 := fun e => by rw [e] at hre; norm_num at hre
  have hcs := Real.sin_sq_add_cos_sq t
  rw [(mul_eq_zero.1 hu).resolve_left hl] at hcs
  rcases mul_eq_zero.1 (by linear_combination hcs :
    (Real.cos t - 1) * (Real.cos t + 1) = 0) with hc | hc
  · have hc1 : Real.cos t = 1 := by linarith
    obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff t).1 hc1
    rw [hc1] at hre
    exact ⟨by linarith, ⟨q, hq.symm⟩, m, hm.symm⟩
  · rw [show Real.cos t = -1 by linarith] at hre
    norm_num at hre

/-- The sizes while the ellipse passes over `z = 1`, resp. over the circle. -/
private def size (c v : ℝ) : ℝ := (c + Real.sin v) / 4

private theorem size_mem {c : ℝ} (hc : c = 3 ∨ c = 1) (v : ℝ) :
    0 ≤ size c v ∧ size c v ≤ 1 := by
  have := abs_le.1 (Real.abs_sin_le_one v)
  rcases hc with rfl | rfl <;> constructor <;> simp only [size] <;> linarith

private theorem eq_zero_of_size_eq {c v : ℝ} (hv : v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h : size c v = c / 4) : v = 0 := by
  have hs : Real.sin v = 0 := by rw [size] at h; linarith
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos, hv.1])
    (by linarith [Real.pi_pos, hv.2])).1 hs

variable {n : ℕ} {L : Knot.Link (𝓡 3) E n} {a b : Fin n} {Φ : ℝ × ℂ → E}

/-- The ellipses in coordinates, of size `size c v`. -/
private def auxFamily (Φ : ℝ × ℂ → E) (c v t : ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (Φ (auxPoint (size c v) t))

/-- The Gauss linking integral of a curve with the ellipse of size `l`. -/
private def auxIntegral (Φ : ℝ × ℂ → E) (A : ℝ → ℝ × ℝ × ℝ) (l : ℝ) : ℝ :=
  gaussLinking (2 * Real.pi) A fun t => Knot.coords3 (Φ (auxPoint l t))

private theorem size_pi_div_two (c : ℝ) : size c (Real.pi / 2) = (c + 1) / 4 := by
  rw [size, Real.sin_pi_div_two]

private theorem size_neg_pi_div_two (c : ℝ) : size c (-(Real.pi / 2)) = (c - 1) / 4 := by
  rw [size, Real.sin_neg, Real.sin_pi_div_two, ← sub_eq_add_neg]

private theorem gaussLinking_auxFamily (Φ : ℝ × ℂ → E) (A : ℝ → ℝ × ℝ × ℝ) (c v : ℝ) :
    gaussLinking (2 * Real.pi) A (auxFamily Φ c v) = auxIntegral Φ A (size c v) :=
  rfl

namespace IsBox

variable (h : IsBox L a b Φ)
include h

private theorem contDiffOn_auxTwo : ContDiffOn ℝ 2 Φ window :=
  (contMDiffOn_iff_contDiffOn.1 h.contMDiffOn).of_le ENat.LEInfty.out

private theorem contDiff_auxFamily {c : ℝ} (hc : c = 3 ∨ c = 1) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => auxFamily Φ c p.1 p.2) := by
  have hl : ContDiff ℝ 2 fun p : ℝ × ℝ => size c p.1 :=
    (contDiff_const.add (Real.contDiff_sin.comp contDiff_fst)).div_const 4
  have hy : ContDiff ℝ 2 fun p : ℝ × ℝ => size c p.1 * Real.sin p.2 :=
    hl.mul (Real.contDiff_sin.comp contDiff_snd)
  refine Knot.coords3.contDiff.comp (h.contDiffOn_auxTwo.comp_contDiff ?_
    fun p => auxPoint_mem_window (size_mem hc p.1).1 (size_mem hc p.1).2 p.2)
  exact hy.prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (hl.mul
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)))))).add
      ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const))

omit h in
private theorem auxFamily_periodic (c v t : ℝ) :
    auxFamily Φ c v (t + 2 * Real.pi) = auxFamily Φ c v t := by
  simp [auxFamily, auxPoint]

/-- The size passes over a curve that meets the ellipses at one point, transversally. -/
private theorem integral_jump {c : ℝ} (hc : c = 3 ∨ c = 1) {A : ℝ → ℝ × ℝ × ℝ}
    (hA : ContDiff ℝ 2 A) (hper : ∀ s, A (s + 2 * Real.pi) = A s) {s₀ : ℝ} {d : ℝ × ℂ}
    {q : ℝ × ℂ} (hq : auxPoint (c / 4) 0 = q) (hA₀ : A s₀ = Knot.coords3 (Φ q))
    (hd : HasDerivAt A (Knot.coords3 (fderiv ℝ Φ q d)) s₀) (hd0 : d.2.im ≠ d.1)
    (honly : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s t, A s = Knot.coords3 (Φ (auxPoint l t)) →
      l = c / 4 ∧ (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ m : ℤ, t = m * (2 * Real.pi)) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
      auxIntegral Φ A ((c + 1) / 4) - auxIntegral Φ A ((c - 1) / 4) = 4 * Real.pi * τ := by
  have hc4 : 0 < c / 4 ∧ c / 4 ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  have hqw : q ∈ window := hq ▸ auxPoint_mem_window hc4.1.le hc4.2 0
  have hsize : size c 0 = c / 4 := by simp [size]
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ q) q :=
    ((h.contDiffOn_auxTwo.differentiableOn (by norm_num)).differentiableAt
      (isOpen_window.mem_nhds hqw)).hasFDerivAt
  set P := fun v => Knot.coords3 (fderiv ℝ Φ q v)
  have key : ∀ (γ : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (t : ℝ), γ t = q → HasDerivAt γ v t →
      HasDerivAt (fun t => Knot.coords3 (Φ (γ t))) (P v) t := fun γ v t e hγ =>
    Knot.coords3.hasFDerivAt.comp_hasDerivAt t
      (HasFDerivAt.comp_hasDerivAt t (e.symm ▸ hΦ) hγ)
  -- the velocities
  have dB : deriv (auxFamily Φ c 0) 0 = (c / 4) • P (1, 0) + (c / 4) • P (0, Complex.I) := by
    have hs : HasDerivAt (fun t => c / 4 * Real.sin t) (c / 4) 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul (c / 4)
    have hre : HasDerivAt (fun t => 4 - c / 4 * (2 + 2 * Real.cos t)) 0 0 := by
      simpa using
        ((((Real.hasDerivAt_cos 0).const_mul 2).const_add 2).const_mul (c / 4)).const_sub 4
    have hγ : HasDerivAt (auxPoint (c / 4))
        (c / 4, (0 : ℝ) + ((c / 4 : ℝ) : ℂ) * Complex.I) 0 :=
      hs.prodMk (hre.ofReal_comp.add ((hs.ofReal_comp).mul_const Complex.I))
    have := (key _ _ 0 hq hγ).deriv
    rw [show auxFamily Φ c 0 = fun t => Knot.coords3 (Φ (auxPoint (c / 4) t)) by
      funext t; simp [auxFamily, hsize], this]
    rw [show ((c / 4, (0 : ℝ) + ((c / 4 : ℝ) : ℂ) * Complex.I) : ℝ × ℂ) =
      (c / 4) • ((1 : ℝ), (0 : ℂ)) + (c / 4) • ((0 : ℝ), Complex.I) by
        simp [Complex.real_smul]]
    simp only [P, map_add, map_smul]
  have dW : deriv (fun v => auxFamily Φ c v 0) 0 = -P (0, 1) := by
    have hl : HasDerivAt (size c) (1 / 4) 0 :=
      (((Real.hasDerivAt_sin 0).const_add c).div_const 4).congr_deriv (by rw [Real.cos_zero])
    have hγ : HasDerivAt (fun v => ((0 : ℝ), ((4 - size c v * 4 : ℝ) : ℂ)))
        (0, ((-1 : ℝ) : ℂ)) 0 :=
      (hasDerivAt_const _ _).prodMk
        (((hl.mul_const 4).const_sub 4).congr_deriv (by norm_num)).ofReal_comp
    have hq' : ((0 : ℝ), ((4 - size c 0 * 4 : ℝ) : ℂ)) = q := by
      rw [← hq, hsize]; simp [auxPoint]; ring
    rw [show (fun v => auxFamily Φ c v 0) = fun v =>
      Knot.coords3 (Φ ((0 : ℝ), ((4 - size c v * 4 : ℝ) : ℂ))) by
        funext v; simp [auxFamily, auxPoint]; ring_nf,
      (key _ _ 0 hq' hγ).deriv,
      show ((0 : ℝ), ((-1 : ℝ) : ℂ)) = -((0 : ℝ), (1 : ℂ)) by simp]
    simp only [P, map_neg]
  have dd : Knot.coords3 (fderiv ℝ Φ q d) =
      d.1 • P (1, 0) + d.2.re • P (0, 1) + d.2.im • P (0, Complex.I) := by
    have e : d = d.1 • ((1 : ℝ), (0 : ℂ)) + d.2.re • ((0 : ℝ), (1 : ℂ)) +
        d.2.im • ((0 : ℝ), Complex.I) := by
      refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
    conv_lhs => rw [e]
    simp only [P, map_add, map_smul]
  have hne : det3 (P (1, 0)) (P (0, 1)) (P (0, Complex.I)) ≠ 0 := by
    refine Knot.det3_fderiv_ne_zero ?_
    have hb := (h.bijective q hqw).1
    rwa [mfderiv_eq_fderiv] at hb
  have hdet : det3 (deriv A s₀) (deriv (auxFamily Φ c 0) 0)
      (deriv (fun _ : ℝ => A s₀) 0 - deriv (fun v => auxFamily Φ c v 0) 0) =
      c / 4 * (d.2.im - d.1) * det3 (P (1, 0)) (P (0, 1)) (P (0, Complex.I)) := by
    rw [hd.deriv, dd, dB, dW, deriv_const]
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, smul_eq_mul]
    ring
  have hD : det3 (deriv A s₀) (deriv (auxFamily Φ c 0) 0)
      (deriv (fun _ : ℝ => A s₀) 0 - deriv (fun v => auxFamily Φ c v 0) 0) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hc4.1.ne' (sub_ne_zero.2 hd0)) hne
  have J := gaussLinking_jump (c₁ := fun _ => A) (t₀ := 0) Real.two_pi_pos
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (hA.comp contDiff_snd) (h.contDiff_auxFamily hc)
    (fun _ => hper) (auxFamily_periodic c) (by rw [hA₀, auxFamily, hsize, hq])
    (fun v hv s t e => by
      obtain ⟨hl, hs, ht⟩ := honly _ ⟨(size_mem hc v).1, (size_mem hc v).2⟩ s t e
      exact ⟨eq_zero_of_size_eq hv hl, hs, by simpa using ht⟩) hD
  obtain ⟨τ, hτ, hτs⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Real.sign (det3 (deriv A s₀)
      (deriv (auxFamily Φ c 0) 0)
      (deriv (fun _ : ℝ => A s₀) 0 - deriv (fun v => auxFamily Φ c v 0) 0)) = τ := by
    rcases lt_or_gt_of_ne hD with h' | h'
    · exact ⟨-1, .inr rfl, by rw [Real.sign_of_neg h']; norm_num⟩
    · exact ⟨1, .inl rfl, by rw [Real.sign_of_pos h']; norm_num⟩
  refine ⟨τ, hτ, ?_⟩
  rw [hτs] at J
  rw [gaussLinking_auxFamily, gaussLinking_auxFamily, size_pi_div_two, size_neg_pi_div_two] at J
  exact J

/-- The sizes do not change the integral with a curve that they miss. -/
private theorem integral_const {c : ℝ} (hc : c = 3 ∨ c = 1) {A : ℝ → ℝ × ℝ × ℝ}
    (hA : ContDiff ℝ 2 A) (hper : ∀ s, A (s + 2 * Real.pi) = A s)
    (hmiss : ∀ v s t, A s ≠ Knot.coords3 (Φ (auxPoint (size c v) t))) :
    auxIntegral Φ A ((c + 1) / 4) = auxIntegral Φ A ((c - 1) / 4) := by
  have := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ => A) (hA.comp contDiff_snd)
    (h.contDiff_auxFamily hc) (fun _ => hper) (auxFamily_periodic c)
    (u := Real.pi / 2) (u' := -(Real.pi / 2)) fun v _ s t => hmiss v s t
  rwa [gaussLinking_auxFamily, gaussLinking_auxFamily, size_pi_div_two, size_neg_pi_div_two]
    at this

omit h in
private theorem auxIntegral_zero (α : ℝ → E) :
    auxIntegral Φ (fun s => Knot.coords3 (α s)) 0 = 0 := by
  have := Knot.linkingIntegral_const_right α (Φ (auxPoint 0 0))
  simpa [auxIntegral, auxPoint, Knot.linkingIntegral] using this

omit h in
private theorem auxIntegral_one (α : ℝ → E) :
    auxIntegral Φ (fun s => Knot.coords3 (α s)) 1 =
      Knot.linkingIntegral α fun t => Φ (auxPoint 1 t) :=
  rfl

/-- The component through `z = 1` links the ellipse once, the others do not. -/
private theorem integral_component : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ k,
    Knot.linkingIntegral (L k) (fun t => Φ (auxPoint 1 t)) =
      4 * Real.pi * ((if k = b then τ else 0 : ℤ)) := by
  have hA : ∀ k, ContDiff ℝ 2 fun s => Knot.coords3 (L k s) := fun k =>
    Knot.coords3.contDiff.comp ((L.contDiff k).of_le ENat.LEInfty.out)
  have hper : ∀ k s, Knot.coords3 (L k (s + 2 * Real.pi)) = Knot.coords3 (L k s) := fun k s =>
    congrArg Knot.coords3 (L.periodic k s)
  have hmeet : ∀ k, ∀ l ∈ Icc (0 : ℝ) 1, ∀ s t,
      Knot.coords3 (L k s) = Knot.coords3 (Φ (auxPoint l t)) →
        k = b ∧ l = 3 / 4 ∧ ∃ m : ℤ, t = m * (2 * Real.pi) := fun k l hl s t e => by
    rcases h.inter k s _ (auxPoint_mem_window hl.1 hl.2 t) (Knot.coords3_injective e) with
      ⟨hk, hz⟩ | ⟨-, hz⟩
    · exact ⟨hk, eq_of_auxPoint_one hz⟩
    · have := (auxPoint_re_mem hl.1 hl.2 t).1
      rw [hz] at this
      norm_num at this
  obtain ⟨sb, rb, hrb, hseg⟩ := h.segment_one
  have hs0 : L b sb = Φ (0, 1) := by simpa using (hseg 0 (by simp)).symm
  have hqw : ((0 : ℝ), (1 : ℂ)) ∈ window := ⟨by simp, by simp⟩
  have hd : HasDerivAt (fun s => Knot.coords3 (L b s))
      (Knot.coords3 (fderiv ℝ Φ (0, 1) (-rb⁻¹, 0))) sb := by
    have hev : (fun s => Knot.coords3 (L b s)) =ᶠ[nhds sb]
        fun s => Knot.coords3 (Φ ((sb - s) * rb⁻¹, 1)) := by
      have hcont : Continuous fun s : ℝ => |(sb - s) * rb⁻¹| := by fun_prop
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
        (show |(sb - sb) * rb⁻¹| < 2 by simp)] with s hs
      rw [hseg _ hs]
      congr 2
      field_simp
      ring
    have hγ : HasDerivAt (fun s : ℝ => ((sb - s) * rb⁻¹, (1 : ℂ))) (-rb⁻¹, 0) sb :=
      ((((hasDerivAt_id' sb).const_sub sb).mul_const rb⁻¹).congr_deriv (neg_one_mul _)).prodMk
        (hasDerivAt_const _ _)
    have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (0, 1)) ((fun s : ℝ => ((sb - s) * rb⁻¹, (1 : ℂ))) sb) := by
      simpa using ((h.contDiffOn_auxTwo.differentiableOn (by norm_num)).differentiableAt
        (isOpen_window.mem_nhds hqw)).hasFDerivAt
    exact (Knot.coords3.hasFDerivAt.comp_hasDerivAt sb (hΦ.comp_hasDerivAt sb hγ)
      ).congr_of_eventuallyEq hev
  obtain ⟨τ, hτ, hj⟩ := h.integral_jump (c := 3) (.inl rfl) (hA b) (hper b) (q := (0, 1))
    (by simp [auxPoint]; norm_num) (by rw [hs0]) hd (by simpa using hrb.ne') fun l hl s t e => by
      obtain ⟨-, hl', m, hm⟩ := hmeet b l hl s t e
      subst hl' hm
      refine ⟨rfl, ?_, m, rfl⟩
      have ht : auxPoint (3 / 4) ((m : ℝ) * (2 * Real.pi)) = (0, 1) := by
        have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 :=
          Real.sin_eq_zero_iff.2 ⟨2 * m, by push_cast; ring⟩
        simp only [auxPoint, hsin, Real.cos_int_mul_two_pi]
        norm_num
      rw [ht, ← hs0] at e
      obtain ⟨-, q, hq⟩ := L.injective' b b s sb (Knot.coords3_injective e)
      exact ⟨q, by linarith⟩
  refine ⟨τ, hτ, fun k => ?_⟩
  rw [← auxIntegral_one]
  have h12 := h.integral_const (c := 1) (.inr rfl) (hA k) (hper k) fun v s t e => by
    obtain ⟨-, hl, -⟩ := hmeet k _ ⟨(size_mem (.inr rfl) v).1, (size_mem (.inr rfl) v).2⟩ s t e
    have := Real.sin_le_one v
    rw [size] at hl
    linarith
  norm_num [auxIntegral_zero] at h12
  by_cases hk : k = b
  · subst hk
    rw [if_pos rfl]
    norm_num at hj
    linarith
  · rw [if_neg hk]
    have h34 := h.integral_const (c := 3) (.inl rfl) (hA k) (hper k) fun v s t e =>
      hk (hmeet k _ ⟨(size_mem (.inl rfl) v).1, (size_mem (.inl rfl) v).2⟩ s t e).1
    norm_num at h34
    rw [h34, h12]; simp

/-- The crossing circle links the ellipse once. -/
private theorem integral_circle : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
    Knot.linkingIntegral (fun s => Φ (0, 3 * Complex.exp (s * Complex.I)))
      (fun t => Φ (auxPoint 1 t)) = 4 * Real.pi * τ := by
  set C : ℝ → ℝ × ℂ := fun s => (0, 3 * Complex.exp (s * Complex.I))
  have hCw : ∀ s, C s ∈ window := fun s =>
    core_subset_window (crossingCircle_subset_core
      ⟨rfl, by simp [C, Complex.norm_exp_ofReal_mul_I]⟩)
  have hCs : ContDiff ℝ 2 C := contDiff_const.prodMk (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  have hA : ContDiff ℝ 2 fun s => Knot.coords3 (Φ (C s)) :=
    Knot.coords3.contDiff.comp (h.contDiffOn_auxTwo.comp_contDiff hCs hCw)
  have hper : ∀ s, Knot.coords3 (Φ (C (s + 2 * Real.pi))) = Knot.coords3 (Φ (C s)) := fun s => by
    simp only [C]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hmeet : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s t,
      Knot.coords3 (Φ (C s)) = Knot.coords3 (Φ (auxPoint l t)) →
        l = 1 / 4 ∧ (∃ m : ℤ, t = m * (2 * Real.pi)) ∧ ∃ m : ℤ, s = m * (2 * Real.pi) :=
    fun l hl s t e => eq_of_auxPoint_circle hl.1 hl.2
      (h.injOn (auxPoint_mem_window hl.1 hl.2 t) (hCw s) (Knot.coords3_injective e).symm)
  have hd : HasDerivAt (fun s => Knot.coords3 (Φ (C s)))
      (Knot.coords3 (fderiv ℝ Φ (0, 3) (0, 3 * Complex.I))) 0 := by
    have hexp : HasDerivAt C (0, 3 * Complex.I) 0 :=
      (hasDerivAt_const _ _).prodMk (by
        simpa using
          (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.const_mul (3 : ℂ)))
    have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (0, 3)) (C 0) := by
      rw [show C 0 = (0, 3) by simp [C]]
      exact ((h.contDiffOn_auxTwo.differentiableOn (by norm_num)).differentiableAt
        (isOpen_window.mem_nhds ⟨by simp, by simp; norm_num⟩)).hasFDerivAt
    exact Knot.coords3.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hΦ.comp_hasDerivAt (0 : ℝ) hexp)
  obtain ⟨τ, hτ, hj⟩ := h.integral_jump (c := 1) (.inr rfl) hA hper (q := (0, 3))
    (by simp [auxPoint]; norm_num) (by simp [C]) hd (by simp) fun l hl s t e => by
      obtain ⟨h1, h2, m, hm⟩ := hmeet l hl s t e
      exact ⟨h1, ⟨m, by simpa using hm⟩, h2⟩
  have h34 := h.integral_const (c := 3) (.inl rfl) hA hper fun v s t e => by
    obtain ⟨hl, -, -⟩ := hmeet _ ⟨(size_mem (.inl rfl) v).1, (size_mem (.inl rfl) v).2⟩ s t e
    have := Real.neg_one_le_sin v
    rw [size] at hl
    linarith
  refine ⟨τ, hτ, ?_⟩
  rw [← auxIntegral_one]
  norm_num [auxIntegral_zero] at h34 hj
  linarith

/-- **A box has an auxiliary knot in the complement of the link and the crossing circle** which
links the circle once, the component through `z = 1` once and the other components zero times, so
the link once in all. -/
theorem exists_auxiliary :
    ∃ (K : Knot.Link (𝓡 3) E (n + 2)) (τ ν : ℤ), (τ = 1 ∨ τ = -1) ∧ (ν = 1 ∨ ν = -1) ∧
      (∀ k t, K k.castSucc.castSucc t = L k t) ∧
      (∀ t : ℝ, K (Fin.last (n + 1)) t = Φ (0, 3 * Complex.exp (t * Complex.I))) ∧
      (∀ k : Fin n, K.linkingNumber (Fin.last n).castSucc k.castSucc.castSucc =
        if k = b then τ else 0) ∧
      K.linkingNumber (Fin.last n).castSucc (Fin.last (n + 1)) = ν ∧
      ∑ k : Fin n, K.linkingNumber (Fin.last n).castSucc k.castSucc.castSucc = τ := by
  obtain ⟨K₀, hK₀, hcirc⟩ := h.exists_snoc h.notMem_crossingCircle
  have hw : ∀ t, auxPoint 1 t ∈ window := auxPoint_mem_window zero_le_one le_rfl
  have hinfty : ContDiff ℝ ∞ fun t => Φ (auxPoint 1 t) := by
    refine (contMDiffOn_iff_contDiffOn.1 h.contMDiffOn).comp_contDiff ?_ hw
    exact (contDiff_const.mul Real.contDiff_sin).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul
        (contDiff_const.add (contDiff_const.mul Real.contDiff_cos))))).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)).mul
          contDiff_const))
  let C : Knot.Link (𝓡 3) E 1 := Knot.Link.ofContDiff (fun _ t => Φ (auxPoint 1 t))
    (fun _ => hinfty) (fun _ t => by simp [auxPoint]) (fun _ t => by
      intro e
      have hγ : HasDerivAt (auxPoint 1)
          (Real.cos t, ((2 * Real.sin t : ℝ) : ℂ) + ((Real.cos t : ℝ) : ℂ) * Complex.I) t := by
        refine HasDerivAt.prodMk (by simpa using Real.hasDerivAt_sin t) (HasDerivAt.add ?_ ?_)
        · exact ((((Real.hasDerivAt_cos t).const_mul 2).const_add 2).const_mul 1
            |>.const_sub 4 |>.congr_deriv (by ring)).ofReal_comp
        · simpa using ((Real.hasDerivAt_sin t).ofReal_comp).mul_const Complex.I
      have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (auxPoint 1 t)) (auxPoint 1 t) :=
        ((h.contDiffOn_auxTwo.differentiableOn (by norm_num)).differentiableAt
          (isOpen_window.mem_nhds (hw t))).hasFDerivAt
      have hd : HasDerivAt (fun t => Φ (auxPoint 1 t)) _ t := hΦ.comp_hasDerivAt t hγ
      rw [hd.deriv] at e
      have hb := (h.bijective _ (hw t)).1
      rw [mfderiv_eq_fderiv] at hb
      have h0 := hb (e.trans (map_zero _).symm)
      have h1 : Real.cos t = 0 := congrArg Prod.fst h0
      have h2' : ((2 * Real.sin t : ℝ) : ℂ) + ((Real.cos t : ℝ) : ℂ) * Complex.I = 0 :=
        congrArg Prod.snd h0
      have h2 := congrArg Complex.re h2'
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.zero_re] at h2
      have := Real.sin_sq_add_cos_sq t
      rw [h1] at this
      nlinarith)
    (fun i j s t e => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have h0 := h.injOn (hw s) (hw t) e
      have hs : Real.sin s = Real.sin t := by simpa [auxPoint] using congrArg Prod.fst h0
      have hc := congrArg Complex.re (congrArg Prod.snd h0)
      rw [auxPoint_re, auxPoint_re] at hc
      replace hc : Real.cos s = Real.cos t := by linarith
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc hs)
      exact ⟨m, by linarith⟩)
  have hC : ∀ t, C 0 t = Φ (auxPoint 1 t) := fun _ => rfl
  have hLC : ∀ k i s t, L k s ≠ C i t := fun k i s t e => by
    rcases h.inter k s _ (hw t) e with ⟨-, hz⟩ | ⟨-, hz⟩
    · have := (eq_of_auxPoint_one hz).1
      norm_num at this
    · have := (auxPoint_re_mem zero_le_one le_rfl t).1
      rw [hz] at this
      norm_num at this
  let C' : Knot.Link (𝓡 3) E 1 :=
    K₀.sublink ⟨fun _ => Fin.last n, fun _ _ _ => Subsingleton.elim _ _⟩
  have hC' : ∀ t : ℝ, C' 0 t = Φ (0, 3 * Complex.exp (t * Complex.I)) := fun t => hcirc t
  have hdisj : ∀ k i s t, (L.append C hLC) k s ≠ C' i t := fun k i s t => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hC']
    have hmem : ((0 : ℝ), 3 * Complex.exp (t * Complex.I)) ∈ crossingCircle :=
      ⟨rfl, by simp [Complex.norm_exp_ofReal_mul_I]⟩
    refine Fin.addCases (fun k => ?_) (fun j => ?_) k
    · rw [Knot.Link.append_castAdd]
      exact fun e => h.notMem_crossingCircle k s ⟨_, hmem, e.symm⟩
    · rw [Knot.Link.append_natAdd, show j = 0 from Subsingleton.elim _ _, hC]
      intro e
      have h0 := h.injOn (hw s) (core_subset_window (crossingCircle_subset_core hmem)) e
      have := (eq_of_auxPoint_circle zero_le_one le_rfl h0).1
      norm_num at this
  let K : Knot.Link (𝓡 3) E (n + 2) := (L.append C hLC).append C' hdisj
  have hKL : ∀ k t, K k.castSucc.castSucc t = L k t := fun k t => by
    show (L.append C hLC).append C' hdisj (Fin.castAdd 1 (Fin.castAdd 1 k)) t = _
    rw [Knot.Link.append_castAdd, Knot.Link.append_castAdd]
  have hKC : ∀ t, K (Fin.last n).castSucc t = Φ (auxPoint 1 t) := fun t => by
    show (L.append C hLC).append C' hdisj (Fin.castAdd 1 (Fin.natAdd n 0)) t = _
    rw [Knot.Link.append_castAdd, Knot.Link.append_natAdd, hC]
  have hKc : ∀ t : ℝ, K (Fin.last (n + 1)) t = Φ (0, 3 * Complex.exp (t * Complex.I)) := fun t => by
    show (L.append C hLC).append C' hdisj (Fin.natAdd (n + 1) 0) t = _
    rw [Knot.Link.append_natAdd, hC']
  obtain ⟨τ, hτ, hk⟩ := h.integral_component
  obtain ⟨ν, hν, hc⟩ := h.integral_circle
  have hval : ∀ k : Fin n, K.linkingNumber (Fin.last n).castSucc k.castSucc.castSucc =
      if k = b then τ else 0 := fun k => by
    rw [K.linkingNumber_symm]
    refine K.linkingNumber_eq_of_linkingIntegral_eq
      (fun e => (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ e)) ?_
    rw [show K k.castSucc.castSucc = L k from funext (hKL k),
      show K (Fin.last n).castSucc = fun t => Φ (auxPoint 1 t) from funext hKC, hk k]
  refine ⟨K, τ, ν, hτ, hν, hKL, hKc, hval, ?_, by simp [hval]⟩
  rw [K.linkingNumber_symm]
  refine K.linkingNumber_eq_of_linkingIntegral_eq (Fin.castSucc_lt_last _).ne' ?_
  rw [show K (Fin.last (n + 1)) = fun t : ℝ => Φ (0, 3 * Complex.exp (t * Complex.I)) from
      funext hKc,
    show K (Fin.last n).castSucc = fun t => Φ (auxPoint 1 t) from funext hKC, hc]

end IsBox

end Kirby.CrossingCircle

end
