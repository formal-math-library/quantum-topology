/-
Framings of one tangle: any two framings of the arcs of a tangle differ, up to deformation through
framings, by full turns; a full turn raises the framing number by one, since the push-off passes
once through the arc; so the framing numbers classify the framings of the arcs up to isotopy.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.Linking
import Canon.Lemmas.Tangle.Unfolding
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Framings of a fixed tangle

A framing of an arc is a field of vectors that are nowhere tangent to the arc and equal to
`(0, -1, 0)` at its two end points.  In the frame made of the velocity `γ'`, a first framing `ν`
and the cross product `γ' × ν`, a second framing has two coordinates that do not vanish together;
the smooth logarithm of the complex number they form measures the turns of the second framing
with respect to the first, and deforming this logarithm deforms the framing.

* `TangleB.Curve.exists_contDiff_log`: the smooth logarithm of a nowhere vanishing function.
* `TangleB.Curve.exists_frame_homotopy`: a field along a curve is deformed, through fields that are
  nowhere tangent, to a given one turned by an integer number of full turns.
* `FramedTangleB.twistArcs`: a framed tangle with further full turns of the framing of its arcs.
* `FramedTangleB.exists_fixedEndIsotopic_twistArcs`: two framings of one tangle differ by turns, up
  to fixed-end isotopy.
* `FramedTangleB.fixedEndIsotopic_of_framingNumber_eq_of_twistArcs`: framings with equal framing
  numbers are fixed-end isotopic, once further turns are known to be counted by the framing number.
* `FramedTangleB.framingNumber_twistArcs_of_vertical`: on a vertical arc they are, by the formula
  for the framing number of a vertical arc.
* `GaussLinking.arcLinking_eq_gaussLinking_closeUp`: the linking integral of a closed curve with
  an arc is the Gauss linking integral with the closed-up arc.
* `GaussLinking.exists_pos_forall_arc_tube`: tubes around arcs.
* `GaussLinking.exists_pos_forall_pushLinking_turns`: `k` full turns of the field of a framed arc
  add `4 π k` to the linking integral with the small push-offs; each turn is made in a family of
  displaced curves that passes once through the arc, where the Gauss linking integral jumps.
* `FramedTangleB.framingNumber_twistArcs`: further turns raise the framing number, on every arc.
* `FramedTangleB.fixedEndIsotopic_of_framingNumber_eq`: framings of one tangle with the same
  framing numbers of the arcs are fixed-end isotopic.
* `FramedTangleB.exists_framingNumber_eq`: all integers occur as framing numbers.
* `FramedTangleB.fixedEndIsotopic_iff_framingNumber_eq`: framings of one tangle are fixed-end
  isotopic if and only if the framing numbers of corresponding arcs agree.
-/

open Set
open scoped ContDiff

namespace TangleB.Curve

open GaussLinking

/-- A smooth nowhere vanishing complex function of a real variable is its value at `0` times the
exponential of a smooth function that vanishes at `0`. -/
theorem exists_contDiff_log {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (h0 : ∀ t, z t ≠ 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ L 0 = 0 ∧ ∀ t, z t = z 0 * Complex.exp (L t) := by
  have hda : Differentiable ℝ z := hz.differentiable (by simp)
  have hφ : ContDiff ℝ ∞ fun t => deriv z t / z t := by
    simp only [div_eq_mul_inv]
    exact (contDiff_infty_iff_deriv.1 hz).2.mul (hz.inv h0)
  set φ : ℝ → ℂ := fun t => deriv z t / z t with hφdef
  set h : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, φ s with hhdef
  have hh : ∀ t, HasDerivAt h (φ t) t := fun t =>
    (hφ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hhs : ContDiff ℝ ∞ h := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hh t).differentiableAt, ?_⟩
    have : deriv h = φ := funext fun t => (hh t).deriv
    rw [this]
    exact hφ
  have hF : ∀ t, HasDerivAt (fun t => z t * Complex.exp (-(h t))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => -(h t)) (-(φ t)) t := (hh t).neg
    have h2 : HasDerivAt (fun t => z t * Complex.exp (-(h t)))
        (deriv z t * Complex.exp (-(h t)) + z t * (Complex.exp (-(h t)) * -(φ t))) t :=
      (hda t).hasDerivAt.mul h1.cexp
    have e : deriv z t * Complex.exp (-(h t)) + z t * (Complex.exp (-(h t)) * -(φ t)) = 0 := by
      have hz0 := h0 t
      simp only [hφdef]
      field_simp
      ring
    rw [e] at h2
    exact h2
  have hconst : ∀ t, z t * Complex.exp (-(h t)) = z 0 * Complex.exp (-(h 0)) := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) t 0
  have h00 : h 0 = 0 := by simp [hhdef]
  refine ⟨h, hhs, h00, fun t => ?_⟩
  have := hconst t
  rw [h00, neg_zero, Complex.exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- A smooth map of the line to a slightly larger interval than `[0, 1]` that is the identity on
`[0, 1]`. -/
theorem exists_contDiff_clamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t ∈ Icc (0 : ℝ) 1, ρ t = t) ∧
      ∀ t, ρ t ∈ Icc (-δ) (1 + δ) := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t + δ) / δ) *
    Real.smoothTransition ((1 + δ - t) / δ) with hχ
  have hχs : ContDiff ℝ ∞ χ := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t + δ) / δ) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const δ)
    have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((1 + δ - t) / δ) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)
    exact h1.mul h2
  have hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  refine ⟨fun t => 1 / 2 + χ t * (t - 1 / 2),
    contDiff_const.add (hχs.mul (contDiff_id.sub contDiff_const)), fun t ht => ?_, fun t => ?_⟩
  · have e1 : Real.smoothTransition ((t + δ) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith [ht.1])
    have e2 : Real.smoothTransition ((1 + δ - t) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith [ht.2])
    simp only [hχ, e1, e2]
    ring
  · rcases lt_or_ge t (-δ) with h | h
    · have e1 : Real.smoothTransition ((t + δ) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      simp only [hχ, e1, zero_mul, add_zero]
      constructor <;> linarith
    rcases lt_or_ge (1 + δ) t with h' | h'
    · have e2 : Real.smoothTransition ((1 + δ - t) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      simp only [hχ, e2, mul_zero, zero_mul, add_zero]
      constructor <;> linarith
    · obtain ⟨h0, h1⟩ := hχ01 t
      constructor <;> nlinarith

/-- An open set of the line that contains `[0, 1]` contains a slightly larger interval. -/
theorem exists_pos_Icc_subset_of_isOpen {U : Set ℝ} (hU : IsOpen U) (h : Icc (0 : ℝ) 1 ⊆ U) :
    ∃ δ > 0, Icc (-δ) (1 + δ) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hU h
  refine ⟨δ / 2, by positivity, fun t ht => hsub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨max 0 (min t 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total t 0 with h0 | h0
  · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
    constructor <;> linarith [ht.1]
  · rcases le_total t 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0]
      constructor <;> linarith
    · rw [min_eq_right h1, max_eq_right zero_le_one]
      constructor <;> linarith [ht.2]

/-- The determinant of three smooth vector fields is smooth. -/
theorem contDiff_det3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f g h : E → ℝ × ℝ × ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun x => det3 (f x) (g x) (h x) := by
  unfold det3
  fun_prop

/-- Cramer's rule in space: the determinant of three vectors times a fourth one is the combination
of the three whose coefficients are the determinants with the fourth one put in their place. -/
theorem det3_smul_eq (τ v M w : ℝ × ℝ × ℝ) :
    det3 τ v M • w = det3 w v M • τ + det3 τ w M • v + det3 τ v w • M := by
  obtain ⟨τ₁, τ₂, τ₃⟩ := τ
  obtain ⟨v₁, v₂, v₃⟩ := v
  obtain ⟨M₁, M₂, M₃⟩ := M
  obtain ⟨w₁, w₂, w₃⟩ := w
  simp only [det3, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- A combination of three linearly independent vectors in which the second or the third has a
non-zero coefficient is not a multiple of the first. -/
theorem combo_ne_smul {τ v M : ℝ × ℝ × ℝ} (hD : det3 τ v M ≠ 0) {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (l r : ℝ) : l • τ + a • v + b • M ≠ r • τ := by
  intro h
  have h1 : det3 τ (l • τ + a • v + b • M) M = a * det3 τ v M := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  have h2 : det3 τ v (l • τ + a • v + b • M) = b * det3 τ v M := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  have h3 : det3 τ (r • τ) M = 0 := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have h4 : det3 τ v (r • τ) = 0 := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h] at h1 h2
  rcases hab with ha | hb
  · exact ha ((mul_eq_zero.1 (h1.symm.trans h3)).resolve_right hD)
  · exact hb ((mul_eq_zero.1 (h2.symm.trans h4)).resolve_right hD)

/-- **Deforming a field to a turned field.** Let `τ`, `v`, `M` be smooth vector fields along a
curve that are linearly independent at the parameters in `[0, 1]`, and let `w` be a smooth field
that is nowhere a multiple of `τ` there and agrees with `v` at the parameters `0` and `1`.  Then
there are an integer `k` and a smooth family `G s` of fields, all nowhere a multiple of `τ` on
`[0, 1]` and equal to `v` at `0` and at `1`, that starts as `w` on `[0, 1]` and ends as the field
`cos (2πkt) v + sin (2πkt) M`, which makes `k` turns from `v` towards `M`. -/
theorem exists_frame_homotopy {τ v M w : ℝ → ℝ × ℝ × ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M) (hw : ContDiff ℝ ∞ w)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, det3 (τ t) (v t) (M t) ≠ 0)
    (hwτ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, w t ≠ r • τ t)
    (h0 : w 0 = v 0) (h1 : w 1 = v 1) :
    ∃ (k : ℤ) (G : ℝ → ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G 0 t = w t) ∧
      (∀ t, G 1 t =
        Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t) ∧
      (∀ s, G s 0 = v 0) ∧ (∀ s, G s 1 = v 1) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, G s t ≠ r • τ t := by
  set A : ℝ → ℝ := fun t => det3 (τ t) (w t) (M t) with hA
  set B : ℝ → ℝ := fun t => det3 (τ t) (v t) (w t) with hB
  set Λ : ℝ → ℝ := fun t => det3 (w t) (v t) (M t) with hΛ
  set D : ℝ → ℝ := fun t => det3 (τ t) (v t) (M t) with hDdef
  have hAs : ContDiff ℝ ∞ A := contDiff_det3 hτ hw hM
  have hBs : ContDiff ℝ ∞ B := contDiff_det3 hτ hv hw
  have hΛs : ContDiff ℝ ∞ Λ := contDiff_det3 hw hv hM
  have hDs : ContDiff ℝ ∞ D := contDiff_det3 hτ hv hM
  have hcramer : ∀ t, D t • w t = Λ t • τ t + A t • v t + B t • M t := fun t =>
    det3_smul_eq (τ t) (v t) (M t) (w t)
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, A t ≠ 0 ∨ B t ≠ 0 := by
    intro t ht
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    refine hwτ t ht (Λ t / D t) ?_
    have key : D t • w t = Λ t • τ t := by
      rw [hcramer t, hcon.1, hcon.2, zero_smul, zero_smul, add_zero, add_zero]
    rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ (hD t ht), one_smul]
  have hU : IsOpen {t : ℝ | D t ≠ 0 ∧ (A t ≠ 0 ∨ B t ≠ 0)} :=
    (isOpen_ne_fun hDs.continuous continuous_const).inter
      ((isOpen_ne_fun hAs.continuous continuous_const).union
        (isOpen_ne_fun hBs.continuous continuous_const))
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_Icc_subset_of_isOpen hU fun t ht => ⟨hD t ht, hAB t ht⟩
  obtain ⟨ρ, hρs, hρid, hρmem⟩ := exists_contDiff_clamp hδ
  have hDρ : ∀ t, D (ρ t) ≠ 0 := fun t => (hsub (hρmem t)).1
  set a : ℝ → ℝ := fun t => A (ρ t) / D (ρ t) with ha
  set b : ℝ → ℝ := fun t => B (ρ t) / D (ρ t) with hb
  set l : ℝ → ℝ := fun t => Λ (ρ t) / D (ρ t) with hl
  have has : ContDiff ℝ ∞ a := (hAs.comp hρs).div (hDs.comp hρs) hDρ
  have hbs : ContDiff ℝ ∞ b := (hBs.comp hρs).div (hDs.comp hρs) hDρ
  have hls : ContDiff ℝ ∞ l := (hΛs.comp hρs).div (hDs.comp hρs) hDρ
  set ζ : ℝ → ℂ := fun t => (a t : ℂ) + (b t : ℂ) * Complex.I with hζ
  have hζs : ContDiff ℝ ∞ ζ :=
    (Complex.ofRealCLM.contDiff.comp has).add
      ((Complex.ofRealCLM.contDiff.comp hbs).mul contDiff_const)
  have hζre : ∀ t, (ζ t).re = a t := fun t => by simp [hζ]
  have hζim : ∀ t, (ζ t).im = b t := fun t => by simp [hζ]
  have hζ0 : ∀ t, ζ t ≠ 0 := by
    intro t hz
    have hre : a t = 0 := by rw [← hζre t, hz, Complex.zero_re]
    have him : b t = 0 := by rw [← hζim t, hz, Complex.zero_im]
    rcases (hsub (hρmem t)).2 with h | h
    · exact h ((div_eq_zero_iff.1 hre).resolve_right (hDρ t))
    · exact h ((div_eq_zero_iff.1 him).resolve_right (hDρ t))
  obtain ⟨L, hLs, hL0, hL⟩ := exists_contDiff_log hζs hζ0
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hend : ∀ e ∈ Icc (0 : ℝ) 1, w e = v e → a e = 1 ∧ b e = 0 ∧ l e = 0 := by
    intro e he hwe
    have hA' : A e = D e := by simp only [hA, hDdef, hwe]
    have hB' : B e = 0 := by
      simp only [hB, hwe, det3]
      ring
    have hΛ' : Λ e = 0 := by
      simp only [hΛ, hwe, det3]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [ha, hρid e he, hA']
      exact div_self (hD e he)
    · simp only [hb, hρid e he, hB', zero_div]
    · simp only [hl, hρid e he, hΛ', zero_div]
  have hζe : ∀ e ∈ Icc (0 : ℝ) 1, w e = v e → ζ e = 1 := by
    intro e he hwe
    obtain ⟨e1, e2, -⟩ := hend e he hwe
    simp [hζ, e1, e2]
  have hexp1 : Complex.exp (L 1) = 1 := by
    have := hL 1
    rw [hζe 0 m0 h0, hζe 1 m1 h1, one_mul] at this
    exact this.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp1
  set E : ℝ → ℝ → ℂ := fun s t => Complex.exp ((1 - (s : ℂ)) * L t +
    (s : ℂ) * (((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I)) with hE
  have hEne : ∀ s t, (E s t).re ≠ 0 ∨ (E s t).im ≠ 0 := by
    intro s t
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact Complex.exp_ne_zero _ (Complex.ext hcon.1 hcon.2)
  have hEs : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2 := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((2 * Real.pi * k * p.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
    exact Complex.contDiff_exp.comp (((contDiff_const.sub hs).mul (hLs.comp contDiff_snd)).add
      (hs.mul (hθ.mul contDiff_const)))
  refine ⟨k, fun s t => ((1 - s) * l t) • τ t + (E s t).re • v t + (E s t).im • M t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((contDiff_const.sub contDiff_fst).mul (hls.comp contDiff_snd)).smul
      (hτ.comp contDiff_snd)).add ((Complex.reCLM.contDiff.comp hEs).smul
        (hv.comp contDiff_snd))).add ((Complex.imCLM.contDiff.comp hEs).smul
          (hM.comp contDiff_snd))
  · intro t ht
    have hE0 : E 0 t = ζ t := by
      simp only [hE, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [hL t, hζe 0 m0 h0, one_mul]
    have hDt := hD t ht
    show ((1 - 0) * l t) • τ t + (E 0 t).re • v t + (E 0 t).im • M t = w t
    rw [hE0, hζre, hζim]
    simp only [ha, hb, hl, hρid t ht, sub_zero, one_mul]
    have e : w t = (D t)⁻¹ • (D t • w t) := by
      rw [smul_smul, inv_mul_cancel₀ hDt, one_smul]
    rw [e, hcramer t, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [div_eq_inv_mul]
  · intro t
    have hE1 : E 1 t = Complex.exp (((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I) := by
      simp only [hE, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add]
    show ((1 - 1) * l t) • τ t + (E 1 t).re • v t + (E 1 t).im • M t = _
    rw [hE1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_self, zero_mul,
      zero_smul, zero_add]
  · intro s
    obtain ⟨-, -, e3⟩ := hend 0 m0 h0
    have hEs0 : E s 0 = 1 := by
      simp only [hE, hL0, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero]
    show ((1 - s) * l 0) • τ 0 + (E s 0).re • v 0 + (E s 0).im • M 0 = v 0
    rw [hEs0, e3]
    simp
  · intro s
    obtain ⟨-, -, e3⟩ := hend 1 m1 h1
    have hEs1 : E s 1 = 1 := by
      have harg : (1 - (s : ℂ)) * L 1 + (s : ℂ) * (((2 * Real.pi * k * 1 : ℝ) : ℂ) * Complex.I)
          = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hk]
        push_cast
        ring
      simp only [hE]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    show ((1 - s) * l 1) • τ 1 + (E s 1).re • v 1 + (E s 1).im • M 1 = v 1
    rw [hEs1, e3]
    simp
  · intro s t ht r
    exact combo_ne_smul (hD t ht) (hEne s t) _ r

end TangleB.Curve

namespace TangleB.Curve

/-- The cross product of two smooth vector fields is smooth. -/
theorem contDiff_cross_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ × ℝ × ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => TangleB.cross (f x) (g x) := by
  unfold TangleB.cross
  fun_prop

/-- The determinant of two vectors and their cross product is the square of the length of the
cross product; it is positive when the two vectors are linearly independent. -/
theorem det3_cross_pos {u v : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, v]) :
    0 < GaussLinking.det3 u v (TangleB.cross u v) := by
  have h1 := TangleB.dotL_cross_self_pos h
  have h2 : GaussLinking.det3 u v (TangleB.cross u v) =
      TangleB.dotL (TangleB.cross u v) (TangleB.cross u v) := by
    simp only [GaussLinking.det3, TangleB.dotL_apply, TangleB.cross]
    ring
  rw [h2]
  exact h1

end TangleB.Curve

namespace GaussLinking

open MeasureTheory Filter Topology

/-! ### The smooth transition between `0` and `1` -/

/-- The smooth transition function takes the value `1/2` at `1/2`. -/
theorem smoothTransition_one_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := Real.smoothTransition_one_sub (1 / 2)
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e] at h
  linarith

/-- The smooth transition function takes the value `1/2` only at `1/2`. -/
theorem eq_one_half_of_smoothTransition_eq {x : ℝ} (h : Real.smoothTransition x = 1 / 2) :
    x = 1 / 2 := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos h0] at h
    norm_num at h
  rcases le_or_gt 1 x with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le h1] at h
    norm_num at h
  have hP : 0 < Real.exp (-x⁻¹) := Real.exp_pos _
  have hQ : 0 < Real.exp (-(1 - x)⁻¹) := Real.exp_pos _
  have e : Real.smoothTransition x =
      Real.exp (-x⁻¹) / (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) := by
    simp [Real.smoothTransition, expNegInvGlue, not_le.2 h0, not_le.2 (sub_pos.2 h1)]
  rw [e, div_eq_iff (by positivity)] at h
  have h2 : Real.exp (-x⁻¹) = Real.exp (-(1 - x)⁻¹) := by linarith
  have h3 : x⁻¹ = (1 - x)⁻¹ := by
    have := Real.exp_injective h2
    linarith
  have h4 : x = 1 - x := inv_injective h3
  linarith

/-! ### The closing parametrisation on its four pieces -/

/-- At the time `0` the closed-up curve is half way along the arc. -/
theorem closeParam_zero : closeParam 0 = 1 / 2 := by
  rw [closeParam, mul_zero, Real.sin_zero, add_zero, smoothTransition_one_half]

/-- At the time `0` the closed-up curve has no sideways offset. -/
theorem closeOffset_zero : closeOffset 0 = 0 :=
  closeOffset_eq_zero_of_abs_le (by norm_num)

/-- The parameter along the arc has a positive derivative at the time `0`. -/
theorem exists_pos_hasDerivAt_closeParam_zero : ∃ κ : ℝ, 0 < κ ∧ HasDerivAt closeParam κ 0 := by
  have key : ∀ x : ℝ, 0 < x → x < 1 →
      ∃ d : ℝ, 0 < d ∧ HasDerivAt Real.smoothTransition d x := by
    intro x h0 h1
    have h1x : (1 - x) ≠ 0 := by linarith
    have hp : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
      have h := ((hasDerivAt_inv h0.ne').neg).exp
      simpa using h
    have hq : HasDerivAt (fun y : ℝ => Real.exp (-(1 - y)⁻¹))
        (Real.exp (-(1 - x)⁻¹) * (-((1 - x) ^ 2)⁻¹)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have h := (((hasDerivAt_inv h1x).comp x hsub).neg).exp
      simpa using h
    have hP : 0 < Real.exp (-x⁻¹) := Real.exp_pos _
    have hQ : 0 < Real.exp (-(1 - x)⁻¹) := Real.exp_pos _
    have hf : HasDerivAt (fun y => Real.exp (-y⁻¹) / (Real.exp (-y⁻¹) + Real.exp (-(1 - y)⁻¹)))
        ((Real.exp (-x⁻¹) * (x ^ 2)⁻¹ * (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) -
          Real.exp (-x⁻¹) * (Real.exp (-x⁻¹) * (x ^ 2)⁻¹ +
            Real.exp (-(1 - x)⁻¹) * (-((1 - x) ^ 2)⁻¹))) /
          (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2) x :=
      hp.div (hp.add hq) (hP.trans_le (le_add_of_nonneg_right hQ.le)).ne'
    have hev : Real.smoothTransition =ᶠ[𝓝 x]
        fun y => Real.exp (-y⁻¹) / (Real.exp (-y⁻¹) + Real.exp (-(1 - y)⁻¹)) := by
      filter_upwards [Ioo_mem_nhds h0 h1] with y hy
      simp [Real.smoothTransition, expNegInvGlue, not_le.2 hy.1, not_le.2 (sub_pos.2 hy.2)]
    refine ⟨_, ?_, hf.congr_of_eventuallyEq hev⟩
    have hx2 : 0 < (x ^ 2)⁻¹ := by positivity
    have hx2' : 0 < ((1 - x) ^ 2)⁻¹ := inv_pos.2 (by positivity)
    refine div_pos ?_ (pow_pos (add_pos hP hQ) 2)
    have e : Real.exp (-x⁻¹) * (x ^ 2)⁻¹ * (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) -
        Real.exp (-x⁻¹) * (Real.exp (-x⁻¹) * (x ^ 2)⁻¹ +
          Real.exp (-(1 - x)⁻¹) * (-((1 - x) ^ 2)⁻¹)) =
        Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) * ((x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹) := by ring
    rw [e]
    exact mul_pos (mul_pos hP hQ) (add_pos hx2 hx2')
  obtain ⟨d, hd, hst⟩ := key (1 / 2) (by norm_num) (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    exact ((Real.hasDerivAt_sin _).comp 0 h2).const_add _
  have h3 : HasDerivAt Real.smoothTransition d
      ((fun t : ℝ => 1 / 2 + Real.sin (2 * Real.pi * t)) 0) := by
    simpa using hst
  refine ⟨d * (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)), ?_, h3.comp 0 h1⟩
  have hpi := Real.pi_pos
  simp only [mul_zero, Real.cos_zero, one_mul]
  positivity

/-- A time at which the closed-up curve is half way along the arc, with no sideways offset, is an
integer. -/
theorem exists_int_of_closeParam_eq_one_half {s : ℝ} (h : closeParam s = 1 / 2)
    (ho : closeOffset s = 0) : ∃ m : ℤ, s = m := by
  have hpi := Real.pi_pos
  have h1 : Real.sin (2 * Real.pi * s) = 0 := by
    have := eq_one_half_of_smoothTransition_eq h
    linarith
  have h2 : (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * s) := by
    have := Real.smoothTransition.zero_iff_nonpos.1 ho
    linarith
  have h3 : Real.cos (2 * Real.pi * s) = 1 := by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h1] at this
    nlinarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h3
  refine ⟨m, ?_⟩
  have : (m : ℝ) * (2 * Real.pi) = s * (2 * Real.pi) := by linarith
  exact (mul_right_cancel₀ (by positivity) this).symm

/-- Around the times up to `1/8` in absolute value the closed-up curve has no sideways offset. -/
theorem eventually_closeOffset_eq_zero {t : ℝ} (ht : |t| ≤ 1 / 8) :
    ∀ᶠ y in 𝓝 t, closeOffset y = 0 := by
  have hpi := Real.pi_pos
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t) := by
    rw [← Real.cos_abs (2 * Real.pi * t)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith
  rw [Real.cos_pi_div_four] at h1
  have h2 : (1:ℝ) < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun y : ℝ => 1 / 2 - Real.cos (2 * Real.pi * y)) t := by fun_prop
  have hlt : (fun y : ℝ => 1 / 2 - Real.cos (2 * Real.pi * y)) t < 0 := by
    show 1 / 2 - Real.cos (2 * Real.pi * t) < 0
    linarith
  filter_upwards [hc.eventually_lt continuousAt_const hlt] with y hy
  exact Real.smoothTransition.zero_of_nonpos hy.le

/-- Between the times `3/8` and `5/8` the cosine of the angle of the closing parametrisation is
at most `-√2/2`. -/
theorem cos_le_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    Real.cos (2 * Real.pi * t) ≤ -(Real.sqrt 2 / 2) := by
  have hpi := Real.pi_pos
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t - Real.pi) := by
    rw [← Real.cos_abs (2 * Real.pi * t - Real.pi)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  rw [Real.cos_pi_div_four, Real.cos_sub_pi] at h1
  linarith

/-- Around the times between `3/8` and `5/8` the closed-up curve has its full sideways offset. -/
theorem eventually_closeOffset_eq_one {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    ∀ᶠ y in 𝓝 t, closeOffset y = 1 := by
  have h1 := cos_le_of_mem_Icc ht
  have h2 : (1:ℝ) < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc : ContinuousAt (fun y : ℝ => 1 / 2 - Real.cos (2 * Real.pi * y)) t := by fun_prop
  have hlt : 1 < (fun y : ℝ => 1 / 2 - Real.cos (2 * Real.pi * y)) t := by
    show 1 < 1 / 2 - Real.cos (2 * Real.pi * t)
    linarith
  filter_upwards [continuousAt_const.eventually_lt hc hlt] with y hy
  exact Real.smoothTransition.one_of_one_le hy.le

/-- Between the times `3/8` and `5/8` the closed-up curve has its full sideways offset. -/
theorem closeOffset_eq_one_of_mem {t : ℝ} (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    closeOffset t = 1 :=
  (eventually_closeOffset_eq_one ht).self_of_nhds

/-- Between the times `1/8` and `3/8` the closed-up curve stays over the final point of the
arc. -/
theorem closeParam_eq_one_of_mem {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (3 / 8)) :
    closeParam t = 1 := by
  have hpi := Real.pi_pos
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * t - Real.pi / 2) := by
    rw [← Real.cos_abs (2 * Real.pi * t - Real.pi / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  rw [Real.cos_pi_div_four, Real.cos_sub_pi_div_two] at h1
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Between the times `5/8` and `7/8` the closed-up curve stays over the initial point of the
arc. -/
theorem closeParam_eq_zero_of_mem {t : ℝ} (ht : t ∈ Icc (5 / 8 : ℝ) (7 / 8)) :
    closeParam t = 0 := by
  have hpi := Real.pi_pos
  have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t) := by
    rw [← Real.cos_abs (3 * Real.pi / 2 - 2 * Real.pi * t)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have e : Real.cos (3 * Real.pi / 2 - 2 * Real.pi * t) = -Real.sin (2 * Real.pi * t) := by
    rw [show 3 * Real.pi / 2 - 2 * Real.pi * t = Real.pi / 2 - (2 * Real.pi * t - Real.pi) by ring,
      Real.cos_pi_div_two_sub, Real.sin_sub_pi]
  rw [Real.cos_pi_div_four, e] at h1
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- At the time `3/8` the closed-up curve is at the translate of the final point of the arc. -/
theorem closeUp_three_eighths (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) :
    closeUp d γ (3 / 8) = γ 1 + (0, d, 0) := by
  rw [closeUp, closeParam_eq_one_of_mem (by constructor <;> norm_num),
    closeOffset_eq_one_of_mem (by constructor <;> norm_num), mul_one]

/-- At the time `5/8` the closed-up curve is at the translate of the initial point of the arc. -/
theorem closeUp_five_eighths (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) :
    closeUp d γ (5 / 8) = γ 0 + (0, d, 0) := by
  rw [closeUp, closeParam_eq_zero_of_mem (by constructor <;> norm_num),
    closeOffset_eq_one_of_mem (by constructor <;> norm_num), mul_one]

/-- At the time `7/8` the closed-up curve is back at the initial point of the arc. -/
theorem closeUp_seven_eighths (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : closeUp d γ (7 / 8) = γ 0 := by
  have h := closeUp_periodic d γ (-(1 / 8))
  rw [show -(1 / 8 : ℝ) + 1 = 7 / 8 by norm_num] at h
  rw [h, closeUp_neg_eighth]

/-- Every point of an arc is a point of its closed-up curve. -/
theorem exists_closeUp_eq (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    ∃ v : ℝ, closeUp d γ v = γ w := by
  have hc : ContinuousOn closeParam (Icc (-(1 / 8) : ℝ) (1 / 8)) :=
    contDiff_closeParam.continuous.continuousOn
  have hmem : w ∈ Icc (closeParam (-(1 / 8))) (closeParam (1 / 8)) := by
    rw [closeParam_neg_eighth, closeParam_eighth]
    exact hw
  obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc (by norm_num) hc hmem
  refine ⟨v, ?_⟩
  rw [closeUp, hvw, closeOffset_eq_zero_of_abs_le (abs_le.2 ⟨hv.1, hv.2⟩)]
  simp

/-- Every point of the translate of an arc is a point of its closed-up curve. -/
theorem exists_closeUp_eq_add (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    ∃ v : ℝ, closeUp d γ v = γ w + (0, d, 0) := by
  have hc : ContinuousOn closeParam (Icc (3 / 8 : ℝ) (5 / 8)) :=
    contDiff_closeParam.continuous.continuousOn
  have hmem : w ∈ Icc (closeParam (5 / 8)) (closeParam (3 / 8)) := by
    rw [closeParam_eq_zero_of_mem (by constructor <;> norm_num),
      closeParam_eq_one_of_mem (by constructor <;> norm_num)]
    exact hw
  obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc' (by norm_num) hc hmem
  refine ⟨v, ?_⟩
  rw [closeUp, hvw, closeOffset_eq_one_of_mem hv, mul_one]

/-- Around the times up to `1/8` in absolute value the velocity of the closed-up curve is that of
the arc in the closing parametrisation. -/
theorem deriv_closeUp_of_abs_le (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    deriv (closeUp d γ) t = deriv (fun v => γ (closeParam v)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_closeOffset_eq_zero ht] with y hy
  rw [closeUp, hy]
  simp

/-- Around the times between `3/8` and `5/8` the velocity of the closed-up curve is that of the
translated arc in the closing parametrisation. -/
theorem deriv_closeUp_of_mem (d : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) {t : ℝ}
    (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    deriv (closeUp d γ) t = deriv (fun v => γ (closeParam v) + (0, d, 0)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_closeOffset_eq_one ht] with y hy
  rw [closeUp, hy, mul_one]

/-! ### The Gauss integral with a closed-up arc -/

/-- Change of parameter in the arc variable of the Gauss integral over any interval of
parameters that is mapped into `[0, 1]`, for a point `p` off the arc. -/
theorem integral_gaussIntegrand_comp_interval {α : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hφ : ContDiff ℝ 1 φ) {a b : ℝ}
    (hφ01 : ∀ v ∈ uIcc a b, φ v ∈ Icc (0:ℝ) 1) (a' p : ℝ × ℝ × ℝ)
    (hp : ∀ w ∈ Icc (0:ℝ) 1, p ≠ α w) :
    ∫ v in a..b, gaussIntegrand a' (deriv (fun v => α (φ v)) v) (p - α (φ v)) =
      ∫ w in φ a..φ b, gaussIntegrand a' (deriv α w) (p - α w) := by
  have hd : ∀ v, deriv (fun v => α (φ v)) v = deriv φ v • deriv α (φ v) := fun v =>
    ((hα.differentiable one_ne_zero (φ v)).hasDerivAt.scomp v
      (hφ.differentiable one_ne_zero v).hasDerivAt).deriv
  set g : ℝ → ℝ := fun w => gaussIntegrand a' (deriv α w) (p - α w) with hg
  have hgc : ContinuousOn g (Icc (0:ℝ) 1) := by
    have hc : Continuous fun w : ℝ => (a', deriv α w, p - α w) := by
      have := hα.continuous_deriv le_rfl
      have := hα.continuous
      fun_prop
    exact continuousOn_gaussIntegrand.comp hc.continuousOn fun w hw => sub_ne_zero.2 (hp w hw)
  have e : ∀ v, gaussIntegrand a' (deriv (fun v => α (φ v)) v) (p - α (φ v)) =
      (g ∘ φ) v * deriv φ v := by
    intro v
    rw [hd, gaussIntegrand_smul_right, mul_comm]
    rfl
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_deriv' (f := φ) (f' := deriv φ) (g := g)
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn]
  refine hgc.mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hφ01 v hv

/-- **The Gauss integral with a closed-up arc.** Let `β` be a closed curve of period `1` that
does not meet the closed-up curve of an arc `α` with offset `d > 0`, nor the half-lines issued
from the end points of `α` in the direction `(0, 1, 0)`.  Then the Gauss linking integral of `β`
with the closed-up curve is the difference of the linking integrals of `β` with the arc and with
its translate by `(0, d, 0)`, each closed up by the half-lines in the direction `(0, 1, 0)`. -/
theorem gaussLinking_closeUp_eq {β α : ℝ → ℝ × ℝ × ℝ} {d : ℝ} (hd : 0 < d)
    (hβ : ContDiff ℝ 1 β) (hα : ContDiff ℝ 1 α) (hper : Function.Periodic β 1)
    (hne : ∀ u v, β u ≠ closeUp d α v)
    (hray : ∀ u, ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l → β u ≠ α e + (0, l, 0)) :
    gaussLinking 1 β (closeUp d α) =
      arcLinking (0, -1, 0) (0, -1, 0) 1 β α -
        arcLinking (0, -1, 0) (0, -1, 0) 1 β (fun t => α t + (0, d, 0)) := by
  have hγ : ContDiff ℝ 1 (closeUp d α) := contDiff_closeUp d hα
  have hγper : Function.Periodic (closeUp d α) 1 := closeUp_periodic d α
  have hn1 : dot3 ((0, -1, 0) : ℝ × ℝ × ℝ) (0, -1, 0) = 1 := by simp [dot3]
  have hαD : ContDiff ℝ 1 fun t => α t + ((0, d, 0) : ℝ × ℝ × ℝ) := hα.add contDiff_const
  have hP1 : ContDiff ℝ 1 closeParam := contDiff_closeParam.of_le (by exact_mod_cast le_top)
  have hneα : ∀ u, ∀ w ∈ Icc (0:ℝ) 1, β u ≠ α w := by
    intro u w hw
    obtain ⟨v, hv⟩ := exists_closeUp_eq d α hw
    rw [← hv]
    exact hne u v
  have hneαD : ∀ u, ∀ w ∈ Icc (0:ℝ) 1, β u ≠ α w + (0, d, 0) := by
    intro u w hw
    obtain ⟨v, hv⟩ := exists_closeUp_eq_add d α hw
    rw [← hv]
    exact hne u v
  set G : ℝ → ℝ → ℝ := fun u v =>
    gaussIntegrand (deriv β u) (deriv (closeUp d α) v) (β u - closeUp d α v) with hG
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 :=
    continuous_gaussIntegrand_of_contDiff hβ hγ hne
  have hI : ∀ a b : ℝ, Continuous fun u => ∫ v in a..b, G u v := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc a b
  have hint : ∀ u a b, IntervalIntegrable (G u) volume a b := fun u a b =>
    (hGc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have h1 : gaussLinking 1 β (closeUp d α) =
      ∫ u in (0:ℝ)..1, ∫ v in (-(1 / 8) : ℝ)..(7 / 8), G u v := by
    have h := gaussLinking_eq_integral_square (T := 1) hper hγper 0 (-(1 / 8))
    rw [h, zero_add, show (-(1 / 8) : ℝ) + 1 = 7 / 8 by norm_num]
  have h2 : ∀ u, ∫ v in (-(1 / 8) : ℝ)..(7 / 8), G u v =
      (∫ v in (-(1 / 8) : ℝ)..(1 / 8), G u v) + (∫ v in (1 / 8 : ℝ)..(3 / 8), G u v) +
        (∫ v in (3 / 8 : ℝ)..(5 / 8), G u v) + ∫ v in (5 / 8 : ℝ)..(7 / 8), G u v := by
    intro u
    rw [intervalIntegral.integral_add_adjacent_intervals (hint u _ _) (hint u _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint u _ _) (hint u _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint u _ _) (hint u _ _)]
  -- along the arc
  have hA : ∀ u, ∫ v in (-(1 / 8) : ℝ)..(1 / 8), G u v =
      ∫ w in (0:ℝ)..1, gaussIntegrand (deriv β u) (deriv α w) (β u - α w) := by
    intro u
    have e : ∫ v in (-(1 / 8) : ℝ)..(1 / 8), G u v = ∫ v in (-(1 / 8) : ℝ)..(1 / 8),
        gaussIntegrand (deriv β u) (deriv (fun v => α (closeParam v)) v)
          (β u - α (closeParam v)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num)] at hv
      have hv' : |v| ≤ 1 / 8 := abs_le.2 ⟨hv.1, hv.2⟩
      simp only [hG]
      rw [deriv_closeUp_of_abs_le d α hv', closeUp, closeOffset_eq_zero_of_abs_le hv']
      simp only [mul_zero, Prod.mk_zero_zero, add_zero]
    rw [e, integral_gaussIntegrand_comp_interval hα hP1 (fun v _ => closeParam_mem_Icc v)
      (deriv β u) (β u) (hneα u), closeParam_neg_eighth, closeParam_eighth]
  -- along the translate of the arc
  have hC : ∀ u, ∫ v in (3 / 8 : ℝ)..(5 / 8), G u v =
      -∫ w in (0:ℝ)..1, gaussIntegrand (deriv β u) (deriv (fun t => α t + (0, d, 0)) w)
        (β u - (α w + (0, d, 0))) := by
    intro u
    have e : ∫ v in (3 / 8 : ℝ)..(5 / 8), G u v = ∫ v in (3 / 8 : ℝ)..(5 / 8),
        gaussIntegrand (deriv β u)
          (deriv (fun v => (fun t => α t + ((0, d, 0) : ℝ × ℝ × ℝ)) (closeParam v)) v)
          (β u - (fun t => α t + ((0, d, 0) : ℝ × ℝ × ℝ)) (closeParam v)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num)] at hv
      simp only [hG]
      rw [deriv_closeUp_of_mem d α hv, closeUp, closeOffset_eq_one_of_mem hv, mul_one]
    rw [e, integral_gaussIntegrand_comp_interval hαD hP1 (fun v _ => closeParam_mem_Icc v)
      (deriv β u) (β u) (hneαD u), closeParam_eq_one_of_mem (by constructor <;> norm_num),
      closeParam_eq_zero_of_mem (by constructor <;> norm_num), intervalIntegral.integral_symm]
  -- along the two straight pieces
  have hgood : ∀ (e : ℝ), e = 0 ∨ e = 1 → ∀ v, closeParam v = e → ∀ u,
      0 < Real.sqrt (dot3 (β u - closeUp d α v) (β u - closeUp d α v)) +
        dot3 (0, -1, 0) (β u - closeUp d α v) := by
    intro e he v hv u
    refine sqrt_add_dot3_pos_of_forall_ne fun l hl => ?_
    have e1 : closeUp d α v + (0, l, 0) = α e + (0, d * closeOffset v + l, 0) := by
      rw [closeUp, hv]
      simp [add_assoc]
    rw [e1]
    exact hray u e he _ (add_nonneg (mul_nonneg hd.le (closeOffset_mem_Icc v).1) hl)
  have hB : ∫ u in (0:ℝ)..1, ∫ v in (1 / 8 : ℝ)..(3 / 8), G u v =
      (∫ u in (0:ℝ)..1, monopole (0, -1, 0) (β u - (α 1 + (0, d, 0))) (deriv β u)) -
        ∫ u in (0:ℝ)..1, monopole (0, -1, 0) (β u - α 1) (deriv β u) := by
    have h := integral_gaussIntegrand_strip hβ hγ hper hne hn1 (v₁ := 1 / 8) (v₂ := 3 / 8)
      (fun v hv u => hgood 1 (Or.inr rfl) v (closeParam_eq_one_of_mem (by
        rwa [uIcc_of_le (by norm_num)] at hv)) u)
    rw [closeUp_three_eighths, closeUp_eighth] at h
    exact h
  have hE : ∫ u in (0:ℝ)..1, ∫ v in (5 / 8 : ℝ)..(7 / 8), G u v =
      (∫ u in (0:ℝ)..1, monopole (0, -1, 0) (β u - α 0) (deriv β u)) -
        ∫ u in (0:ℝ)..1, monopole (0, -1, 0) (β u - (α 0 + (0, d, 0))) (deriv β u) := by
    have h := integral_gaussIntegrand_strip hβ hγ hper hne hn1 (v₁ := 5 / 8) (v₂ := 7 / 8)
      (fun v hv u => hgood 0 (Or.inl rfl) v (closeParam_eq_zero_of_mem (by
        rwa [uIcc_of_le (by norm_num)] at hv)) u)
    rw [closeUp_seven_eighths, closeUp_five_eighths] at h
    exact h
  rw [h1]
  simp only [h2]
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun u => ∫ v in a..b, G u v) volume 0 1 :=
    fun a b => (hI a b).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((hII _ _).add (hII _ _)).add (hII _ _)) (hII _ _),
    intervalIntegral.integral_add ((hII _ _).add (hII _ _)) (hII _ _),
    intervalIntegral.integral_add (hII _ _) (hII _ _), hB, hE]
  simp only [hA, hC, intervalIntegral.integral_neg]
  unfold arcLinking
  ring

/-! ### Linking with an arc and with its closed-up curve -/

/-- The linking integral of a closed curve and an arc does not change when both are translated by
the same vector. -/
theorem arcLinking_add_const (n₀ n₁ : ℝ × ℝ × ℝ) (T : ℝ) (β α : ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) :
    arcLinking n₀ n₁ T (fun u => β u + p) (fun v => α v + p) = arcLinking n₀ n₁ T β α := by
  simp only [arcLinking, deriv_add_const, add_sub_add_right_eq_sub]

/-- **The linking integral with an arc as a Gauss linking integral of closed curves.** Let `β` be
a closed curve of period `1` below the plane `y = 2`, and `α` an arc above the plane `y = -1`.
If `β` does not meet the closed-up curve of `α` with offset `3`, nor the half-lines issued from
the end points of `α` in the direction `(0, 1, 0)`, then the linking integral of `β` with the arc
closed up by these half-lines is the Gauss linking integral of `β` with the closed-up curve. -/
theorem arcLinking_eq_gaussLinking_closeUp {β α : ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ 1 β)
    (hα : ContDiff ℝ 1 α) (hper : Function.Periodic β 1)
    (hne : ∀ u v, β u ≠ closeUp 3 α v)
    (hray : ∀ u, ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l → β u ≠ α e + (0, l, 0))
    (hβy : ∀ s, (β s).2.1 < 2) (hαy : ∀ v ∈ Icc (0:ℝ) 1, -1 ≤ (α v).2.1) :
    arcLinking (0, -1, 0) (0, -1, 0) 1 β α = gaussLinking 1 β (closeUp 3 α) := by
  have h := gaussLinking_closeUp_eq (d := 3) (by norm_num) hβ hα hper hne hray
  have h0 : arcLinking (0, -1, 0) (0, -1, 0) 1 β (fun t => α t + (0, 3, 0)) = 0 := by
    have e := arcLinking_add_const (0, -1, 0) (0, -1, 0) 1 (fun u => β u + (0, -2, 0))
      (fun t => α t + (0, 1, 0)) (0, 2, 0)
    have e1 : (fun u => β u + ((0, -2, 0) : ℝ × ℝ × ℝ) + (0, 2, 0)) = β := by
      funext u
      simp [add_assoc]
    have e2 : (fun t => α t + ((0, 1, 0) : ℝ × ℝ × ℝ) + (0, 2, 0)) =
        fun t => α t + (0, 3, 0) := by
      funext t
      rw [add_assoc]
      norm_num
    rw [e1, e2] at e
    rw [e]
    refine arcLinking_eq_zero_of_snd_neg one_pos (hβ.add contDiff_const) (hα.add contDiff_const)
      (fun s => ?_) (fun s => ?_) (fun v hv => ?_)
    · show β (s + 1) + _ = β s + _
      rw [hper s]
    · have := hβy s
      simp only [Prod.snd_add, Prod.fst_add]
      linarith
    · have := hαy v hv
      simp only [Prod.snd_add, Prod.fst_add]
      linarith
  rw [h, h0, sub_zero]

/-! ### Tubes around arcs -/

/-- A combination of three vectors with non-zero determinant vanishes only when its three
coefficients vanish. -/
theorem eq_zero_of_smul_add_eq_zero {τ v M : ℝ × ℝ × ℝ} (hD : det3 τ v M ≠ 0) {l a b : ℝ}
    (h : l • τ + a • v + b • M = 0) : l = 0 ∧ a = 0 ∧ b = 0 := by
  have h1 : det3 (l • τ + a • v + b • M) v M = l * det3 τ v M := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  have h2 : det3 τ (l • τ + a • v + b • M) M = a * det3 τ v M := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  have h3 : det3 τ v (l • τ + a • v + b • M) = b * det3 τ v M := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  have z1 : det3 (0 : ℝ × ℝ × ℝ) v M = 0 := by simp [det3]
  have z2 : det3 τ (0 : ℝ × ℝ × ℝ) M = 0 := by simp [det3]
  have z3 : det3 τ v (0 : ℝ × ℝ × ℝ) = 0 := by simp [det3]
  rw [h] at h1 h2 h3
  exact ⟨(mul_eq_zero.1 (h1.symm.trans z1)).resolve_right hD,
    (mul_eq_zero.1 (h2.symm.trans z2)).resolve_right hD,
    (mul_eq_zero.1 (h3.symm.trans z3)).resolve_right hD⟩

/-- **Tubes around arcs.** Let `c` be a curve in space that is injective on `[0, 1]`, and `v`,
`M` two vector fields along it that are, with the velocity of `c`, linearly independent at the
parameters in `[0, 1]`, all continuously differentiable.  Then there is `ε > 0` such that the map
`(t, a, b) ↦ c t + a • v t + b • M t` is injective on `[0, 1] × [-ε, ε] × [-ε, ε]`. -/
theorem exists_pos_forall_arc_tube {c v M : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 1 c)
    (hv : ContDiff ℝ 1 v) (hM : ContDiff ℝ 1 M) (hinj : InjOn c (Icc 0 1))
    (hD : ∀ t ∈ Icc (0:ℝ) 1, det3 (deriv c t) (v t) (M t) ≠ 0) :
    ∃ ε > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ a b a' b' : ℝ, |a| ≤ ε → |b| ≤ ε →
      |a'| ≤ ε → |b'| ≤ ε → c s + a • v s + b • M s = c t + a' • v t + b' • M t →
        s = t ∧ a = a' ∧ b = b' := by
  set Φ : Unit → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun _ x => c x.1 + x.2.1 • v x.1 + x.2.2 • M x.1 with hΦ
  have hΦc : ∀ i, Continuous (Φ i) := fun _ => by
    have := hc.continuous
    have := hv.continuous
    have := hM.continuous
    fun_prop
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set h : ℝ × ℝ × ℝ → ℝ := fun x => max |x.2.1| |x.2.2| with hh
  have hhc : Continuous h := by fun_prop
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Φ i x = Φ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ InjOn (Φ i) U ∧ x ∈ U ∧
        (fun (_ : ℤ) (x : ℝ × ℝ × ℝ) => x) k y ∈ U := by
    rintro i j ⟨s, a, b⟩ ⟨hs, -, -⟩ ⟨t, a', b'⟩ ⟨ht, -, -⟩ hx hy heq
    have ha0 : a = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hx)
    have hb0 : b = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hx)
    have ha0' : a' = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hy)
    have hb0' : b' = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hy)
    subst ha0 hb0 ha0' hb0'
    simp only [hΦ, zero_smul, add_zero] at heq
    have hst : s = t := hinj hs ht heq
    subst hst
    set π₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) with hπ₁
    set π₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hπ₂
    set π₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hπ₃
    have hcs : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => c x.1) _ (s, (0:ℝ), (0:ℝ)) :=
      (hc.hasStrictDerivAt one_ne_zero (x := s)).hasStrictFDerivAt.comp (s, (0:ℝ), (0:ℝ))
        π₁.hasStrictFDerivAt
    have hvs : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => v x.1) _ (s, (0:ℝ), (0:ℝ)) :=
      (hv.hasStrictDerivAt one_ne_zero (x := s)).hasStrictFDerivAt.comp (s, (0:ℝ), (0:ℝ))
        π₁.hasStrictFDerivAt
    have hMs : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => M x.1) _ (s, (0:ℝ), (0:ℝ)) :=
      (hM.hasStrictDerivAt one_ne_zero (x := s)).hasStrictFDerivAt.comp (s, (0:ℝ), (0:ℝ))
        π₁.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1) π₂ (s, (0:ℝ), (0:ℝ)) :=
      π₂.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2) π₃ (s, (0:ℝ), (0:ℝ)) :=
      π₃.hasStrictFDerivAt
    have hΦs := (hcs.add (h2.smul hvs)).add (h3.smul hMs)
    have hDinj : Function.Injective
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv c s)).comp π₁ +
          ((0:ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv v s)).comp π₁ +
            π₂.smulRight (v s)) +
          ((0:ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv M s)).comp π₁ +
            π₃.smulRight (M s))) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨dt, da, db⟩ hw
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_smul,
        zero_add, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.toSpanSingleton_apply, hπ₁, hπ₂, hπ₃,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hw
      obtain ⟨g1, g2, g3⟩ := eq_zero_of_smul_add_eq_zero (hD s hs) hw
      rw [g1, g2, g3]
      rfl
    obtain ⟨U₀, hU₀, hU₀inj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hΦs hDinj
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    exact ⟨rfl, 0, U, hUo, hU₀inj.mono hUU₀, hU, hU⟩
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΦc
    (τ := fun (_ : ℤ) (x : ℝ × ℝ × ℝ) => x) (fun _ => continuous_id) hK hhc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun s hs t ht a b a' b' ha hb ha' hb' heq => ?_⟩
  have hxK : ((s, a, b) : ℝ × ℝ × ℝ) ∈ K :=
    ⟨hs, abs_le.1 (ha.trans (min_le_right _ _)), abs_le.1 (hb.trans (min_le_right _ _))⟩
  have hyK : ((t, a', b') : ℝ × ℝ × ℝ) ∈ K :=
    ⟨ht, abs_le.1 (ha'.trans (min_le_right _ _)), abs_le.1 (hb'.trans (min_le_right _ _))⟩
  obtain ⟨-, k, U, hUo, hUinj, hxU, hyU⟩ :=
    hmain () () _ hxK _ hyK (max_le (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _)))
      (max_le (ha'.trans (min_le_left _ _)) (hb'.trans (min_le_left _ _))) heq
  have hpair := hUinj hxU hyU heq
  simp only [Prod.mk.injEq] at hpair
  exact hpair

/-! ### Displaced arcs clear of the arc -/

/-- **Small displacements of a framed arc.** Let `c` be a framed arc with field `v`, and `M` a
second field such that the velocity of `c`, `v` and `M` are linearly independent along `[0, 1]`.
There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and all coefficient functions `x`, `y` bounded by
`ε` on `[0, 1]`, with `x > 0` and `y = 0` at the end points, the closed-up curve `β` of the
displaced arc `t ↦ c t + x t • v t + y t • M t` (with offset `-3`) stays below the plane `y = 2`,
does not meet the half-lines issued from the end points of `c` in the direction `(0, 1, 0)`, and
meets the closed-up curve of `c` (with offset `3`) only on the arc itself, at parameters where
both coefficients vanish. -/
theorem exists_pos_forall_displaced_clear {c v M : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 1 c)
    (hv : ContDiff ℝ 1 v) (hM : ContDiff ℝ 1 M) (h : IsFramedArc c v)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, det3 (deriv c t) (v t) (M t) ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ x y : ℝ → ℝ,
      (∀ t ∈ Icc (0:ℝ) 1, |x t| ≤ ε ∧ |y t| ≤ ε) →
      (∀ e : ℝ, e = 0 ∨ e = 1 → 0 < x e ∧ y e = 0) →
      (∀ s, (closeUp (-3) (fun t => c t + x t • v t + y t • M t) s).2.1 < 2) ∧
      (∀ s, ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l →
        closeUp (-3) (fun t => c t + x t • v t + y t • M t) s ≠ c e + (0, l, 0)) ∧
      ∀ s t, closeUp (-3) (fun t => c t + x t • v t + y t • M t) s = closeUp 3 c t →
        closeOffset s = 0 ∧ closeOffset t = 0 ∧ closeParam s = closeParam t ∧
          x (closeParam s) = 0 ∧ y (closeParam s) = 0 := by
  obtain ⟨ε₁, hε₁, htube⟩ := exists_pos_forall_arc_tube hc hv hM h.injOn hD
  -- a bound for the two fields
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hM.continuous.continuousOn
  set K : ℝ := max K₁ K₂ with hKdef
  have hK0 : 0 ≤ K := (norm_nonneg (v 0)).trans ((hK₁ 0 (by simp)).trans (le_max_left _ _))
  -- the arc stays away from the far parts of the half-lines
  have hfar : ∀ e : ℝ, e = 0 ∨ e = 1 → ∃ δ > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ l ∈ Icc ε₁ 3,
      δ ≤ ‖c t - (c e + (0, l, 0))‖ := by
    intro e he
    have hcomp : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc ε₁ 3) := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous fun q : ℝ × ℝ => ‖c q.1 - (c e + (0, q.2, 0))‖ := by
      have := hc.continuous
      fun_prop
    rcases (Icc (0:ℝ) 1 ×ˢ Icc ε₁ 3).eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun t ht l hl => ?_⟩
      have : ((t, l) : ℝ × ℝ) ∈ Icc (0:ℝ) 1 ×ˢ Icc ε₁ 3 := ⟨ht, hl⟩
      rw [hem] at this
      exact this.elim
    · obtain ⟨q, hq, hqmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
      refine ⟨‖c q.1 - (c e + (0, q.2, 0))‖, ?_, fun t ht l hl => hqmin (a := (t, l)) ⟨ht, hl⟩⟩
      refine norm_pos_iff.2 (sub_ne_zero.2 fun heq => ?_)
      have h1 : (c q.1).1 = (c e).1 := by rw [heq]; simp
      have h3 : (c q.1).2.2 = (c e).2.2 := by rw [heq]; simp
      have hqe := h.eq_of_line q.1 hq.1 e he h1 h3
      rw [hqe] at heq
      have h2 : (c e).2.1 = (c e).2.1 + q.2 := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
        simpa using this
      have := hq.2.1
      linarith
  obtain ⟨δ₀, hδ₀, hfar₀⟩ := hfar 0 (Or.inl rfl)
  obtain ⟨δ₁, hδ₁, hfar₁⟩ := hfar 1 (Or.inr rfl)
  set δ : ℝ := min δ₀ δ₁ with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hfar' : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0:ℝ) 1, ∀ l ∈ Icc ε₁ 3,
      δ ≤ ‖c t - (c e + (0, l, 0))‖ := by
    rintro e (rfl | rfl) t ht l hl
    · exact (min_le_left _ _).trans (hfar₀ t ht l hl)
    · exact (min_le_right _ _).trans (hfar₁ t ht l hl)
  set ε₀ : ℝ := min ε₁ (min (δ / (4 * K + 1)) (1 / (8 * K + 1))) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε₁ (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε₀, fun ε hε x y hxy hends => ?_⟩
  have hεε₁ : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hεδ : 2 * ε * K < δ := by
    have h1 : ε ≤ δ / (4 * K + 1) := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hε.1]
  have hεK : 2 * ε * K ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (8 * K + 1) := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hε.1]
  -- the displaced arc
  set g : ℝ → ℝ × ℝ × ℝ := fun t => c t + x t • v t + y t • M t with hg
  have hdisp : ∀ p ∈ Icc (0:ℝ) 1, ‖g p - c p‖ ≤ 2 * ε * K := by
    intro p hp
    have e1 : g p - c p = x p • v p + y p • M p := by
      simp only [hg]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |x p| * ‖v p‖ ≤ ε * K :=
      mul_le_mul (hxy p hp).1 ((hK₁ p hp).trans (le_max_left _ _)) (norm_nonneg _) hε.1.le
    have h2 : |y p| * ‖M p‖ ≤ ε * K :=
      mul_le_mul (hxy p hp).2 ((hK₂ p hp).trans (le_max_right _ _)) (norm_nonneg _) hε.1.le
    linarith
  have hgy : ∀ p ∈ Icc (0:ℝ) 1, |(g p).2.1 - (c p).2.1| ≤ 1 / 4 := by
    intro p hp
    have h1 : ‖(g p - c p).2.1‖ ≤ ‖g p - c p‖ :=
      (norm_fst_le (g p - c p).2).trans (norm_snd_le (g p - c p))
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans (hdisp p hp)).trans hεK
  have hgend : ∀ e : ℝ, e = 0 ∨ e = 1 → g e = c e + (0, -x e, 0) := by
    intro e he
    simp only [hg]
    rw [h.frame_end he, (hends e he).2]
    simp
  -- the displaced arc is off the half-lines
  have hray : ∀ p ∈ Icc (0:ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l →
      g p ≠ c e + (0, l, 0) := by
    intro p hp e he l hl heq
    have hem : e ∈ Icc (0:ℝ) 1 := by rcases he with rfl | rfl <;> simp
    rcases le_total l ε₁ with hl1 | hl1
    · have e1 : c e + ((0, l, 0) : ℝ × ℝ × ℝ) = c e + (-l) • v e + (0:ℝ) • M e := by
        rw [h.frame_end he]
        simp
      rw [e1] at heq
      obtain ⟨hpe, hx, -⟩ := htube p hp e hem (x p) (y p) (-l) 0 ((hxy p hp).1.trans hεε₁)
        ((hxy p hp).2.trans hεε₁) (by rw [abs_neg, abs_of_nonneg hl]; exact hl1)
        (by simpa using hε₁.le) heq
      have := (hends e he).1
      rw [hpe] at hx
      linarith
    rcases le_total l 3 with hl3 | hl3
    · have h1 := hfar' e he p hp l ⟨hl1, hl3⟩
      rw [← heq, norm_sub_rev] at h1
      linarith [hdisp p hp]
    · have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq
      simp only [Prod.snd_add, Prod.fst_add, h.snd_end he, zero_add] at h1
      have h2 := abs_le.1 (hgy p hp)
      have h3 := abs_lt.1 (h.abs_snd_lt p hp)
      linarith [h2.2, h3.2]
  -- the closed-up curve of the displaced arc
  have hβ : ∀ s, closeUp (-3) g s = g (closeParam s) + (0, -3 * closeOffset s, 0) := fun s => rfl
  have hβy : ∀ s, (closeUp (-3) g s).2.1 < 5 / 4 := by
    intro s
    rw [closeUp_snd_fst]
    have h2 := abs_le.1 (hgy _ (closeParam_mem_Icc s))
    have h3 := abs_lt.1 (h.abs_snd_lt _ (closeParam_mem_Icc s))
    have := (closeOffset_mem_Icc s).1
    linarith [h2.2, h3.2]
  have hβneg : ∀ s, closeOffset s ≠ 0 → (closeUp (-3) g s).2.1 < -1 ∨
      ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ closeParam s = e ∧
        closeUp (-3) g s = c e + (0, -x e - 3 * closeOffset s, 0) := by
    intro s hs
    rcases closeOffset_or_closeParam s with ho | ho | hp | hp
    · exact absurd ho hs
    · left
      rw [closeUp_snd_fst, ho]
      have h2 := abs_le.1 (hgy _ (closeParam_mem_Icc s))
      have h3 := abs_lt.1 (h.abs_snd_lt _ (closeParam_mem_Icc s))
      linarith [h2.2, h3.2]
    · right
      refine ⟨0, Or.inl rfl, hp, ?_⟩
      rw [hβ, hp, hgend 0 (Or.inl rfl), add_assoc]
      simp [sub_eq_add_neg]
    · right
      refine ⟨1, Or.inr rfl, hp, ?_⟩
      rw [hβ, hp, hgend 1 (Or.inr rfl), add_assoc]
      simp [sub_eq_add_neg]
  have hβray : ∀ s, ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ l : ℝ, 0 ≤ l →
      closeUp (-3) g s ≠ c e + (0, l, 0) := by
    intro s e he l hl heq
    by_cases ho : closeOffset s = 0
    · rw [hβ, ho] at heq
      simp only [mul_zero, Prod.mk_zero_zero, add_zero] at heq
      exact hray _ (closeParam_mem_Icc s) e he l hl heq
    · have hy : (closeUp (-3) g s).2.1 = l := by
        rw [heq]
        simp [h.snd_end he]
      rcases hβneg s ho with hneg | ⟨e', he', -, heq'⟩
      · linarith
      · have hy' : (closeUp (-3) g s).2.1 = -x e' - 3 * closeOffset s := by
          rw [heq']
          simp [h.snd_end he']
        have := (hends e' he').1
        have := (closeOffset_mem_Icc s).1
        linarith
  refine ⟨fun s => (hβy s).trans (by norm_num), hβray, fun s t heq => ?_⟩
  have hγ : closeUp 3 c t = c (closeParam t) + (0, 3 * closeOffset t, 0) := rfl
  have hqm := closeParam_mem_Icc t
  have hpm := closeParam_mem_Icc s
  have hq3 := abs_lt.1 (h.abs_snd_lt _ hqm)
  -- the second curve is on the arc
  have hot : closeOffset t = 0 := by
    rcases closeOffset_or_closeParam t with ho | ho | hq | hq
    · exact ho
    · exfalso
      have hy : (closeUp (-3) g s).2.1 = (closeUp 3 c t).2.1 := by rw [heq]
      rw [closeUp_snd_fst 3 c t, ho] at hy
      have := hβy s
      linarith [hq3.1]
    · exfalso
      rw [hγ, hq] at heq
      exact hβray s 0 (Or.inl rfl) _ (mul_nonneg (by norm_num) (closeOffset_mem_Icc t).1) heq
    · exfalso
      rw [hγ, hq] at heq
      exact hβray s 1 (Or.inr rfl) _ (mul_nonneg (by norm_num) (closeOffset_mem_Icc t).1) heq
  rw [hγ, hot] at heq
  simp only [mul_zero, Prod.mk_zero_zero, add_zero] at heq
  -- the first curve is on the displaced arc
  have hos : closeOffset s = 0 := by
    by_contra ho
    rcases hβneg s ho with hneg | ⟨e, he, -, heq'⟩
    · rw [heq] at hneg
      linarith [hq3.1]
    · rw [heq] at heq'
      have h1 : (c (closeParam t)).1 = (c e).1 := by rw [heq']; simp
      have h3 : (c (closeParam t)).2.2 = (c e).2.2 := by rw [heq']; simp
      have hqe := h.eq_of_line _ hqm e he h1 h3
      rw [hqe] at heq'
      have h2 : (c e).2.1 = (c e).2.1 + (-x e - 3 * closeOffset s) := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq'
        simpa using this
      have := (hends e he).1
      have := (closeOffset_mem_Icc s).1
      linarith
  rw [hβ, hos] at heq
  simp only [mul_zero, Prod.mk_zero_zero, add_zero] at heq
  have e1 : c (closeParam t) = c (closeParam t) + (0:ℝ) • v (closeParam t) +
      (0:ℝ) • M (closeParam t) := by simp
  rw [e1] at heq
  obtain ⟨hpq, hx, hy⟩ := htube _ hpm _ hqm (x (closeParam s)) (y (closeParam s)) 0 0
    ((hxy _ hpm).1.trans hεε₁) ((hxy _ hpm).2.trans hεε₁) (by simpa using hε₁.le)
    (by simpa using hε₁.le) heq
  exact ⟨hos, hot, hpq, hx, hy⟩

/-! ### One more turn of the field -/

/-- The cosine and the sine of half a full turn, in either sense. -/
theorem cos_sin_half_turn {e : ℝ} (he : e = 1 ∨ e = -1) :
    Real.cos (2 * Real.pi * e * (1 / 2)) = -1 ∧ Real.sin (2 * Real.pi * e * (1 / 2)) = 0 := by
  rcases he with rfl | rfl
  · rw [show 2 * Real.pi * 1 * (1 / 2) = Real.pi by ring]
    exact ⟨Real.cos_pi, Real.sin_pi⟩
  · rw [show 2 * Real.pi * (-1) * (1 / 2) = -Real.pi by ring, Real.cos_neg, Real.sin_neg]
    exact ⟨Real.cos_pi, by simp⟩

/-- The cosine and the sine of a full turn, in either sense. -/
theorem cos_sin_full_turn {e : ℝ} (he : e = 1 ∨ e = -1) :
    Real.cos (2 * Real.pi * e * 1) = 1 ∧ Real.sin (2 * Real.pi * e * 1) = 0 := by
  rcases he with rfl | rfl
  · rw [show 2 * Real.pi * 1 * 1 = 2 * Real.pi by ring]
    exact ⟨Real.cos_two_pi, Real.sin_two_pi⟩
  · rw [show 2 * Real.pi * (-1) * 1 = -(2 * Real.pi) by ring, Real.cos_neg, Real.sin_neg]
    exact ⟨Real.cos_two_pi, by simp⟩

/-- The circle of radius `u` around the point `(1 - u, 0)`, run once in either sense from the
point `(1, 0)`, passes through the origin only for `u = 1/2`, and then half way. -/
theorem eq_one_half_of_turn_eq_zero {e : ℝ} (he : e = 1 ∨ e = -1) {u p : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hx : (1 - u) + u * Real.cos (2 * Real.pi * e * p) = 0)
    (hy : u * Real.sin (2 * Real.pi * e * p) = 0) : u = 1 / 2 ∧ p = 1 / 2 := by
  have hpi := Real.pi_pos
  have hu : u ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hs : Real.sin (2 * Real.pi * e * p) = 0 := (mul_eq_zero.1 hy).resolve_left hu
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * e * p)
  rw [hs] at hcs
  have hc : Real.cos (2 * Real.pi * e * p) = -1 := by
    have h1 : (Real.cos (2 * Real.pi * e * p) - 1) * (Real.cos (2 * Real.pi * e * p) + 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exfalso
      have h3 : Real.cos (2 * Real.pi * e * p) = 1 := by linarith
      rw [h3] at hx
      norm_num at hx
    · linarith
  rw [hc] at hx
  refine ⟨by linarith, ?_⟩
  have hc' : Real.cos (2 * Real.pi * p - Real.pi) = 1 := by
    rw [Real.cos_sub_pi]
    rcases he with rfl | rfl
    · rw [mul_one] at hc
      rw [hc]
      norm_num
    · rw [show 2 * Real.pi * (-1) * p = -(2 * Real.pi * p) by ring, Real.cos_neg] at hc
      rw [hc]
      norm_num
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc'
  have hpn : p = n + 1 / 2 := by
    have h1 : (n : ℝ) * (2 * Real.pi) = (p - 1 / 2) * (2 * Real.pi) := by linarith
    have h2 := mul_right_cancel₀ (by positivity) h1
    linarith
  have hn0 : n = 0 := by
    have h1 : (-1 : ℝ) < n := by linarith [hp.1]
    have h2 : (n : ℝ) < 1 := by linarith [hp.2]
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  rw [hpn, hn0]
  norm_num

/-- **One more turn of the field.** Let `c` be a framed arc with field `v`, and `M` a second
field along it such that the velocity of `c`, `v` and `M` form a positively oriented basis at
the parameters in `[0, 1]`, all twice continuously differentiable.  Turning the field once more
around the arc, from `v` towards `M` for `e = 1` and from `v` towards `-M` for `e = -1`, changes
the linking integral of the arc with its small push-offs by `4 π e`: in the family of the curves
`c + ε ((1 - u) + u cos θ) v + ε u (sin θ) M`, `θ = 2 π e t`, the displaced curve passes once
through the arc, for `u = 1/2` at the parameter `1/2`. -/
theorem exists_pos_forall_pushLinking_turn {c v M : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 2 c)
    (hv : ContDiff ℝ 2 v) (hM : ContDiff ℝ 2 M) (h : IsFramedArc c v)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, 0 < det3 (deriv c t) (v t) (M t)) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
      pushLinking c (fun t => Real.cos (2 * Real.pi * e * t) • v t +
        Real.sin (2 * Real.pi * e * t) • M t) ε = pushLinking c v ε + 4 * Real.pi * e := by
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hM1 : ContDiff ℝ 1 M := hM.of_le (by norm_num)
  obtain ⟨ε₀, hε₀, hclear⟩ := exists_pos_forall_displaced_clear hc1 hv1 hM1 h
    fun t ht => (hD t ht).ne'
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hpi := Real.pi_pos
  obtain ⟨hch, hsh⟩ := cos_sin_half_turn he
  obtain ⟨hcf, hsf⟩ := cos_sin_full_turn he
  set x : ℝ → ℝ → ℝ := fun u t => ε * ((1 - u) + u * Real.cos (2 * Real.pi * e * t)) with hx
  set y : ℝ → ℝ → ℝ := fun u t => ε * (u * Real.sin (2 * Real.pi * e * t)) with hy
  set G : ℝ → ℝ → ℝ × ℝ × ℝ := fun u t => c t + x u t • v t + y u t • M t with hG
  -- bounds and end values of the coefficients
  have hbound : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |x u t| ≤ ε ∧ |y u t| ≤ ε := by
    intro u hu t _
    have hcb := Real.cos_le_one (2 * Real.pi * e * t)
    have hcb' := Real.neg_one_le_cos (2 * Real.pi * e * t)
    have hsb := Real.sin_le_one (2 * Real.pi * e * t)
    have hsb' := Real.neg_one_le_sin (2 * Real.pi * e * t)
    constructor
    · simp only [hx]
      rw [abs_mul, abs_of_pos hε.1]
      have h1 : |(1 - u) + u * Real.cos (2 * Real.pi * e * t)| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2]
      nlinarith [hε.1]
    · simp only [hy]
      rw [abs_mul, abs_of_pos hε.1]
      have h1 : |u * Real.sin (2 * Real.pi * e * t)| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2]
      nlinarith [hε.1]
  have hend : ∀ u, ∀ e' : ℝ, e' = 0 ∨ e' = 1 → 0 < x u e' ∧ y u e' = 0 := by
    rintro u e' (rfl | rfl)
    · simp [hx, hy, hε.1]
    · simp only [hx, hy]
      rw [hcf, hsf]
      constructor
      · have e1 : ε * (1 - u + u * 1) = ε := by ring
        rw [e1]
        exact hε.1
      · ring
  have hcl := fun u (hu : u ∈ Icc (0:ℝ) 1) => hclear ε hε (x u) (y u) (hbound u hu) (hend u)
  -- common zeros of the coefficients
  have hzero : ∀ u p : ℝ, p ∈ Icc (0:ℝ) 1 → x u p = 0 → y u p = 0 → u = 1 / 2 ∧ p = 1 / 2 := by
    intro u p hp hx0 hy0
    simp only [hx] at hx0
    simp only [hy] at hy0
    exact eq_one_half_of_turn_eq_zero he hp ((mul_eq_zero.1 hx0).resolve_left hε.1.ne')
      ((mul_eq_zero.1 hy0).resolve_left hε.1.ne')
  -- smoothness
  have hθ : ContDiff ℝ 2 (fun p : ℝ × ℝ => 2 * Real.pi * e * p.2) := contDiff_const.mul contDiff_snd
  have hG2 : ∀ w : ℝ, ContDiff ℝ 2 (fun p : ℝ × ℝ => G (p.1 + w) p.2) := by
    intro w
    have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 + w) := contDiff_fst.add contDiff_const
    have hxs : ContDiff ℝ 2 (fun p : ℝ × ℝ => x (p.1 + w) p.2) :=
      contDiff_const.mul ((contDiff_const.sub hu).add (hu.mul (Real.contDiff_cos.comp hθ)))
    have hys : ContDiff ℝ 2 (fun p : ℝ × ℝ => y (p.1 + w) p.2) :=
      contDiff_const.mul (hu.mul (Real.contDiff_sin.comp hθ))
    exact ((hc.comp contDiff_snd).add (hxs.smul (hv.comp contDiff_snd))).add
      (hys.smul (hM.comp contDiff_snd))
  have hGu : ∀ u : ℝ, ContDiff ℝ 1 (G u) := by
    intro u
    have h1 : ContDiff ℝ 2 (fun t : ℝ => G (0 + u) t) :=
      (hG2 u).comp (contDiff_const (c := (0:ℝ)).prodMk contDiff_id)
    rw [zero_add] at h1
    exact h1.of_le (by norm_num)
  -- the linking integral as a Gauss linking integral, off the singular parameter
  have hlink : ∀ u ∈ Icc (0:ℝ) 1, u ≠ 1 / 2 →
      arcLinking (0, -1, 0) (0, -1, 0) 1 (closeUp (-3) (G u)) c =
        gaussLinking 1 (closeUp (-3) (G u)) (closeUp 3 c) := by
    intro u hu hne
    obtain ⟨h1, h2, h3⟩ := hcl u hu
    refine arcLinking_eq_gaussLinking_closeUp (contDiff_closeUp (-3) (hGu u)) hc1
      (closeUp_periodic _ _) (fun s t hst => ?_) h2 h1
      (fun t ht => (abs_lt.1 (h.abs_snd_lt t ht)).1.le)
    obtain ⟨-, -, -, hx0, hy0⟩ := h3 s t hst
    exact hne (hzero u _ (closeParam_mem_Icc s) hx0 hy0).1
  -- the two families of closed curves
  set c₁ : ℝ → ℝ → ℝ × ℝ × ℝ := fun u' s => closeUp (-3) (G (u' + 1 / 2)) s with hc₁
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun _ t => closeUp 3 c t with hc₂
  have hJ1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2) :=
    contDiff_closeUp_family (n := 2) (-3) (g := fun u' => G (u' + 1 / 2)) (hG2 (1 / 2))
  have hJ2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2) :=
    (contDiff_closeUp (n := 2) 3 hc).comp contDiff_snd
  have hx0 : x (1 / 2) (1 / 2) = 0 := by
    simp only [hx]
    rw [hch]
    ring
  have hy0 : y (1 / 2) (1 / 2) = 0 := by
    simp only [hy]
    rw [hsh]
    ring
  have h00 : c₁ 0 0 = c₂ 0 0 := by
    simp only [hc₁, hc₂, closeUp, closeParam_zero, closeOffset_zero, zero_add, hG]
    rw [hx0, hy0]
    simp
  have honly : ∀ u' ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ s t, c₁ u' s = c₂ u' t →
      u' = 0 ∧ (∃ m : ℤ, s = 0 + m * 1) ∧ ∃ n : ℤ, t = 0 + n * 1 := by
    intro u' hu' s t hst
    have hu : u' + 1 / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    obtain ⟨hos, hot, hpq, hxz, hyz⟩ := (hcl _ hu).2.2 s t hst
    obtain ⟨hu0, hp0⟩ := hzero _ _ (closeParam_mem_Icc s) hxz hyz
    refine ⟨by linarith, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := exists_int_of_closeParam_eq_one_half hp0 hos
      exact ⟨m, by rw [hm]; ring⟩
    · obtain ⟨n, hn⟩ := exists_int_of_closeParam_eq_one_half (hpq ▸ hp0) hot
      exact ⟨n, by rw [hn]; ring⟩
  -- the velocities at the double point
  obtain ⟨κ, hκ, hκd⟩ := exists_pos_hasDerivAt_closeParam_zero
  have hθd : HasDerivAt (fun t : ℝ => 2 * Real.pi * e * t) (2 * Real.pi * e) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi * e)
  have hcosd : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * e * t))
      (-Real.sin (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)) (1 / 2) :=
    (Real.hasDerivAt_cos _).comp (1 / 2) hθd
  have hsind : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * e * t))
      (Real.cos (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)) (1 / 2) :=
    (Real.hasDerivAt_sin _).comp (1 / 2) hθd
  have hxd : HasDerivAt (x (1 / 2))
      (ε * (1 / 2 * (-Real.sin (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)))) (1 / 2) :=
    ((hcosd.const_mul (1 / 2)).const_add (1 - 1 / 2)).const_mul ε
  have hyd : HasDerivAt (y (1 / 2))
      (ε * (1 / 2 * (Real.cos (2 * Real.pi * e * (1 / 2)) * (2 * Real.pi * e)))) (1 / 2) :=
    (hsind.const_mul (1 / 2)).const_mul ε
  have hcd : HasDerivAt c (deriv c (1 / 2)) (1 / 2) :=
    (hc1.differentiable one_ne_zero _).hasDerivAt
  have hvd : HasDerivAt v (deriv v (1 / 2)) (1 / 2) :=
    (hv1.differentiable one_ne_zero _).hasDerivAt
  have hMd : HasDerivAt M (deriv M (1 / 2)) (1 / 2) :=
    (hM1.differentiable one_ne_zero _).hasDerivAt
  have hGd : HasDerivAt (G (1 / 2))
      (deriv c (1 / 2) + (-(ε * Real.pi * e)) • M (1 / 2)) (closeParam 0) := by
    rw [closeParam_zero]
    have h1 := (hcd.add (hxd.smul hvd)).add (hyd.smul hMd)
    refine h1.congr_deriv ?_
    rw [hx0, hy0, hsh, hch]
    module
  have e12 : (0:ℝ) + 1 / 2 = 1 / 2 := by norm_num
  have hA : deriv (c₁ 0) 0 = κ • (deriv c (1 / 2) + (-(ε * Real.pi * e)) • M (1 / 2)) := by
    have e1 : c₁ 0 = closeUp (-3) (G (1 / 2)) := by
      simp only [hc₁, e12]
    rw [e1, deriv_closeUp_of_abs_le (-3) (G (1 / 2)) (by norm_num)]
    exact (hGd.scomp 0 hκd).deriv
  have hB : deriv (c₂ 0) 0 = κ • deriv c (1 / 2) := by
    have e1 : c₂ 0 = closeUp 3 c := rfl
    rw [e1, deriv_closeUp_of_abs_le 3 c (by norm_num)]
    have hcd' : HasDerivAt c (deriv c (1 / 2)) (closeParam 0) := by
      rw [closeParam_zero]
      exact hcd
    exact (hcd'.scomp 0 hκd).deriv
  have hW : deriv (fun u' => c₁ u' 0) 0 = (-(2 * ε)) • v (1 / 2) := by
    have e1 : (fun u' => c₁ u' 0) = fun u' : ℝ => c (1 / 2) + (-(2 * ε) * u') • v (1 / 2) := by
      funext u'
      simp only [hc₁, closeUp, closeParam_zero, closeOffset_zero, hG, hx, hy]
      rw [hch, hsh]
      simp only [mul_zero, Prod.mk_zero_zero, add_zero, zero_smul]
      module
    rw [e1]
    have h1 : HasDerivAt (fun u' : ℝ => -(2 * ε) * u') (-(2 * ε)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (-(2 * ε))
    exact ((h1.smul_const (v (1 / 2))).const_add _).deriv
  have hW2 : deriv (fun u' : ℝ => c₂ u' 0) 0 = 0 := by
    simp [hc₂]
  have hdet : det3 (deriv (c₁ 0) 0) (deriv (c₂ 0) 0)
      (deriv (fun u' => c₁ u' 0) 0 - deriv (fun u' => c₂ u' 0) 0) =
      κ ^ 2 * (2 * ε ^ 2 * Real.pi * e) * det3 (deriv c (1 / 2)) (v (1 / 2)) (M (1 / 2)) := by
    rw [hA, hB, hW, hW2]
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, smul_eq_mul]
    ring
  have hD0 := hD (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsign : Real.sign (det3 (deriv (c₁ 0) 0) (deriv (c₂ 0) 0)
      (deriv (fun u' => c₁ u' 0) 0 - deriv (fun u' => c₂ u' 0) 0)) = e := by
    rw [hdet]
    have hpos : 0 < κ ^ 2 * (2 * ε ^ 2 * Real.pi) *
        det3 (deriv c (1 / 2)) (v (1 / 2)) (M (1 / 2)) := by
      have := hε.1
      positivity
    rcases he with rfl | rfl
    · refine Real.sign_of_pos ?_
      rw [mul_one]
      exact hpos
    · refine Real.sign_of_neg ?_
      nlinarith
  have key := gaussLinking_jump (T := 1) (a := -(1 / 2)) (b := 1 / 2) (s₀ := 0) (t₀ := 0) one_pos
    (by norm_num) (by norm_num) hJ1 hJ2 (fun u' s => closeUp_periodic _ _ s)
    (fun u' t => closeUp_periodic _ _ t) h00 honly (by
      rw [hdet]
      have := hε.1
      have : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
      positivity)
  rw [hsign] at key
  have k1 : c₁ (1 / 2) = closeUp (-3) (G 1) := by
    simp only [hc₁]
    norm_num
  have k0 : c₁ (-(1 / 2)) = closeUp (-3) (G 0) := by
    simp only [hc₁]
    norm_num
  have e1 : G 1 = fun t => c t + ε • (Real.cos (2 * Real.pi * e * t) • v t +
      Real.sin (2 * Real.pi * e * t) • M t) := by
    funext t
    simp only [hG, hx, hy]
    module
  have e0 : G 0 = fun t => c t + ε • v t := by
    funext t
    simp only [hG, hx, hy]
    module
  have l1 := hlink 1 ⟨by norm_num, le_rfl⟩ (by norm_num)
  have l0 := hlink 0 ⟨le_rfl, by norm_num⟩ (by norm_num)
  rw [k1, k0] at key
  unfold pushLinking
  rw [← e1, ← e0, l1, l0]
  linarith

/-! ### Any number of turns -/

/-- A framed arc stays a framed arc when its field `v` is turned by an integer number of full
turns towards a second field `M`, provided that the velocity of the arc, `v` and `M` are linearly
independent along `[0, 1]`. -/
theorem IsFramedArc.turn {c v M : ℝ → ℝ × ℝ × ℝ} (h : IsFramedArc c v)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, det3 (deriv c t) (v t) (M t) ≠ 0) (k : ℤ) :
    IsFramedArc c (fun t => Real.cos (2 * Real.pi * k * t) • v t +
      Real.sin (2 * Real.pi * k * t) • M t) := by
  refine ⟨h.injOn, fun t ht => ?_, ?_, ?_, h.snd_zero, h.snd_one, h.abs_snd_lt, h.eq_of_line⟩
  · refine LinearIndependent.pair_iff.2 fun l r hlr => ?_
    have e1 : l • deriv c t + (r * Real.cos (2 * Real.pi * k * t)) • v t +
        (r * Real.sin (2 * Real.pi * k * t)) • M t = 0 := by
      rw [← hlr]
      module
    obtain ⟨hl, h1, h2⟩ := eq_zero_of_smul_add_eq_zero (hD t ht) e1
    refine ⟨hl, ?_⟩
    have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * k * t)
    have h4 :
        r * (Real.sin (2 * Real.pi * k * t) ^ 2 + Real.cos (2 * Real.pi * k * t) ^ 2) = 0 := by
      have e2 : r * (Real.sin (2 * Real.pi * k * t) ^ 2 + Real.cos (2 * Real.pi * k * t) ^ 2) =
          r * Real.sin (2 * Real.pi * k * t) * Real.sin (2 * Real.pi * k * t) +
            r * Real.cos (2 * Real.pi * k * t) * Real.cos (2 * Real.pi * k * t) := by ring
      rw [e2, h1, h2]
      ring
    rw [h3, mul_one] at h4
    exact h4
  · simp [h.frame_zero]
  · have e : 2 * Real.pi * (k : ℝ) * 1 = (k : ℝ) * (2 * Real.pi) := by ring
    have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      have h2 := Real.sin_int_mul_pi (2 * k)
      rw [← h2]
      push_cast
      ring_nf
    show Real.cos (2 * Real.pi * (k : ℝ) * 1) • v 1 + Real.sin (2 * Real.pi * (k : ℝ) * 1) • M 1 = _
    rw [e, Real.cos_int_mul_two_pi, hs, one_smul, zero_smul, add_zero, h.frame_one]

/-- **Full turns of the field.** Let `c` be a framed arc with field `v`, and `M` a second field
along it such that the velocity of `c`, `v` and `M` form a positively oriented basis at the
parameters in `[0, 1]`, all twice continuously differentiable.  Turning the field by `k` full
turns around the arc, from `v` towards `M`, adds `4 π k` to the linking integral of the arc with
its small push-offs. -/
theorem exists_pos_forall_pushLinking_turns {c v M : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 2 c)
    (hv : ContDiff ℝ 2 v) (hM : ContDiff ℝ 2 M) (h : IsFramedArc c v)
    (hD : ∀ t ∈ Icc (0:ℝ) 1, 0 < det3 (deriv c t) (v t) (M t)) (k : ℤ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
      pushLinking c (fun t => Real.cos (2 * Real.pi * k * t) • v t +
        Real.sin (2 * Real.pi * k * t) • M t) ε = pushLinking c v ε + 4 * Real.pi * k := by
  have hθ : ∀ k : ℤ, ContDiff ℝ 2 (fun t : ℝ => 2 * Real.pi * k * t) := fun k =>
    contDiff_const.mul contDiff_id
  have step : ∀ (k e : ℤ), e = 1 ∨ e = -1 →
      (∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
        pushLinking c (fun t => Real.cos (2 * Real.pi * k * t) • v t +
          Real.sin (2 * Real.pi * k * t) • M t) ε = pushLinking c v ε + 4 * Real.pi * k) →
      ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀,
        pushLinking c (fun t => Real.cos (2 * Real.pi * (k + e : ℤ) * t) • v t +
          Real.sin (2 * Real.pi * (k + e : ℤ) * t) • M t) ε =
            pushLinking c v ε + 4 * Real.pi * (k + e : ℤ) := by
    rintro k e he ⟨ε₁, hε₁, h1⟩
    have he' : (e : ℝ) = 1 ∨ (e : ℝ) = -1 := by
      rcases he with rfl | rfl
      · left
        norm_num
      · right
        norm_num
    have hW : ContDiff ℝ 2 (fun t => Real.cos (2 * Real.pi * k * t) • v t +
        Real.sin (2 * Real.pi * k * t) • M t) :=
      ((Real.contDiff_cos.comp (hθ k)).smul hv).add ((Real.contDiff_sin.comp (hθ k)).smul hM)
    have hN : ContDiff ℝ 2 (fun t => (-Real.sin (2 * Real.pi * k * t)) • v t +
        Real.cos (2 * Real.pi * k * t) • M t) :=
      ((Real.contDiff_sin.comp (hθ k)).neg.smul hv).add ((Real.contDiff_cos.comp (hθ k)).smul hM)
    have hDk : ∀ t ∈ Icc (0:ℝ) 1, 0 < det3 (deriv c t)
        (Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t)
        ((-Real.sin (2 * Real.pi * k * t)) • v t + Real.cos (2 * Real.pi * k * t) • M t) := by
      intro t ht
      have e1 : det3 (deriv c t)
          (Real.cos (2 * Real.pi * k * t) • v t + Real.sin (2 * Real.pi * k * t) • M t)
          ((-Real.sin (2 * Real.pi * k * t)) • v t + Real.cos (2 * Real.pi * k * t) • M t) =
          (Real.sin (2 * Real.pi * k * t) ^ 2 + Real.cos (2 * Real.pi * k * t) ^ 2) *
            det3 (deriv c t) (v t) (M t) := by
        simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [e1, Real.sin_sq_add_cos_sq, one_mul]
      exact hD t ht
    obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_pushLinking_turn hc hW hN
      (h.turn (fun t ht => (hD t ht).ne') k) hDk he'
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
    have h1' := h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have h2' := h2 ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    have efun : (fun t => Real.cos (2 * Real.pi * (k + e : ℤ) * t) • v t +
        Real.sin (2 * Real.pi * (k + e : ℤ) * t) • M t) =
        fun t => Real.cos (2 * Real.pi * e * t) • (Real.cos (2 * Real.pi * k * t) • v t +
          Real.sin (2 * Real.pi * k * t) • M t) +
          Real.sin (2 * Real.pi * e * t) • ((-Real.sin (2 * Real.pi * k * t)) • v t +
            Real.cos (2 * Real.pi * k * t) • M t) := by
      funext t
      have ea : 2 * Real.pi * ((k + e : ℤ) : ℝ) * t =
          2 * Real.pi * k * t + 2 * Real.pi * e * t := by
        push_cast
        ring
      rw [ea, Real.cos_add, Real.sin_add]
      module
    rw [efun, h2', h1']
    push_cast
    ring
  induction k using Int.induction_on with
  | zero =>
    refine ⟨1, one_pos, fun ε _ => ?_⟩
    have e0 : (fun t => Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * t) • v t +
        Real.sin (2 * Real.pi * ((0 : ℤ) : ℝ) * t) • M t) = v := by
      funext t
      simp
    rw [e0]
    simp
  | succ i ih => exact step i 1 (Or.inl rfl) ih
  | pred i ih => exact step (-i) (-1) (Or.inr rfl) ih

end GaussLinking

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-- The framed tangle obtained from `T` by `k i` further full turns of the framing along the
`i`-th arc, for every `i`: the framing vector `ν` at the parameter `t` is replaced by
`cos (2π k t) ν + sin (2π k t) (γ' × ν)`, where `γ'` is the velocity of the arc, so that it turns
from `ν` towards `γ' × ν`; the tangle and the framing of the closed components are kept. -/
noncomputable def twistArcs (T : FramedTangleB a c) (k : Fin a → ℤ) : FramedTangleB a c :=
  { T.toTangleB with
    arcFrame := fun i t => Real.cos (2 * Real.pi * k i * t) • T.arcFrame i t +
      Real.sin (2 * Real.pi * k i * t) • TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t)
    circleFrame := T.circleFrame
    arcFrame_not_tangent := fun i t ht r => by
      have hD := (TangleB.Curve.det3_cross_pos ((T.isFramedArc i).indep t ht)).ne'
      have hcs : Real.cos (2 * Real.pi * k i * t) ≠ 0 ∨ Real.sin (2 * Real.pi * k i * t) ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * k i * t)
        rw [hcon.1, hcon.2] at this
        norm_num at this
      have := TangleB.Curve.combo_ne_smul hD hcs 0 r
      simpa using this
    arcFrame_zero := fun i => by simp [T.arcFrame_zero i]
    arcFrame_one := fun i => by
      have e : 2 * Real.pi * (k i : ℝ) * 1 = (k i : ℝ) * (2 * Real.pi) := by ring
      have hs : Real.sin ((k i : ℝ) * (2 * Real.pi)) = 0 := by
        have h2 := Real.sin_int_mul_pi (2 * k i)
        rw [← h2]
        push_cast
        ring_nf
      rw [e, Real.cos_int_mul_two_pi, hs, one_smul, zero_smul, add_zero, T.arcFrame_one i]
    arcFrame_contDiff := fun i => by
      have hτ : ContDiff ℝ ∞ (deriv (T.arc i)) := (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
      have hθ : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * k i * t := contDiff_const.mul contDiff_id
      exact ((Real.contDiff_cos.comp hθ).smul (T.arcFrame_contDiff i)).add
        ((Real.contDiff_sin.comp hθ).smul
          (TangleB.Curve.contDiff_cross_comp hτ (T.arcFrame_contDiff i)))
    circleFrame_not_tangent := T.circleFrame_not_tangent
    circleFrame_periodic := T.circleFrame_periodic
    circleFrame_contDiff := T.circleFrame_contDiff }

/-- The framing of the arcs of a framed tangle with further turns. -/
theorem twistArcs_arcFrame (T : FramedTangleB a c) (k : Fin a → ℤ) (i : Fin a) (t : ℝ) :
    (T.twistArcs k).arcFrame i t = Real.cos (2 * Real.pi * k i * t) • T.arcFrame i t +
      Real.sin (2 * Real.pi * k i * t) • TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t) := rfl

/-- No further turns: the framed tangle is not changed. -/
theorem twistArcs_zero (T : FramedTangleB a c) : T.twistArcs 0 = T := by
  refine ext_of rfl (fun i t => ?_) (fun _ _ => rfl)
  rw [twistArcs_arcFrame]
  simp

/-- **Framings of one tangle differ by turns.** Let `T` and `T'` be two framed tangles with the
same underlying tangle and the same framing of the closed components.  Then there are integers
`k i`, one for each arc, such that `T'` is fixed-end isotopic to `T` with `k i` further full turns
of the framing along the `i`-th arc, through framings of the same tangle; corresponding arcs of
the two have the same framing number. -/
theorem exists_fixedEndIsotopic_twistArcs {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hcirc : ∀ j t, T'.circleFrame j t = T.circleFrame j t) :
    ∃ k : Fin a → ℤ, T'.FixedEndIsotopic (T.twistArcs k) ∧
      ∀ i, T'.framingNumber i = (T.twistArcs k).framingNumber i := by
  have harc : ∀ i, T'.arc i = T.arc i := fun i =>
    congrArg (fun S : TangleB a c => S.arc i) h.symm
  have key : ∀ i, ∃ (k : ℤ) (G : ℝ → ℝ → ℝ × ℝ × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G 0 t = T'.arcFrame i t) ∧
      (∀ t, G 1 t = Real.cos (2 * Real.pi * k * t) • T.arcFrame i t +
        Real.sin (2 * Real.pi * k * t) • TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t)) ∧
      (∀ s, G s 0 = T.arcFrame i 0) ∧ (∀ s, G s 1 = T.arcFrame i 1) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, G s t ≠ r • deriv (T.arc i) t := by
    intro i
    have hτ : ContDiff ℝ ∞ (deriv (T.arc i)) := (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
    refine TangleB.Curve.exists_frame_homotopy (τ := deriv (T.arc i)) (v := T.arcFrame i)
      (M := fun t => TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t)) (w := T'.arcFrame i)
      hτ (T.arcFrame_contDiff i) (TangleB.Curve.contDiff_cross_comp hτ (T.arcFrame_contDiff i))
      (T'.arcFrame_contDiff i)
      (fun t ht => (TangleB.Curve.det3_cross_pos ((T.isFramedArc i).indep t ht)).ne')
      (fun t ht r => ?_) (by rw [T'.arcFrame_zero, T.arcFrame_zero])
      (by rw [T'.arcFrame_one, T.arcFrame_one])
    have := T'.arcFrame_not_tangent i t ht r
    rwa [harc i] at this
  choose k G hGs hG0 hG1 hGz hGo hGnt using key
  let F : ℝ → FramedTangleB a c := fun s =>
    { T.toTangleB with
      arcFrame := fun i => G i s
      circleFrame := T.circleFrame
      arcFrame_not_tangent := fun i t ht r => hGnt i s t ht r
      arcFrame_zero := fun i => (hGz i s).trans (T.arcFrame_zero i)
      arcFrame_one := fun i => (hGo i s).trans (T.arcFrame_one i)
      arcFrame_contDiff := fun i => (hGs i).comp (contDiff_const.prodMk contDiff_id)
      circleFrame_not_tangent := T.circleFrame_not_tangent
      circleFrame_periodic := T.circleFrame_periodic
      circleFrame_contDiff := T.circleFrame_contDiff }
  refine ⟨k, ⟨F, ⟨TangleB.isSmoothFamily_const T.toTangleB, fun i => hGs i, fun j => ?_⟩,
    TangleB.hasFixedEnds_const T.toTangleB, ?_, ?_⟩, fun i => ?_⟩
  · exact (T.circleFrame_contDiff j).comp contDiff_snd
  · exact isReparam_of_eqOn (congrArg TangleB.width h.symm) (congrArg TangleB.height h.symm)
      (fun i t _ => (congrFun (harc i) t).symm)
      (fun j t => congrArg (fun S : TangleB a c => S.circle j t) h)
      (fun i t ht => hG0 i t ht) (fun j t => (hcirc j t).symm)
  · exact isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun i t _ => (hG1 i t).symm) (fun _ _ => rfl)
  · refine framingNumber_eq_of_arc_family (T := T.twistArcs k) (T' := T') (i := i) (i' := i)
      (γ := fun _ => T.arc i) (ν := fun u => G i (1 - u))
      (((T.arc_contDiff i).of_le (by exact_mod_cast le_top)).comp contDiff_snd)
      (((hGs i).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).of_le
        (by exact_mod_cast le_top))
      (fun u _ => (F (1 - u)).isFramedArc i) (fun t _ => rfl) (fun t _ => ?_)
      (fun t _ => (congrFun (harc i) t).symm) (fun t ht => ?_)
    · show G i (1 - 0) t = _
      rw [sub_zero, hG1 i t]
      rfl
    · show G i (1 - 1) t = _
      rw [sub_self, hG0 i t ht]

/-- **Equal framing numbers give isotopic framings**, for a framed tangle on which further turns
of the framing are counted by the framing number.  Let `T` and `T'` be framed tangles with the
same underlying tangle and the same framing of the closed components, whose corresponding arcs
have the same framing numbers.  If `k i` further full turns along the `i`-th arc of `T` raise its
framing number by `k i`, for all `k`, then `T` and `T'` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_framingNumber_eq_of_twistArcs {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hcirc : ∀ j t, T'.circleFrame j t = T.circleFrame j t)
    (htw : ∀ (k : Fin a → ℤ) (i : Fin a),
      (T.twistArcs k).framingNumber i = T.framingNumber i + k i)
    (hfn : ∀ i, T.framingNumber i = T'.framingNumber i) : T.FixedEndIsotopic T' := by
  obtain ⟨k, hiso, hk⟩ := exists_fixedEndIsotopic_twistArcs h hcirc
  have hk0 : k = 0 := by
    funext i
    have e := hk i
    rw [htw k i, ← hfn i] at e
    have e' : (k i : ℝ) = 0 := by linarith
    exact_mod_cast e'
  rw [hk0, twistArcs_zero] at hiso
  exact hiso.symm

/-- A differentiable curve that runs down a vertical line at unit speed between the parameters
`0` and `1` has the velocity `(0, 0, -1)` at all these parameters, the two ends included. -/
theorem deriv_eq_of_vertical_down {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {x₀ : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t = (x₀, 0, 1 - t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv γ t = (0, 0, -1) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have h1 : HasDerivAt (fun t : ℝ => ((x₀, 0, 1 - t) : ℝ × ℝ × ℝ)) (0, 0, -1) t := by
    have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    exact (hasDerivAt_const t x₀).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h3)
  rw [← (hγ t).derivWithin hu, derivWithin_congr h (h t ht), h1.hasDerivWithinAt.derivWithin hu]

/-- **Further turns on a vertical arc.** If the `i`-th arc of a framed tangle runs down a vertical
line at unit speed and its framing is the horizontal unit field `(-sin θ, -cos θ, 0)`, then
`k i` further full turns of the framing raise the framing number of the arc by `k i`. -/
theorem framingNumber_twistArcs_of_vertical (T : FramedTangleB a c) (i : Fin a) {x₀ : ℝ}
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (harc : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = (x₀, 0, 1 - t))
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (-Real.sin (θ t), -Real.cos (θ t), 0))
    (k : Fin a → ℤ) : (T.twistArcs k).framingNumber i = T.framingNumber i + k i := by
  have harc' : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = (x₀, 0, 1 * (1 - t)) := fun t ht => by
    rw [one_mul]
    exact harc t ht
  have hθ' : ContDiff ℝ 1 fun t => θ t + 2 * Real.pi * k i * t :=
    hθ.add (contDiff_const.mul contDiff_id)
  have hframe' : ∀ t ∈ Icc (0 : ℝ) 1, (T.twistArcs k).arcFrame i t =
      (-Real.sin (θ t + 2 * Real.pi * k i * t), -Real.cos (θ t + 2 * Real.pi * k i * t), 0) := by
    intro t ht
    rw [twistArcs_arcFrame, hframe t ht,
      deriv_eq_of_vertical_down ((T.arc_contDiff i).differentiable (by simp)) harc ht,
      Real.sin_add, Real.cos_add]
    simp only [TangleB.cross, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  rw [framingNumber_of_vertical_down (T.twistArcs k) i one_pos hθ' harc' hframe',
    framingNumber_of_vertical_down T i one_pos hθ harc' hframe]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- **Further turns raise the framing number.** On every framed tangle, `k i` further full turns
of the framing along the `i`-th arc raise the framing number of that arc by `k i`. -/
theorem framingNumber_twistArcs (T : FramedTangleB a c) (k : Fin a → ℤ) (i : Fin a) :
    (T.twistArcs k).framingNumber i = T.framingNumber i + k i := by
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hc : ContDiff ℝ 2 (T.arc i) := (T.arc_contDiff i).of_le hle
  have hv : ContDiff ℝ 2 (T.arcFrame i) := (T.arcFrame_contDiff i).of_le hle
  have hτ : ContDiff ℝ ∞ (deriv (T.arc i)) := (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
  have hM : ContDiff ℝ 2 fun t => TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t) :=
    (TangleB.Curve.contDiff_cross_comp hτ (T.arcFrame_contDiff i)).of_le hle
  obtain ⟨ε₁, hε₁, h1⟩ := T.exists_pos_forall_framingIntegral_eq i
  obtain ⟨ε₂, hε₂, h2⟩ := (T.twistArcs k).exists_pos_forall_framingIntegral_eq i
  obtain ⟨ε₃, hε₃, h3⟩ := exists_pos_forall_pushLinking_turns hc hv hM (T.isFramedArc i)
    (fun t ht => TangleB.Curve.det3_cross_pos ((T.isFramedArc i).indep t ht)) (k i)
  have hε : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  have m1 : min ε₁ (min ε₂ ε₃) ∈ Ioc (0 : ℝ) ε₁ := ⟨hε, min_le_left _ _⟩
  have m2 : min ε₁ (min ε₂ ε₃) ∈ Ioc (0 : ℝ) ε₂ :=
    ⟨hε, (min_le_right _ _).trans (min_le_left _ _)⟩
  have m3 : min ε₁ (min ε₂ ε₃) ∈ Ioc (0 : ℝ) ε₃ :=
    ⟨hε, (min_le_right _ _).trans (min_le_right _ _)⟩
  have e3 : (T.twistArcs k).framingIntegral i (min ε₁ (min ε₂ ε₃)) =
      (pushLinking (T.arc i) (T.arcFrame i) (min ε₁ (min ε₂ ε₃)) + 4 * Real.pi * k i) /
        (4 * Real.pi) :=
    congrArg (fun x => x / (4 * Real.pi)) (h3 _ m3)
  rw [← h2 _ m2, ← h1 _ m1, e3, framingIntegral]
  have hpi := Real.pi_pos
  field_simp

/-- **The framing number classifies the framings of the arcs of a tangle.** Two framed tangles
with the same underlying tangle and the same framing of the closed components, whose
corresponding arcs have the same framing numbers, are fixed-end isotopic, through framings of
that tangle. -/
theorem fixedEndIsotopic_of_framingNumber_eq {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hcirc : ∀ j t, T'.circleFrame j t = T.circleFrame j t)
    (hfn : ∀ i, T.framingNumber i = T'.framingNumber i) : T.FixedEndIsotopic T' :=
  fixedEndIsotopic_of_framingNumber_eq_of_twistArcs h hcirc T.framingNumber_twistArcs hfn

/-- **Every family of integers is a family of framing numbers.** On every tangle, with any
framing, the framing of the arcs can be changed so that the arcs get prescribed integer framing
numbers; the framing of the closed components is kept. -/
theorem exists_framingNumber_eq (T : FramedTangleB a c) (n : Fin a → ℤ) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T'.circleFrame = T.circleFrame ∧
      ∀ i, T'.framingNumber i = n i := by
  choose m hm using T.exists_int_framingNumber
  refine ⟨T.twistArcs fun i => n i - m i, rfl, rfl, fun i => ?_⟩
  rw [framingNumber_twistArcs, hm i]
  push_cast
  ring

/-- Framed tangles that are fixed-end isotopic and have the same underlying tangle have the same
framing numbers, arc by arc: in an isotopy with fixed end points every arc keeps its end points,
so it comes back to itself. -/
theorem FixedEndIsotopic.framingNumber_eq {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') (hT : T.toTangleB = T'.toTangleB) (i : Fin a) :
    T.framingNumber i = T'.framingNumber i := by
  obtain ⟨F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, hfix, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have harc : ∀ j, T'.arc j = T.arc j := fun j =>
    congrArg (fun S : TangleB a c => S.arc j) hT.symm
  have e0 : T.arc (σ₁ (σ₀ i)) 0 = T.arc i 0 := by
    have a1 := (h₁.2.2.1 (σ₀ i)).2.2.2 0 m0
    have a2 := (h₀.2.2.1 i).2.2.2 0 m0
    rw [(h₁.2.2.1 (σ₀ i)).2.1] at a1
    rw [(h₀.2.2.1 i).2.1] at a2
    rw [← harc, a1, ← a2]
    exact (hfix 1 (σ₀ i)).1
  have hσ : σ₁ (σ₀ i) = i := (T.arc_injective _ _ 0 m0 0 m0 e0).1
  have key : T'.framingNumber (σ₁ (σ₀ i)) = T.framingNumber i := by
    rw [framingNumber_eq_of_isReparamVia h₁ h₁' (σ₀ i),
      framingNumber_eq_of_family F (σ₀ i) (hF _) (hFν _) 0 1]
    exact framingNumber_eq_of_isReparamVia h₀ h₀' i
  rw [hσ] at key
  exact key.symm

/-- **Classification of the framings of the arcs of a tangle.** Two framed tangles with the same
underlying tangle and the same framing of the closed components are fixed-end isotopic if and
only if corresponding arcs have the same framing numbers. -/
theorem fixedEndIsotopic_iff_framingNumber_eq {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hcirc : ∀ j t, T'.circleFrame j t = T.circleFrame j t) :
    T.FixedEndIsotopic T' ↔ ∀ i, T.framingNumber i = T'.framingNumber i :=
  ⟨fun hiso i => hiso.framingNumber_eq h i, fixedEndIsotopic_of_framingNumber_eq h hcirc⟩

end FramedTangleB
