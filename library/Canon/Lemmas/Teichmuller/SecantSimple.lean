/-
Secant lifts along simple curves of the upper half-plane that are only continuous.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Canon.Lemmas.Teichmuller.SecantLift

/-!
# Secant lifts along simple curves

A simple curve of the upper half-plane need not be differentiable to have a turning: the secants
of a small step have one.  For a simple closed curve the step can be enlarged to half a period,
where the secants are opposite at opposite times, so they make an odd number of turns and the
lift is `-1`.  For a simple curve carried to itself by an isometry `T` without fixed point the
step can be enlarged to a whole period, where the secants come from a field of directions of the
plane invariant under the one-parameter group of `T`, so the lift is that point `T` of the group,
of positive trace.  These are the signs of simple knots in the classical limit of skein algebras,
for a uniformisation that is only a local homeomorphism.

## Main statements

* `Teichmuller.IsFrameLiftOn.conj`: frame lifts of the moved framed curve.
* `Teichmuller.isFrameLiftOn_secantDir_eq_neg_one`: simple closed curves.
* `Teichmuller.isFrameLiftOn_secantDir_two_le_trace`: simple curves invariant under an isometry.
-/

open UpperHalfPlane Set
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace Teichmuller

/-- Moving a framed curve by `A` conjugates its frame lift by `A`. -/
theorem IsFrameLiftOn.conj {c c' : ℝ → ℍ} {u u' : ℝ → ℂ} {a b : ℝ} {M A : SL(2, ℝ)}
    (h : IsFrameLiftOn c u a b M) (hA : ∀ t ∈ Icc a b, CarriesFrame A (c t) (u t) (c' t) (u' t)) :
    IsFrameLiftOn c' u' a b (A * M * A⁻¹) := by
  obtain ⟨g, hg, ha, hb, H⟩ := h
  refine ⟨fun t => A * g t * A⁻¹, (continuous_const.mul hg).mul continuous_const, by simp [ha],
    by simp [hb], fun t ht => ?_⟩
  have hat : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have e := ((hA a hat).inv.mul (H t ht)).mul (hA t ht)
  simpa only [mul_assoc] using e

/-- The rotation by an odd multiple of `π` is `-1`. -/
theorem rot_odd_mul_pi (k : ℤ) : rot ((2 * k + 1 : ℤ) * Real.pi) = -1 := by
  have h : rot ((k : ℝ) * (2 * Real.pi)) = 1 := by
    have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot_apply, Real.cos_int_mul_two_pi, hs]
  rw [show ((2 * k + 1 : ℤ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) + Real.pi by
    push_cast; ring, rot_add, h, one_mul, rot_pi]

/-- **A simple closed curve makes one turn.**  The secant directions of a continuous simple
closed curve of the upper half-plane, of any step less than the period, have frame lift `-1`. -/
theorem isFrameLiftOn_secantDir_eq_neg_one {c : ℝ → ℍ} (hc : Continuous c)
    (hper : Function.Periodic c 1) (hinj : InjOn c (Ico 0 1)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {M : SL(2, ℝ)}
    (h : IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) 0 1 M) : M = -1 := by
  have hne : ∀ t δ : ℝ, 0 < δ → δ < 1 → c (t + δ) ≠ c t := by
    intro t δ h0 h1 e
    obtain ⟨m, hm⟩ : ∃ m : ℤ, toIcoMod one_pos 0 (t + δ) = t + δ - m :=
      ⟨toIcoDiv one_pos 0 (t + δ), by simp [toIcoMod, zsmul_eq_mul]⟩
    obtain ⟨l, hl⟩ : ∃ l : ℤ, toIcoMod one_pos 0 t = t - l :=
      ⟨toIcoDiv one_pos 0 t, by simp [toIcoMod, zsmul_eq_mul]⟩
    have i1 := toIcoMod_mem_Ico one_pos 0 (t + δ)
    have i2 := toIcoMod_mem_Ico one_pos 0 t
    rw [zero_add] at i1 i2
    have e' : toIcoMod one_pos 0 (t + δ) = toIcoMod one_pos 0 t := hinj i1 i2 (by
      rw [hm, hl, ← mul_one (m : ℝ), ← mul_one (l : ℝ), hper.sub_int_mul_eq,
        hper.sub_int_mul_eq, e])
    rw [hm, hl] at e'
    have hδ : δ = ((m - l : ℤ) : ℝ) := by push_cast; linarith
    rw [hδ] at h0 h1
    norm_cast at h0 h1
    omega
  have hT : ∀ t, c (t + 1) = (1 : SL(2, ℝ)) • c t := fun t => by rw [one_smul, hper]
  rw [isFrameLiftOn_secantDir_iff hε.le hε1 hc.continuousOn hT
    fun t _ δ hδ => hne t δ (hε.trans_le hδ.1) (by linarith [hδ.2])] at h
  -- from the half-period secants to the differences
  set w : ℝ → ℝ → ℂ := fun s t => ((c (t + 1 / 2) : ℂ) - c t) *
    ((1 - s : ℝ) * (Complex.I * (conj (c (t + 1 / 2) : ℂ) - c t)) + (s : ℝ)) with hw
  have hcC : Continuous fun t => (c t : ℂ) := UpperHalfPlane.continuous_coe.comp hc
  have hwc : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × ℝ => (c (p.2 + 1 / 2) : ℂ) := hcC.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ => (c p.2 : ℂ) := hcC.comp (by fun_prop)
    simp only [hw]
    fun_prop
  have hd : ∀ t, (c (t + 1 / 2) : ℂ) - c t ≠ 0 := fun t =>
    sub_ne_zero.2 fun e => hne t (1 / 2) (by norm_num) (by norm_num) (UpperHalfPlane.ext e)
  have hw0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, w p.1 p.2 ≠ 0 := fun p hp =>
    mul_ne_zero (hd p.2) fun e => by
      have e' := congrArg Complex.re e
      simp at e'
      rcases hp.1.1.eq_or_lt with h0 | h0
      · rw [← h0] at e'
        linarith [(c p.2).im_pos, (c (p.2 + 2⁻¹)).im_pos]
      · nlinarith [mul_nonneg (sub_nonneg.2 hp.1.2)
          (add_nonneg (c p.2).im_pos.le (c (p.2 + 2⁻¹)).im_pos.le)]
  have hw1 : ∀ s t, w s (t + 1) = w s t := fun s t => by
    simp only [hw, hper t, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, hper (t + 1 / 2)]
  have hstep := isFrameLiftOn_iff_of_homotopy (c := fun _ => c) (u := w) zero_le_one
    (hc.comp continuous_snd).continuousOn hwc.continuousOn hw0 (T := 1) (fun s _ => by
      have := hw1 s 0
      rw [zero_add] at this
      rw [show c 1 = c 0 by simpa using hper 0, this]
      exact carriesFrame_one _ _) M
  have e0 : w 0 = fun t => secantDir (c t) (c (t + 1 / 2)) := by
    funext t
    simp [hw, secantDir]
    ring
  rw [e0] at hstep
  replace h := hstep.1 h
  -- the differences are opposite at opposite times
  obtain ⟨φ, hφ, hφe⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (s := Icc (0 : ℝ) 1)
    isCompact_Icc (convex_Icc 0 1) (f := w 1)
    (hwc.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t))).continuousOn
    fun t ht => hw0 (1, t) ⟨by simp, ht⟩
  have hanti : ∀ t, w 1 (t + 1 / 2) = -w 1 t := fun t => by
    simp only [hw, show t + 1 / 2 + 1 / 2 = t + 1 by ring, hper t, sub_self]
    push_cast
    ring
  have hmem : ∀ t ∈ Icc (0 : ℝ) (1 / 2), t ∈ Icc (0 : ℝ) 1 ∧ t + 1 / 2 ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨k, hk⟩ := ContinuousLog.exists_int_of_exp_eq (s := Icc (0 : ℝ) (1 / 2))
    isPreconnected_Icc (φ := fun t => φ t + (Real.pi : ℝ) * Complex.I)
    (ψ := fun t => φ (t + 1 / 2))
    ((hφ.mono fun t ht => (hmem t ht).1).add continuousOn_const)
    (hφ.comp (by fun_prop) fun t ht => (hmem t ht).2) (fun t ht => by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ← hφe t (hmem t ht).1,
        ← hφe _ (hmem t ht).2, hanti]
      ring) (x₀ := 0) (by norm_num)
  have k0 := congrArg Complex.im (hk 0 (by norm_num))
  have k1 := congrArg Complex.im (hk (1 / 2) (by norm_num))
  have hG := isFrameLiftOn_of_continuousOn_carriesFrame (K := Icc (0 : ℝ) 1) (z := c) (v := w 1)
    (G := fun t => frame (c t) (φ t).im) ?_ (fun t ht => ?_) (γ := id) zero_le_one continuousOn_id
    fun t ht => ht
  · have hu0 : w 1 0 ≠ 0 := hw0 (1, 0) ⟨by simp, by simp⟩
    rw [h.unique zero_le_one hu0 hG]
    simp only [id, show c 1 = c 0 by simpa using hper 0, frame]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (φ 1).im / 2 = (2 * j + 1 : ℤ) * Real.pi + (φ 0).im / 2 := by
      norm_num at k0 k1
      refine ⟨-k, ?_⟩
      push_cast
      linarith
    rw [hj, rot_add, rot_odd_mul_pi]
    simp [mul_assoc]
  · exact ((continuous_trans.comp (UpperHalfPlane.continuous_re.comp hc)).continuousOn.mul
      (continuous_dil.comp_continuousOn (((UpperHalfPlane.continuous_im.comp hc).continuousOn.log
        fun p _ => (c p).im_pos.ne').div_const 2))).mul
      (continuous_rot.comp_continuousOn ((Complex.continuous_im.comp_continuousOn hφ).div_const 2))
  · refine carriesFrame_frame _ _ (Real.exp_pos (φ t).re) ?_
    rw [hφe t ht, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- A curve whose secants of the step `1` are the field of an isometry `T` commuting with a
one-parameter family of isometries through `T`: the frame lift is `T`. -/
theorem isFrameLiftOn_secantDir_orbit {G : ℝ → SL(2, ℝ)} {T : SL(2, ℝ)} (hG : Continuous G)
    (h0 : G 0 = 1) (h1 : G 1 = T) (hG1 : ∀ t, G (t + 1) = G t * T) (z : ℍ) :
    IsFrameLiftOn (fun t => G t • z) (fun t => secantDir (G t • z) (G (t + 1) • z)) 0 1 T := by
  refine ⟨G, hG, h0, h1, fun t _ => ?_⟩
  simp only [h0, one_smul, zero_add, h1]
  rw [hG1, mul_smul]
  exact carriesFrame_secantDir (G t) z (T • z)

/-- A continuous family of curves advanced by one isometry without fixed point that ends in an
orbit of a one-parameter family through it: the secant lift of the first curve is the isometry. -/
theorem isFrameLiftOn_secantDir_eq_of_family {c : ℝ → ℝ → ℍ} {G : ℝ → SL(2, ℝ)}
    {T : SL(2, ℝ)} (hT : ∀ z : ℍ, T • z ≠ z) (hc : Continuous fun p : ℝ × ℝ => c p.1 p.2)
    (hcT : ∀ s t, c s (t + 1) = T • c s t) (hG : Continuous G) (h0 : G 0 = 1) (h1 : G 1 = T)
    (hG1 : ∀ t, G (t + 1) = G t * T) {z : ℍ} (hend : c 1 = fun t => G t • z) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hinj : ∀ t δ, ε ≤ δ → δ ≤ 1 → c 0 (t + δ) ≠ c 0 t)
    {M : SL(2, ℝ)}
    (h : IsFrameLiftOn (c 0) (fun t => secantDir (c 0 t) (c 0 (t + ε))) 0 1 M) : M = T := by
  have hc0 : Continuous (c 0) := hc.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))
  rw [isFrameLiftOn_secantDir_iff hε.le hε1 hc0.continuousOn (hcT 0)
    (fun t _ δ hδ => hinj t δ hδ.1 hδ.2),
    isFrameLiftOn_secantDir_iff_of_homotopy zero_le_one hc.continuousOn (fun s _ => hcT s)
      (fun s _ t _ => by rw [hcT]; exact hT _), hend] at h
  refine h.unique zero_le_one ?_ (isFrameLiftOn_secantDir_orbit hG h0 h1 hG1 z)
  simp only [zero_add, h0, h1, one_smul]
  exact secantDir_ne_zero (hT z)

/-- The secant lift of a simple curve advanced by a translation is the translation. -/
theorem isFrameLiftOn_secantDir_eq_trans {d : ℝ → ℍ} {b ε : ℝ} (hb : b ≠ 0) (hd : Continuous d)
    (hd1 : ∀ t, d (t + 1) = trans b • d t) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hinj : ∀ t δ, ε ≤ δ → δ ≤ 1 → d (t + δ) ≠ d t) {M : SL(2, ℝ)}
    (h : IsFrameLiftOn d (fun t => secantDir (d t) (d (t + ε))) 0 1 M) : M = trans b := by
  have hT : ∀ z : ℍ, trans b • z ≠ z := fun z e => hb (by
    have := congrArg (fun w : ℍ => (w : ℂ)) e
    simpa [trans_smul_coe] using this)
  let c : ℝ → ℝ → ℍ := fun s t => UpperHalfPlane.mk
    ⟨(1 - s) * (d t).re + s * ((d 0).re + t * b),
      Real.exp ((1 - s) * Real.log (d t).im + s * Real.log (d 0).im)⟩ (Real.exp_pos _)
  have hc0 : c 0 = d := by
    funext t
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [c, Real.exp_log, (d t).im_pos]
  have hdc : Continuous fun t => (d t : ℂ) := UpperHalfPlane.continuous_coe.comp hd
  refine isFrameLiftOn_secantDir_eq_of_family (c := c) (G := fun t => trans (t * b)) (z := d 0)
    hT ?_ ?_ (continuous_trans.comp (by fun_prop)) (by simp [trans_zero]) (by simp)
    (fun t => by rw [add_mul, one_mul, trans_add]) ?_ hε hε1 (hc0 ▸ hinj) (hc0 ▸ h)
  · refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    have hre : Continuous fun p : ℝ × ℝ => (d p.2).re :=
      UpperHalfPlane.continuous_re.comp (hd.comp continuous_snd)
    have hlog : Continuous fun p : ℝ × ℝ => Real.log (d p.2).im :=
      (UpperHalfPlane.continuous_im.comp (hd.comp continuous_snd)).log fun p => (d p.2).im_pos.ne'
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((by fun_prop : Continuous fun p : ℝ × ℝ =>
          (1 - p.1) * (d p.2).re + p.1 * ((d 0).re + p.2 * b))).prodMk
        (Real.continuous_exp.comp
          ((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul hlog).add
            (continuous_fst.mul (continuous_const (y := Real.log (d 0).im))))))
      |>.congr fun p => by apply Complex.ext <;> simp [c]
  · intro s t
    have e := congrArg (fun w : ℍ => (w : ℂ)) (hd1 t)
    simp only [trans_smul_coe] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp at e1 e2
    apply UpperHalfPlane.ext
    rw [trans_smul_coe]
    apply Complex.ext
    · simp [c, e1]
      ring
    · simp [c, e2]
  · funext t
    apply UpperHalfPlane.ext
    rw [trans_smul_coe]
    apply Complex.ext <;> simp [c, Real.exp_log, (d 0).im_pos]

/-- The secant lift of a simple curve advanced by a dilation is the dilation. -/
theorem isFrameLiftOn_secantDir_eq_dil {d : ℝ → ℍ} {r ε : ℝ} (hr : r ≠ 0) (hd : Continuous d)
    (hd1 : ∀ t, d (t + 1) = dil r • d t) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hinj : ∀ t δ, ε ≤ δ → δ ≤ 1 → d (t + δ) ≠ d t) {M : SL(2, ℝ)}
    (h : IsFrameLiftOn d (fun t => secantDir (d t) (d (t + ε))) 0 1 M) : M = dil r := by
  have hT : ∀ z : ℍ, dil r • z ≠ z := fun z e => hr (by
    have e' := congrArg (fun w : ℍ => (w : ℂ).im) e
    simp only [dil_smul_coe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at e'
    have h2 : Real.exp (2 * r) = 1 := (mul_eq_right₀ z.im_pos.ne').1 e'
    rw [Real.exp_eq_one_iff] at h2
    linarith)
  -- the slope and the logarithm of the height
  let σ : ℝ → ℝ → ℝ := fun s t => (1 - s) * ((d t).re / (d t).im)
  let c : ℝ → ℝ → ℍ := fun s t => UpperHalfPlane.mk
    ⟨σ s t * Real.exp ((1 - s) * Real.log (d t).im + s * (2 * r * t)),
      Real.exp ((1 - s) * Real.log (d t).im + s * (2 * r * t))⟩ (Real.exp_pos _)
  have hc0 : c 0 = d := by
    funext t
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [c, σ, Real.exp_log, (d t).im_pos, (d t).im_pos.ne']
  refine isFrameLiftOn_secantDir_eq_of_family (c := c) (G := fun t => dil (t * r))
    (z := UpperHalfPlane.I) hT ?_ ?_ (continuous_dil.comp (by fun_prop))
    (by simp [dil_zero]) (by simp)
    (fun t => by rw [add_mul, one_mul, dil_add]) ?_ hε hε1 (hc0 ▸ hinj) (hc0 ▸ h)
  · refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    have him : Continuous fun p : ℝ × ℝ => (d p.2).im :=
      UpperHalfPlane.continuous_im.comp (hd.comp continuous_snd)
    have hre : Continuous fun p : ℝ × ℝ => (d p.2).re :=
      UpperHalfPlane.continuous_re.comp (hd.comp continuous_snd)
    have hexp : Continuous fun p : ℝ × ℝ =>
        Real.exp ((1 - p.1) * Real.log (d p.2).im + p.1 * (2 * r * p.2)) :=
      Real.continuous_exp.comp ((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
        (him.log fun p => (d p.2).im_pos.ne')).add (by fun_prop))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((((continuous_const (y := (1 : ℝ))).sub continuous_fst).mul
        (hre.div him fun p => (d p.2).im_pos.ne')).mul hexp).prodMk hexp)
      |>.congr fun p => by apply Complex.ext <;> simp [c, σ]
  · intro s t
    have e := congrArg (fun w : ℍ => (w : ℂ)) (hd1 t)
    simp only [dil_smul_coe] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e1 e2
    have he : Real.exp ((1 - s) * Real.log (d (t + 1)).im + s * (2 * r * (t + 1))) =
        Real.exp (2 * r) * Real.exp ((1 - s) * Real.log (d t).im + s * (2 * r * t)) := by
      rw [← Real.exp_add, e2, Real.log_mul (Real.exp_pos _).ne' (d t).im_pos.ne', Real.log_exp]
      ring_nf
    have hσ : σ s (t + 1) = σ s t := by
      simp only [σ, e1, e2, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    apply UpperHalfPlane.ext
    rw [dil_smul_coe]
    apply Complex.ext
    · simp only [c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        he, hσ]
      ring
    · simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        he]
  · funext t
    apply UpperHalfPlane.ext
    rw [dil_smul_coe]
    apply Complex.ext <;>
      simp only [c, σ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_I, Complex.I_re, Complex.I_im] <;> ring_nf

/-- **Simple curves advanced by an isometry have positive secant lift.**  The secant lift of a
continuous curve without double points that is advanced by an isometry `N` without fixed point is
`N` or `-N`, the one whose trace is at least `2`. -/
theorem isFrameLiftOn_secantDir_two_le_trace {c : ℝ → ℍ} {N : SL(2, ℝ)} (hc : Continuous c)
    (hN : ∀ z : ℍ, N • z ≠ z) (hc1 : ∀ t, c (t + 1) = N • c t) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hinj : ∀ t δ, ε ≤ δ → δ ≤ 1 → c (t + δ) ≠ c t) {M : SL(2, ℝ)}
    (h : IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) 0 1 M) :
    2 ≤ M 0 0 + M 1 1 := by
  obtain ⟨A, hA⟩ := exists_translation_or_dilation hN
  have hd : Continuous fun t => A⁻¹ • c t := (continuous_const_smul A⁻¹).comp hc
  have hdinj : ∀ t δ, ε ≤ δ → δ ≤ 1 → A⁻¹ • c (t + δ) ≠ A⁻¹ • c t :=
    fun t δ h1 h2 e => hinj t δ h1 h2 (MulAction.injective A⁻¹ e)
  have hdT := h.conj (A := A⁻¹) (c' := fun t => A⁻¹ • c t)
    (u' := fun t => secantDir (A⁻¹ • c t) (A⁻¹ • c (t + ε)))
    fun t _ => carriesFrame_secantDir _ _ _
  have hadd : ∀ T : SL(2, ℝ), (∀ w : ℍ, N • A • w = A • T • w) →
      ∀ t, A⁻¹ • c (t + 1) = T • A⁻¹ • c t := fun T hT t => by
    have := hT (A⁻¹ • c t)
    rw [smul_inv_smul] at this
    rw [hc1, this, inv_smul_smul]
  have htr : M 0 0 + M 1 1 = (A⁻¹ * M * A) 0 0 + (A⁻¹ * M * A) 1 1 := by
    have e : ((A⁻¹ * M * A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        (M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at e
    exact e.symm
  rw [inv_inv] at hdT
  rw [htr]
  rcases hA with ⟨b, hb, hb'⟩ | ⟨r, hr, hr'⟩
  · rw [isFrameLiftOn_secantDir_eq_trans hb hd (hadd _ hb') hε hε1 hdinj hdT]
    simp [trans_apply]
    norm_num
  · rw [isFrameLiftOn_secantDir_eq_dil hr hd (hadd _ hr') hε hε1 hdinj hdT]
    have := Real.one_le_cosh r
    rw [Real.cosh_eq] at this
    simp [dil_apply]
    linarith

end Teichmuller
