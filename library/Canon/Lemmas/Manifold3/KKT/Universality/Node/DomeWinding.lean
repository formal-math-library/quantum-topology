/-
The circle-valued primitive of the dome form.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Node.DomeTubes

/-!
# The winding function of a dome

The exponential of the step across the dome, extended by `1` off the disc, is a function of
modulus one, smooth off the core, whose logarithmic differential is the dome form.  It is
homotopic off the core to the winding function of the core, so it has the same degree along
every closed curve off the core.

## Main results

* `Manifold3.KKT.Node.contDiffAt_domeWinding`: smooth off the core.
* `Manifold3.KKT.Node.angular_domeWinding`: the logarithmic differential is the dome form.
* `Manifold3.KKT.Node.degree_domeWinding_eq`: the degrees are those of the winding function of the
  core.
-/

open Set Filter Topology Clasper
open scoped ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-- The exponential of the step across the dome with top `T`, one outside the disc. -/
def domeWinding (T : ℝ) (p : ℝ × ℂ) : ℂ :=
  if ‖p.2 - 1‖ < 2 then Complex.exp (2 * Real.pi * domeStep T p * Complex.I) else 1

/-- The winding function has modulus one. -/
theorem norm_domeWinding (T : ℝ) (p : ℝ × ℂ) : ‖domeWinding T p‖ = 1 := by
  unfold domeWinding
  split_ifs
  · rw [show (2 * Real.pi * domeStep T p * Complex.I : ℂ) =
      ((2 * Real.pi * domeStep T p : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · exact norm_one

/-- The step is `0` or `1` off the dome. -/
theorem domeStep_of_offDome {T : ℝ} {p : ℝ × ℂ} (hd : ‖p.2 - 1‖ < 2) (h : OffDome T p) :
    domeStep T p = 0 ∨ domeStep T p = 1 := by
  have hw := (domeWidth_mem hd).1
  rcases lt_abs.1 (h hd) with hh | hh
  · have hq := (one_lt_div hw).2 hh
    exact Or.inr (Real.smoothTransition.one_of_one_le (by linarith))
  · have hq : (p.1 - domeHeight T p.2) / domeWidth p.2 < -1 := by
      rw [div_lt_iff₀ hw]
      linarith
    exact Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- **Off the dome the winding function is `1`.** -/
theorem domeWinding_eq_one {T : ℝ} {p : ℝ × ℂ} (h : OffDome T p) : domeWinding T p = 1 := by
  unfold domeWinding
  split_ifs with hd
  · rcases domeStep_of_offDome hd h with e | e <;> rw [e]
    · simp
    · rw [Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
  · rfl

/-- The height of the dome is continuous, as is its width. -/
theorem continuous_domeHeight_domeWidth (T : ℝ) :
    Continuous (domeHeight T) ∧ Continuous domeWidth :=
  ⟨continuous_iff_continuousAt.2 fun ζ => (contDiffAt_domeHeight T ζ).continuousAt,
    continuous_iff_continuousAt.2 fun ζ => (contDiffAt_domeWidth ζ).continuousAt⟩

/-- Off the core, points near the rim and beyond are off the dome. -/
theorem eventually_offDome (T : ℝ) {p : ℝ × ℂ} (h2 : 2 ≤ ‖p.2 - 1‖)
    (hp : ¬(‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2)) : ∀ᶠ q in 𝓝 p, OffDome T q := by
  rcases h2.eq_or_lt with e | e
  · obtain ⟨hH, hW⟩ := continuous_domeHeight_domeWidth T
    have hcW : Continuous fun q : ℝ × ℂ => domeWidth q.2 := hW.comp continuous_snd
    have hcH : Continuous fun q : ℝ × ℂ => |q.1 - domeHeight T q.2| :=
      (continuous_fst.sub (hH.comp continuous_snd)).abs
    have hr : 194 / 100 ≤ ‖p.2 - 1‖ := by rw [← e]; norm_num
    have hlt : domeWidth p.2 < |p.1 - domeHeight T p.2| := by
      rw [domeWidth_of_ge hr, domeHeight_of_ge hr, ← e]
      norm_num
      exact fun e' => hp ⟨e.symm, sub_eq_zero.1 e'⟩
    filter_upwards [(isOpen_lt hcW hcH).mem_nhds hlt] with q hq _ using hq
  · have hc : Continuous fun q : ℝ × ℂ => ‖q.2 - 1‖ :=
      (continuous_snd.sub continuous_const).norm
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds e] with q hq h2'
    exact absurd h2' (not_lt.2 (le_of_lt hq))

/-- **The winding function is smooth off the core.** -/
theorem contDiffAt_domeWinding (T : ℝ) {p : ℝ × ℂ}
    (hp : ¬(‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2)) :
    ContDiffAt ℝ ∞ (domeWinding T) p := by
  rcases lt_or_ge ‖p.2 - 1‖ 2 with h | h
  · have h1 : ContDiffAt ℝ ∞ (fun q => (domeStep T q : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_domeStep T h)
    have h2 : ContDiffAt ℝ ∞
        (fun q => Complex.exp (2 * Real.pi * domeStep T q * Complex.I)) p :=
      Complex.contDiff_exp.contDiffAt.comp p ((contDiffAt_const.mul h1).mul contDiffAt_const)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_disc.mem_nhds h] with q hq
    exact if_pos hq
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_offDome T h hp] with q hq
    exact domeWinding_eq_one hq

/-- **The logarithmic differential of the winding function is the dome form.** -/
theorem angular_domeWinding (T : ℝ) {p : ℝ × ℂ}
    (hp : ¬(‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2)) (v : ℝ × ℂ) :
    (2 * Real.pi)⁻¹ *
        ((starRingEnd ℂ) (domeWinding T p) * fderiv ℝ (domeWinding T) p v).im =
      domeForm T p v := by
  rcases lt_or_ge ‖p.2 - 1‖ 2 with h | h
  · set g : ℝ × ℂ →L[ℝ] ℝ := fderiv ℝ (domeStep T) p
    have h0 : HasFDerivAt (domeStep T) g p :=
      ((contDiffAt_domeStep T h).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I))
        (Complex.exp (2 * Real.pi * domeStep T p * Complex.I) * (2 * Real.pi * Complex.I))
        (domeStep T p) := by
      have h' := (((hasDerivAt_id (domeStep T p)).ofReal_comp).const_mul
        (2 * Real.pi : ℂ)).mul_const Complex.I
      simpa using h'.cexp
    have h3 : domeWinding T =ᶠ[𝓝 p]
        (fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I)) ∘ domeStep T := by
      filter_upwards [isOpen_disc.mem_nhds h] with q hq
      exact if_pos hq
    have h4 := h1.hasFDerivAt.comp p h0
    have h2 : HasFDerivAt (domeWinding T) _ p := h4.congr_of_eventuallyEq h3
    rw [h2.fderiv, domeForm, if_pos h, domeWinding, if_pos h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]
    have hc : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * domeStep T p * Complex.I)) *
        Complex.exp (2 * Real.pi * domeStep T p * Complex.I) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal, map_ofNat]
    rw [show (starRingEnd ℂ) (Complex.exp (2 * Real.pi * domeStep T p * Complex.I)) *
        ((g v : ℂ) * (Complex.exp (2 * Real.pi * domeStep T p * Complex.I) *
          (2 * Real.pi * Complex.I))) = ((2 * Real.pi * g v : ℝ) : ℂ) * Complex.I by
      push_cast
      linear_combination (2 * Real.pi * Complex.I * (g v : ℂ)) * hc]
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    field_simp
    rfl
  · have h1 : domeWinding T =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [eventually_offDome T h hp] with q hq
      exact domeWinding_eq_one hq
    rw [h1.fderiv_eq, domeForm, if_neg (not_lt.2 h)]
    simp

/-- The height interpolating between the dome and the level of the winding function of the
core. -/
def mixedHeight (T s : ℝ) (ζ : ℂ) : ℝ :=
  (1 - s) * domeHeight T ζ + s * -(((ζ - 1) ^ 3).im / 32)

/-- The width interpolating between that of the step and that of the collapse. -/
def mixedWidth (s : ℝ) (ζ : ℂ) : ℝ :=
  (1 - s) * domeWidth ζ + s * (min 1 (2 - ‖ζ - 1‖) / 8)

/-- The homotopy from the winding function of the dome to that of the core. -/
def mixedWinding (T : ℝ) (x : ℝ × ℝ × ℂ) : Circle :=
  if ‖x.2.2 - 1‖ < 2 then Circle.exp (2 * Real.pi *
    ((1 - x.1) * Real.smoothTransition
        (((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2) +
      x.1 * max 0 (min 1 (((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2))))
  else 1

/-- The interpolating width is positive over the open disc. -/
theorem mixedWidth_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {ζ : ℂ} (h : ‖ζ - 1‖ < 2) :
    0 < mixedWidth s ζ := by
  have h1 := (domeWidth_mem h).1
  have h2 : 0 < min 1 (2 - ‖ζ - 1‖) / 8 := div_pos (lt_min one_pos (by linarith)) (by norm_num)
  unfold mixedWidth
  rcases hs.1.eq_or_lt with e | e
  · subst e
    simpa using h1
  · nlinarith [mul_pos e h2, mul_nonneg (sub_nonneg.2 hs.2) h1.le]

/-- The homotopy is continuous off the core. -/
theorem continuousOn_mixedWinding (T : ℝ) :
    ContinuousOn (mixedWinding T)
      (Icc 0 1 ×ˢ {p | ¬(‖p.2 - 1‖ = 2 ∧ p.1 = rimHeight p.2)}) := by
  rintro ⟨s, p⟩ ⟨hs, hp⟩
  obtain ⟨hH, hW⟩ := continuous_domeHeight_domeWidth T
  have hcH : Continuous fun x : ℝ × ℝ × ℂ => x.2.1 - mixedHeight T x.1 x.2.2 := by
    unfold mixedHeight
    fun_prop
  have hcW : Continuous fun x : ℝ × ℝ × ℂ => mixedWidth x.1 x.2.2 := by
    unfold mixedWidth
    fun_prop
  have hd : Continuous fun x : ℝ × ℝ × ℂ => ‖x.2.2 - 1‖ := by fun_prop
  rcases lt_trichotomy ‖p.2 - 1‖ 2 with h | h | h
  · have hw : 0 < mixedWidth s p.2 := mixedWidth_pos hs h
    have hq : ContinuousAt (fun x : ℝ × ℝ × ℂ =>
        ((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2) (s, p) :=
      ((hcH.continuousAt.div hcW.continuousAt hw.ne').add continuousAt_const).div_const _
    have hcut : ContinuousAt (fun x : ℝ × ℝ × ℂ => max 0 (min 1
        (((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2))) (s, p) :=
      continuousAt_const.max (continuousAt_const.min hq)
    have hstep : ContinuousAt (fun x : ℝ × ℝ × ℂ => Real.smoothTransition
        (((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2)) (s, p) :=
      Real.smoothTransition.continuous.continuousAt.comp hq
    have hG : ContinuousAt (fun x : ℝ × ℝ × ℂ => Circle.exp (2 * Real.pi *
        ((1 - x.1) * Real.smoothTransition
            (((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2) +
          x.1 * max 0 (min 1
            (((x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 + 1) / 2))))) (s, p) :=
      Circle.exp.continuous.continuousAt.comp (continuousAt_const.mul
        (((continuousAt_const.sub continuousAt_fst).mul hstep).add
          (continuousAt_fst.mul hcut)))
    refine (hG.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt hd continuous_const).mem_nhds h] with x hx
    exact (if_pos hx).symm
  · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_ ?_
    swap
    · exact if_neg (by rw [h]; norm_num)
    have hr : 194 / 100 ≤ ‖p.2 - 1‖ := by rw [h]; norm_num
    have hlt : mixedWidth s p.2 < |p.1 - mixedHeight T s p.2| := by
      have hrim : rimHeight p.2 = -(((p.2 - 1) ^ 3).im / 32) := by
        rw [rimHeight, h]
        ring
      rw [mixedWidth, mixedHeight, domeWidth_of_ge hr, domeHeight_of_ge hr, ← hrim, h]
      norm_num
      rw [show p.1 - ((1 - s) * rimHeight p.2 + s * rimHeight p.2) = p.1 - rimHeight p.2 by ring,
        sub_eq_zero]
      exact fun e' => hp ⟨h, e'⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt hcW hcH.abs).mem_nhds hlt),
      self_mem_nhdsWithin] with x hx hx01
    show mixedWinding T x = 1
    unfold mixedWinding
    split_ifs with hd'
    swap
    · rfl
    have hw := mixedWidth_pos hx01.1 hd'
    rcases lt_abs.1 hx with hh | hh
    · have hq := (one_lt_div hw).2 hh
      rw [Real.smoothTransition.one_of_one_le (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
      rw [show 2 * Real.pi * ((1 - x.1) * 1 + x.1 * 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
    · have hq : (x.2.1 - mixedHeight T x.1 x.2.2) / mixedWidth x.1 x.2.2 < -1 := by
        rw [div_lt_iff₀ hw]
        linarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
  · refine ((continuousAt_const (y := (1 : Circle))).congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_const hd).mem_nhds h] with x hx
    exact (if_neg (not_lt.2 (le_of_lt (α := ℝ) hx))).symm

/-- The homotopy starts at the winding function of the dome. -/
theorem mixedWinding_zero (T : ℝ) (p : ℝ × ℂ) :
    (mixedWinding T (0, p) : ℂ) = domeWinding T p := by
  unfold mixedWinding domeWinding
  split_ifs with h
  · rw [Circle.coe_exp]
    simp [mixedHeight, mixedWidth, domeStep]
  · simp

/-- The homotopy ends at the winding function of the core. -/
theorem mixedWinding_one (T : ℝ) (p : ℝ × ℂ) : mixedWinding T (1, p) = coreWinding p := by
  unfold mixedWinding coreWinding wedgeCollapse
  by_cases h : ‖p.2 - 1‖ < 2
  · rw [if_pos h, if_pos (show (coreLevel p).re < 0 from sub_neg.2 h)]
    congr 1
    simp [mixedHeight, mixedWidth, coreLevel, sub_neg_eq_add, neg_sub]
  · rw [if_neg h, if_neg (show ¬(coreLevel p).re < 0 from fun e => h (sub_neg.1 e))]

/-- **The degrees of the winding function of the dome are those of the core.** -/
theorem degree_domeWinding_eq (T : ℝ) {γ : Circle → ℝ × ℂ} (hγ : Continuous γ)
    (hcore : ∀ z, ¬(‖(γ z).2 - 1‖ = 2 ∧ (γ z).1 = rimHeight (γ z).2))
    (f g : C(Circle, Circle)) (hf : ∀ z, (f z : ℂ) = domeWinding T (γ z))
    (hg : ∀ z, g z = coreWinding (γ z)) : Circle.degree f = Circle.degree g := by
  have hc : Continuous fun x : unitInterval × Circle => mixedWinding T ((x.1 : ℝ), γ x.2) :=
    (continuousOn_mixedWinding T).comp_continuous (by fun_prop) fun x => ⟨x.1.2, hcore x.2⟩
  exact Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => mixedWinding T ((x.1 : ℝ), γ x.2)
    continuous_toFun := hc
    map_zero_left := fun z => by
      refine Circle.ext ?_
      rw [hf]
      exact mixedWinding_zero T (γ z)
    map_one_left := fun z => by
      rw [hg]
      exact mixedWinding_one T (γ z) }⟩

end Manifold3.KKT.Node
