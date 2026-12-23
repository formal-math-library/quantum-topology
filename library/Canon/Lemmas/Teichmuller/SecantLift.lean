/-
Secant directions along curves of the upper half-plane and their frame lifts.
-/
import Canon.Lemmas.Teichmuller.FrameLift
import Canon.Lemmas.Teichmuller.Umlaufsatz

/-!
# Secant lifts

The matrix obtained by following the direction of a regular curve of the upper half-plane
(`Teichmuller.IsTangentLift`) can be read off without derivatives.  At the point `c t` take the
direction of the geodesic to the later point `c (t + ε)`: this *secant direction* is defined as
soon as the two points are different, it is carried to the secant direction of the moved curve
by every Möbius transformation, and for a continuously differentiable regular curve and a small
`ε` following the secant directions gives the same matrix as following the velocities.

## Main definitions

* `Teichmuller.secantDir z w`: a positive multiple of the unit vector at `z` of the geodesic
  from `z` to `w`.

## Main statements

* `Teichmuller.carriesFrame_secantDir`: Möbius transformations carry secant directions to
  secant directions.
* `Teichmuller.isFrameLiftOn_secantDir_iff_of_homotopy`: along a continuous family of curves
  `c s` with `c s (t + 1) = T • c s t` that never return to a point after the time `ε`, the
  frame lift of the secant directions does not change.
* `Teichmuller.isFrameLiftOn_secantDir_iff`: for one such curve the frame lift does not depend
  on the step `ε`.
* `Teichmuller.isFrameLiftOn_secantDir_add_one_iff`: it does not depend on the interval of
  length `1` over which the secant directions are followed.
* `Teichmuller.exists_pos_isTangentLift_iff_isFrameLiftOn_secantDir`: for a regular curve and
  every small step, the tangent lift is the frame lift of the secant directions.
-/

open UpperHalfPlane Set
open scoped MatrixGroups ComplexConjugate

namespace Teichmuller

/-- The conjugate of a point of the upper half-plane is not a point of the upper half-plane. -/
theorem conj_coe_sub_coe_ne_zero (w z : ℍ) : conj (w : ℂ) - (z : ℂ) ≠ 0 := by
  intro e
  have him := congrArg Complex.im e
  simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, Complex.zero_im] at him
  linarith [w.im_pos, z.im_pos]

/-- The **secant direction** at the point `z` of the upper half-plane towards the point `w`: a
positive multiple of the unit vector at `z` of the geodesic from `z` to `w`; it vanishes when
`w = z`. -/
noncomputable def secantDir (z w : ℍ) : ℂ :=
  Complex.I * ((w : ℂ) - z) * (conj (w : ℂ) - z)

/-- The secant direction towards a different point does not vanish. -/
theorem secantDir_ne_zero {z w : ℍ} (h : w ≠ z) : secantDir z w ≠ 0 :=
  mul_ne_zero (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.2 fun e => h (UpperHalfPlane.ext e)))
    (conj_coe_sub_coe_ne_zero w z)

/-- The real part of the secant direction. -/
theorem secantDir_re (z w : ℍ) : (secantDir z w).re = 2 * z.im * (w.re - z.re) := by
  simp only [secantDir, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  ring

/-- The imaginary part of the secant direction. -/
theorem secantDir_im (z w : ℍ) :
    (secantDir z w).im = (w.re - z.re) ^ 2 + w.im ^ 2 - z.im ^ 2 := by
  simp only [secantDir, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  ring

/-- The secant direction depends continuously on the two points. -/
theorem continuousOn_secantDir {X : Type*} [TopologicalSpace X] {f g : X → ℍ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => secantDir (f x) (g x)) s := by
  have hf' : ContinuousOn (fun x => (f x : ℂ)) s :=
    UpperHalfPlane.continuous_coe.comp_continuousOn hf
  have hg' : ContinuousOn (fun x => (g x : ℂ)) s :=
    UpperHalfPlane.continuous_coe.comp_continuousOn hg
  unfold secantDir
  exact (continuousOn_const.mul (hg'.sub hf')).mul
    ((Complex.continuous_conj.comp_continuousOn hg').sub hf')

/-- The algebra behind `carriesFrame_secantDir`: the difference of the images of two points
under a Möbius transformation of determinant one. -/
theorem moebius_sub_moebius {a b c d z w : ℂ} (hdet : a * d - b * c = 1) (hz : c * z + d ≠ 0)
    (hw : c * w + d ≠ 0) :
    (a * w + b) / (c * w + d) - (a * z + b) / (c * z + d) =
      (w - z) / ((c * w + d) * (c * z + d)) := by
  rw [div_sub_div _ _ hw hz]
  congr 1
  linear_combination (w - z) * hdet

/-- A Möbius transformation carries the secant direction at `z` towards `w` to the secant
direction at the image of `z` towards the image of `w`. -/
theorem carriesFrame_secantDir (T : SL(2, ℝ)) (z w : ℍ) :
    CarriesFrame T z (secantDir z w) (T • z) (secantDir (T • z) (T • w)) := by
  have hz := sl2_denom_ne_zero T z
  have hw := sl2_denom_ne_zero T w
  have hw' : ((T 1 0 : ℝ) : ℂ) * conj (w : ℂ) + ((T 1 1 : ℝ) : ℂ) ≠ 0 := by
    have h : conj (((T 1 0 : ℝ) : ℂ) * (w : ℂ) + ((T 1 1 : ℝ) : ℂ)) ≠ 0 := (map_ne_zero _).2 hw
    simpa using h
  have hdet : ((T 0 0 : ℝ) : ℂ) * ((T 1 1 : ℝ) : ℂ) - ((T 0 1 : ℝ) : ℂ) * ((T 1 0 : ℝ) : ℂ) =
      1 := by
    have h := sl2_det T
    exact_mod_cast h
  have hn : ((Complex.normSq (((T 1 0 : ℝ) : ℂ) * (w : ℂ) + ((T 1 1 : ℝ) : ℂ)) : ℝ) : ℂ) =
      (((T 1 0 : ℝ) : ℂ) * (w : ℂ) + ((T 1 1 : ℝ) : ℂ)) *
        (((T 1 0 : ℝ) : ℂ) * conj (w : ℂ) + ((T 1 1 : ℝ) : ℂ)) := by
    rw [← Complex.mul_conj]
    simp
  refine ⟨rfl, Complex.normSq (((T 1 0 : ℝ) : ℂ) * (w : ℂ) + ((T 1 1 : ℝ) : ℂ)),
    Complex.normSq_pos.2 hw, ?_⟩
  unfold secantDir
  rw [hn, sl2_smul_coe T z, sl2_smul_coe T w, map_div₀, map_add, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    moebius_sub_moebius hdet hz hw, moebius_sub_moebius hdet hz hw']
  rw [mul_comm ((T 1 0 : ℝ) : ℂ) (z : ℂ)] at hz
  rw [mul_comm ((T 1 0 : ℝ) : ℂ) (w : ℂ)] at hw
  rw [mul_comm ((T 1 0 : ℝ) : ℂ) (conj (w : ℂ))] at hw'
  field_simp

/-! ### Frame lifts of secant directions -/

/-- Change of base point for the secant directions: for a continuous curve `c` of the upper
half-plane with `c (t + 1) = T • c t` which is never at the same point at the times `t` and
`t + ε`, following the secant directions of step `ε` over any interval of length `1` gives the
same matrix. -/
theorem isFrameLiftOn_secantDir_add_one_iff {c : ℝ → ℍ} (hc : Continuous c) {T : SL(2, ℝ)}
    (hT : ∀ t, c (t + 1) = T • c t) {ε : ℝ} (hne : ∀ t, c (t + ε) ≠ c t) (p : ℝ)
    (M : SL(2, ℝ)) :
    IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) p (p + 1) M ↔
      IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) 0 1 M := by
  refine isFrameLiftOn_add_one_iff hc ?_ (fun t => secantDir_ne_zero (hne t)) (T := T)
    (fun t => ?_) p M
  · exact continuousOn_univ.1 (continuousOn_secantDir hc.continuousOn
      (hc.comp (by fun_prop : Continuous fun t : ℝ => t + ε)).continuousOn)
  · have h := carriesFrame_secantDir T (c t) (c (t + ε))
    rwa [← hT t, ← hT (t + ε), add_right_comm] at h

/-- Along a continuous family of curves `c s` of the upper half-plane with
`c s (t + 1) = T • c s t`, none of which is at the same point at the times `t` and `t + ε`, the
matrix obtained by following the secant directions of step `ε` does not change. -/
theorem isFrameLiftOn_secantDir_iff_of_homotopy {c : ℝ → ℝ → ℍ} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (1 + ε)))
    {T : SL(2, ℝ)} (hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, c s (t + 1) = T • c s t)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c s (t + ε) ≠ c s t) (M : SL(2, ℝ)) :
    IsFrameLiftOn (c 0) (fun t => secantDir (c 0 t) (c 0 (t + ε))) 0 1 M ↔
      IsFrameLiftOn (c 1) (fun t => secantDir (c 1 t) (c 1 (t + ε))) 0 1 M := by
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.mono (prod_mono le_rfl (Icc_subset_Icc le_rfl (by linarith)))
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => c p.1 (p.2 + ε)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + ε)) (by fun_prop) fun p hp =>
      ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine isFrameLiftOn_iff_of_homotopy (u := fun s t => secantDir (c s t) (c s (t + ε)))
    zero_le_one hc1 (continuousOn_secantDir hc1 hc2)
    (fun p hp => secantDir_ne_zero (hne p.1 hp.1 p.2 hp.2)) (T := T) (fun s hs => ?_) M
  have h := carriesFrame_secantDir T (c s 0) (c s (0 + ε))
  have e1 : (0 : ℝ) + 1 = 1 := zero_add 1
  have e2 : (0 : ℝ) + ε + 1 = 1 + ε := by ring
  rwa [← hT s hs 0, ← hT s hs (0 + ε), e1, e2] at h

/-- For a continuous curve `c` of the upper half-plane with `c (t + 1) = T • c t` which is never
at the same point at two times whose difference is between `ε` and `ε'`, following the secant
directions of step `ε` and of step `ε'` gives the same matrix. -/
theorem isFrameLiftOn_secantDir_iff {c : ℝ → ℍ} {ε ε' : ℝ} (hε : 0 ≤ ε) (hεε' : ε ≤ ε')
    (hc : ContinuousOn c (Icc 0 (1 + ε'))) {T : SL(2, ℝ)} (hT : ∀ t, c (t + 1) = T • c t)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ ∈ Icc ε ε', c (t + δ) ≠ c t) (M : SL(2, ℝ)) :
    IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) 0 1 M ↔
      IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε'))) 0 1 M := by
  have hδ : ∀ s ∈ Icc (0 : ℝ) 1, ε + s * (ε' - ε) ∈ Icc ε ε' := fun s hs =>
    ⟨by nlinarith [hs.1, sub_nonneg.2 hεε'], by nlinarith [hs.2, sub_nonneg.2 hεε']⟩
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => c p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.comp continuousOn_snd fun p hp => ⟨hp.2.1, by linarith [hp.2.2]⟩
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => c (p.2 + (ε + p.1 * (ε' - ε))))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.comp (f := fun p : ℝ × ℝ => p.2 + (ε + p.1 * (ε' - ε))) (by fun_prop) fun p hp =>
      ⟨by linarith [hp.2.1, (hδ p.1 hp.1).1], by linarith [hp.2.2, (hδ p.1 hp.1).2]⟩
  have key := isFrameLiftOn_iff_of_homotopy (c := fun _ => c)
    (u := fun s t => secantDir (c t) (c (t + (ε + s * (ε' - ε))))) zero_le_one hc1
    (continuousOn_secantDir hc1 hc2)
    (fun p hp => secantDir_ne_zero (hne p.2 hp.2 _ (hδ p.1 hp.1))) (T := T) (fun s _ => by
      have h := carriesFrame_secantDir T (c 0) (c (0 + (ε + s * (ε' - ε))))
      have e1 : (0 : ℝ) + 1 = 1 := zero_add 1
      have e2 : (0 : ℝ) + (ε + s * (ε' - ε)) + 1 = 1 + (ε + s * (ε' - ε)) := by ring
      rwa [← hT 0, ← hT (0 + (ε + s * (ε' - ε))), e1, e2] at h) M
  simpa using key

/-- For a continuously differentiable regular curve `c` of the upper half-plane with
`c (t + 1) = T • c t` and every small enough step `ε > 0`: the curve is never at the same point
at the times `t` and `t + ε`, and following the direction of the curve
(`Teichmuller.IsTangentLift`) gives the same matrix as following its secant directions of
step `ε`. -/
theorem exists_pos_isTangentLift_iff_isFrameLiftOn_secantDir {c : ℝ → ℍ}
    (hc : ContDiff ℝ 1 fun t => (c t : ℂ)) (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0)
    {T : SL(2, ℝ)} (hT : ∀ t, c (t + 1) = T • c t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ t ∈ Icc (0 : ℝ) 1, c (t + ε) ≠ c t) ∧
      ∀ M : SL(2, ℝ), IsTangentLift c M ↔
        IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) 0 1 M := by
  have hcc : Continuous c := continuous_of_coe c hc.continuous
  have hms := Umlaufsatz.continuous_meanSlope hc
  -- a step below which the mean slopes from the times of the unit interval do not vanish
  have hopen : IsOpen {p : ℝ × ℝ |
      Umlaufsatz.meanSlope (fun t => (c t : ℂ)) p.1 (p.1 + p.2) ≠ 0} :=
    isOpen_ne_fun (hms.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.1 + p.2)))
      continuous_const
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := (0 : ℝ))) hopen (by
      rintro ⟨t, δ⟩ ⟨-, hδ⟩
      have hδ' : δ = 0 := hδ
      subst hδ'
      simp only [mem_ofPred_eq, add_zero, Umlaufsatz.meanSlope_self]
      exact hreg t)
  obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  refine ⟨η / 2, half_pos hη, fun ε hε hεη => ?_⟩
  have hslope : ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ ∈ Icc (0 : ℝ) ε,
      Umlaufsatz.meanSlope (fun t => (c t : ℂ)) t (t + δ) ≠ 0 := by
    intro t ht δ hδ
    have hmem : (t, δ) ∈ U ×ˢ V := ⟨hU ht, hηV (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
      linarith [hδ.2])⟩
    exact hUV hmem
  have hsec : ∀ t δ : ℝ, (δ : ℂ) * Umlaufsatz.meanSlope (fun t => (c t : ℂ)) t (t + δ) =
      (c (t + δ) : ℂ) - (c t : ℂ) := by
    intro t δ
    have h := Umlaufsatz.sub_mul_meanSlope hc t (t + δ)
    rwa [add_sub_cancel_left] at h
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, c (t + ε) ≠ c t := by
    intro t ht e
    have h := hsec t ε
    rw [e, sub_self] at h
    exact hslope t ht ε ⟨hε.le, le_rfl⟩ ((mul_eq_zero.1 h).resolve_left hε')
  refine ⟨hne, fun M => ?_⟩
  -- the family of fields joining the velocities to the secant directions
  set u : ℝ → ℝ → ℂ := fun s t => Complex.I *
    Umlaufsatz.meanSlope (fun t => (c t : ℂ)) t (t + s * ε) *
      (conj (c (t + s * ε) : ℂ) - (c t : ℂ)) with hu
  have hucont : Continuous fun p : ℝ × ℝ => u p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × ℝ =>
        Umlaufsatz.meanSlope (fun t => (c t : ℂ)) p.2 (p.2 + p.1 * ε) :=
      hms.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.2 + p.1 * ε))
    have h2 : Continuous fun p : ℝ × ℝ => (c (p.2 + p.1 * ε) : ℂ) :=
      hc.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + p.1 * ε)
    have h3 : Continuous fun p : ℝ × ℝ => (c p.2 : ℂ) := hc.continuous.comp continuous_snd
    exact (continuous_const.mul h1).mul ((Complex.continuous_conj.comp h2).sub h3)
  have hu0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u p.1 p.2 ≠ 0 := fun p hp =>
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (hslope p.2 hp.2 _
      ⟨mul_nonneg hp.1.1 hε.le, by nlinarith [hp.1.2, hp.1.1]⟩))
      (conj_coe_sub_coe_ne_zero _ _)
  have hA : ∀ t, u 0 t = ((2 * (c t).im : ℝ) : ℂ) * deriv (fun s => (c s : ℂ)) t := by
    intro t
    have h1 : conj (c t : ℂ) - (c t : ℂ) = -(2 * ((c t).im : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp
      · simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, Complex.neg_im,
          Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_im, Complex.ofReal_re,
          Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re]
        ring
    simp only [hu, zero_mul, add_zero, Umlaufsatz.meanSlope_self]
    rw [h1]
    push_cast
    linear_combination (-2 * ((c t).im : ℂ) * deriv (fun s => (c s : ℂ)) t) * Complex.I_sq
  have hB : ∀ s t, 0 < s →
      u s t = (((s * ε)⁻¹ : ℝ) : ℂ) * secantDir (c t) (c (t + s * ε)) := by
    intro s t hs
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [hu, secantDir]
    rw [← hsec t (s * ε)]
    push_cast
    field_simp
  have hframe : ∀ s ∈ Icc (0 : ℝ) 1, CarriesFrame T (c 0) (u s 0) (c 1) (u s 1) := by
    intro s hs
    have hc1 : T • c 0 = c 1 := by rw [← hT 0, zero_add]
    rcases hs.1.eq_or_lt with rfl | hs0
    · have hda : HasDerivAt (fun s => ((T • c s : ℍ) : ℂ))
          (deriv (fun s => (c s : ℂ)) 0 /
            (((T 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((T 1 1 : ℝ) : ℂ)) ^ 2) 0 :=
        hasDerivAt_sl2_smul T c _ 0 (hc.differentiable one_ne_zero 0).hasDerivAt
      have hda' := HasDerivAt.comp_sub_const (x := (1 : ℝ)) (a := 1) (by rwa [sub_self])
      have e : (fun s => (c s : ℂ)) = fun s => ((T • c (s - 1) : ℍ) : ℂ) := by
        funext s
        rw [← hT (s - 1), sub_add_cancel]
      have hd1 : deriv (fun s => (c s : ℂ)) 1 = deriv (fun s => (c s : ℂ)) 0 /
          (((T 1 0 : ℝ) : ℂ) * (c 0 : ℂ) + ((T 1 1 : ℝ) : ℂ)) ^ 2 := by
        conv_lhs => rw [e]
        exact hda'.deriv
      have hD := sl2_denom_ne_zero T (c 0)
      have h : CarriesFrame T (c 0) (deriv (fun s => (c s : ℂ)) 0) (c 1)
          (deriv (fun s => (c s : ℂ)) 1) :=
        ⟨hc1, 1, one_pos, by rw [hd1, Complex.ofReal_one, one_mul]; field_simp⟩
      rw [hA 0, hA 1]
      exact h.pos_mul (mul_pos two_pos (c 0).im_pos) (mul_pos two_pos (c 1).im_pos)
    · rw [hB s 0 hs0, hB s 1 hs0]
      have h := carriesFrame_secantDir T (c 0) (c (0 + s * ε))
      rw [hc1, ← hT (0 + s * ε), zero_add, add_comm (s * ε) 1] at h
      rw [zero_add]
      exact h.pos_mul (inv_pos.2 (mul_pos hs0 hε)) (inv_pos.2 (mul_pos hs0 hε))
  have key := isFrameLiftOn_iff_of_homotopy (c := fun _ => c) (u := u) zero_le_one
    (hcc.comp continuous_snd).continuousOn hucont.continuousOn hu0 hframe M
  have hB1 : ∀ t, u 1 t = ((ε⁻¹ : ℝ) : ℂ) * secantDir (c t) (c (t + ε)) := by
    intro t
    have h := hB 1 t one_pos
    rwa [one_mul] at h
  rw [isTangentLift_iff_isFrameLiftOn]
  constructor
  · intro h
    have h0 : IsFrameLiftOn c (u 0) 0 1 M := h.congr (fun _ _ => rfl) fun t _ =>
      ⟨2 * (c t).im, mul_pos two_pos (c t).im_pos, hA t⟩
    refine (key.1 h0).congr (fun _ _ => rfl) fun t _ => ⟨ε, hε, ?_⟩
    rw [hB1 t]
    push_cast
    field_simp
  · intro h
    have h1 : IsFrameLiftOn c (u 1) 0 1 M := h.congr (fun _ _ => rfl) fun t _ =>
      ⟨ε⁻¹, inv_pos.2 hε, hB1 t⟩
    refine (key.2 h1).congr (fun _ _ => rfl) fun t _ =>
      ⟨(2 * (c t).im)⁻¹, inv_pos.2 (mul_pos two_pos (c t).im_pos), ?_⟩
    have hy : ((2 * (c t).im : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos (c t).im_pos).ne'
    rw [hA t, Complex.ofReal_inv, inv_mul_cancel_left₀ hy]

end Teichmuller
