/-
Moving a germ of the plane which keeps both half planes to the identity.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# Germs which keep the half planes

A germ at the origin of an orientation-preserving diffeomorphism of the plane which keeps the real
line and both half planes and takes the vertical direction to itself is joined to the identity by
linear interpolation, all the steps having the same properties.  The isotopy extension for germs
makes this a compactly supported isotopy of the plane, so two discs of a sphere which keep both
hemispheres differ near their centres by an isotopy of marked surfaces keeping the hemispheres.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_supportedFamily_germ`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- **A germ which keeps the half planes is the end of a supported isotopy** which keeps them,
fixes the origin and keeps the upward direction there. -/
theorem exists_supportedFamily_germ {φ : ℂ → ℂ} {W O : Set ℂ} (hW : IsOpen W) (h0W : (0 : ℂ) ∈ W)
    (hφ : ContDiffOn ℝ ∞ φ W) (hφ0 : φ 0 = 0)
    (hside : ∀ y ∈ W, SignType.sign (φ y).im = SignType.sign y.im)
    (hdet : 0 < (fderiv ℝ φ 0).det)
    (hI : ∃ d : ℝ, 0 < d ∧ fderiv ℝ φ 0 Complex.I = d • Complex.I) (hO : IsOpen O)
    (h0O : (0 : ℂ) ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t x, SignType.sign (Θ t x).im = SignType.sign x.im) ∧ (∀ t, Θ t 0 = 0) ∧
      (∀ t, ∃ c : ℝ, 0 < c ∧ fderiv ℝ (Θ t) 0 Complex.I = c • Complex.I) ∧
      ∀ᶠ y in 𝓝 (0 : ℂ), Θ 1 y = φ y := by
  obtain ⟨d, hd, hI⟩ := hI
  have hdφ : DifferentiableAt ℝ φ 0 :=
    (hφ.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)
  set L := fderiv ℝ φ 0 with hL
  have hreal : (L 1).im = 0 := by
    have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
    have h1 := (Complex.imCLM.hasFDerivAt.comp _ hdφ.hasFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) hr (by simp)
    have h2 : (fun t : ℝ => (φ t).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [(Complex.continuous_ofReal.tendsto' (0 : ℝ) 0 (by simp)).eventually
        (hW.mem_nhds h0W)] with t ht
      simpa using hside t ht
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  set a := (L 1).re with ha
  have hL1 : L 1 = (a : ℂ) := Complex.ext (by simp [ha]) (by simpa using hreal)
  have hLz : ∀ z : ℂ, L z = (a * z.re : ℝ) + (d * z.im : ℝ) * Complex.I := fun z => by
    have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [this, map_add, map_smul, map_smul, hI, hL1]
    simp [Complex.real_smul]
    ring
  have hapos : 0 < a := by
    have e : L.det = a * d := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hLz]
    rw [e] at hdet
    exact pos_of_mul_pos_left hdet hd.le
  let f : ℝ → ℂ → ℂ := fun s y => y + s • (φ y - y)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => φ p.2) (univ ×ˢ W) :=
      hφ.comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact contDiff_snd.contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hsnd.sub contDiff_snd.contDiffOn))
  have him : ∀ s y, (f s y).im = (1 - s) * y.im + s * (φ y).im := fun s y => by
    simp [f]
    ring
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, (f r y).im = 0 ↔ y.im = 0 := fun r hr y hy => by
    have hs := hside y hy
    rw [him]
    rcases lt_trichotomy y.im 0 with h | h | h
    · rw [sign_neg h] at hs
      have hn := sign_eq_neg_one_iff.1 hs
      refine iff_of_false (ne_of_lt ?_) h.ne
      rcases hr.1.eq_or_lt with rfl | hr0
      · simpa using h
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr.2) h.le, mul_neg_of_pos_of_neg hr0 hn]
    · rw [h, sign_zero, sign_eq_zero_iff] at hs
      simp [h, hs]
    · rw [sign_pos h] at hs
      have hn := sign_eq_one_iff.1 hs
      refine iff_of_false (ne_of_gt ?_) h.ne'
      rcases hr.1.eq_or_lt with rfl | hr0
      · simpa using h
      · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) h.le, mul_pos hr0 hn]
  have hfd : ∀ s, HasFDerivAt (f s) (ContinuousLinearMap.id ℝ ℂ + s • (L -
      ContinuousLinearMap.id ℝ ℂ)) 0 := fun s =>
    (hasFDerivAt_id (0 : ℂ)).add ((hdφ.hasFDerivAt.sub (hasFDerivAt_id (0 : ℂ))).const_smul s)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Set ℂ), Bijective (fderiv ℝ (f s) y) := by
    rintro s ⟨hs0, hs1⟩ y rfl
    rw [(hfd s).fderiv]
    have hA : 0 < 1 - s + s * a := by
      rcases hs0.eq_or_lt with rfl | hs
      · simp
      · nlinarith
    have hD : 0 < 1 - s + s * d := by
      rcases hs0.eq_or_lt with rfl | hs
      · simp
      · nlinarith
    have he : ∀ z : ℂ, (ContinuousLinearMap.id ℝ ℂ + s • (L - ContinuousLinearMap.id ℝ ℂ)) z =
        ((1 - s + s * a) * z.re : ℝ) + ((1 - s + s * d) * z.im : ℝ) * Complex.I := fun z => by
      rw [add_apply, smul_apply,
        sub_apply, ContinuousLinearMap.id_apply, hLz]
      apply Complex.ext <;> simp <;> ring
    refine ⟨fun z w h => ?_, fun w => ⟨((w.re / (1 - s + s * a) : ℝ) : ℂ) +
      ((w.im / (1 - s + s * d) : ℝ) : ℂ) * Complex.I, ?_⟩⟩
    · rw [he, he] at h
      refine Complex.ext (mul_left_cancel₀ hA.ne' ?_) (mul_left_cancel₀ hD.ne' ?_)
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
    · rw [he]
      generalize hx : w.re / (1 - s + s * a) = x
      generalize hy : w.im / (1 - s + s * d) = y
      rw [div_eq_iff hA.ne'] at hx
      rw [div_eq_iff hD.ne'] at hy
      apply Complex.ext <;> simp [hx, hy] <;> ring
  obtain ⟨Θ, τ, hΘ, hsides, -, -, -, hτ1, hτI, hnear⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (K := {0}) isCompact_singleton hW
      (by simpa using h0W) hf (fun y _ => by simp [f]) hO isOpen_empty
      (fun _ y hy => hy.1.elim) (fun _ _ => Set.injOn_singleton _ _) hder
      (fun s _ y hy => Or.inl (by rw [mem_singleton_iff.1 hy]; simpa [f, hφ0] using h0O))
  rw [nhdsSet_singleton] at hnear
  refine ⟨Θ, hΘ, fun t x => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · have hn : ‖Complex.imCLM‖ ≤ 1 :=
      Complex.imCLM.opNorm_le_bound zero_le_one fun z => by simpa using Complex.abs_im_le_norm z
    have h := hsides Complex.imCLM 0 Complex.I (by simp) (by simpa using hn) hline t x
    simpa using h
  · simpa [f, hφ0] using hnear.self_of_nhds t
  · refine ⟨1 - τ t + τ t * d, ?_, ?_⟩
    · rcases (hτI t).1.eq_or_lt with h | h
      · simp [← h]
      · nlinarith [(hτI t).2]
    · have e : fderiv ℝ (Θ t) 0 = fderiv ℝ (f (τ t)) 0 :=
        Filter.EventuallyEq.fderiv_eq (hnear.mono fun y hy => hy t)
      rw [e, (hfd _).fderiv, add_apply, smul_apply,
        sub_apply, ContinuousLinearMap.id_apply, hI]
      simp [Complex.real_smul]
      ring
  · filter_upwards [hnear] with y hy
    rw [hy 1, hτ1]
    simp [f]

end FarTopology.ConformalBlocks.Skein

end
