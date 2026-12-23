/-
The frame of a flat neck about the axis of three-space.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameRealisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpaceFrames

/-!
# Flat necks

Far from a zero of the form `(w, -2 y)` the lines near the plane `y = 0` run through a neck. We give
the frame in which the neck is a flat cylinder, or is stretched across the field.

## Main definitions

* `SeibergWitten.HeegaardPlug.neckFrame`: the frame of a neck.

## Main results

* `SeibergWitten.HeegaardPlug.isUnitAt_neckFrame`: it fits to the two-form of the zero.
* `SeibergWitten.HeegaardPlug.fderiv_neckPoint`: the coordinates of the neck in this frame.
* `SeibergWitten.HeegaardPlug.isLineMap_neckPoint`: they run along the field.
-/

open Complex Manifold Matrix Module Set
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The frame of a flat neck with the circumference `w`, stretched by `s`. -/
def neckFrame (w : ℝ) (s : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ![(2 * π / (w * s p)) • !₂[-p 1, p 0, 0], (s p * w / (π * (p 0 ^ 2 + p 1 ^ 2))) • !₂[0, 0, 1],
    !₂[p 0, p 1, -2 * p 2]] i

/-- The vector fields of a neck are a frame. -/
theorem isLocalFrameOn_neckFrame {w : ℝ} (hw : 0 < w) {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hs : ContDiffOn ℝ ∞ s U) (hs0 : ∀ p ∈ U, 0 < s p)
    (hU : ∀ p ∈ U, 0 < p 0 ^ 2 + p 1 ^ 2) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (V := TangentSpace (M := EuclideanSpace ℝ (Fin 3)) (𝓡 3)) (neckFrame w s) U := by
  refine isLocalFrameOn_of_det_ne_zero (fun i => ?_) fun p hp => ?_
  · have h1 (k : Fin 3) : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p k) U :=
      (contDiff_euclidean.1 contDiff_id k).contDiffOn
    have h2 {a b c : EuclideanSpace ℝ (Fin 3) → ℝ} (ha : ContDiffOn ℝ ∞ a U)
        (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U) :
        ContDiffOn ℝ ∞ (fun p => !₂[a p, b p, c p]) U :=
      contDiffOn_euclidean.2 fun k => by fin_cases k; exacts [ha, hb, hc]
    fin_cases i
    · exact (contDiffOn_const.div (contDiffOn_const.mul hs) fun p hp =>
        (mul_pos hw (hs0 p hp)).ne').smul (h2 (h1 1).neg (h1 0) contDiffOn_const)
    · exact ((hs.mul contDiffOn_const).div
        (contDiffOn_const.mul (((h1 0).pow 2).add ((h1 1).pow 2)))
        fun p hp => (mul_pos Real.pi_pos (hU p hp)).ne').smul contDiffOn_const
    · exact h2 (h1 0) (h1 1) (contDiffOn_const.mul (h1 2))
  · have h1 := hU p hp
    have h2 := hs0 p hp
    have h3 : (Matrix.of fun i j => neckFrame w s i p j).det = 2 := by
      simp [det_fin_three, neckFrame]
      field_simp
      ring
    rw [h3]
    exact two_ne_zero

/-- The one-form that is one in the direction of a neck and zero across it. -/
theorem oneForm_neckFrame {w : ℝ} {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    {η : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : ∀ X : EuclideanSpace ℝ (Fin 3),
      η p (fun _ => X) = ((p 0 ^ 2 + p 1 ^ 2)⁻¹ • ![p 0, p 1, 0]) ⬝ᵥ X.ofLp) :
    (fun k => η p fun _ => neckFrame w s k p) = ![0, 0, 1] := by
  funext k
  rw [hη]
  fin_cases k
  · simp [neckFrame]
    ring
  · simp [neckFrame]
  · simp [neckFrame]
    field_simp

/-- A neck fits to the two-form and the one-form of a flat zero. -/
theorem isUnitAt_neckFrame {w : ℝ} (hw : 0 < w) {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hs0 : 0 < s p) (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    {α η : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : (fun j : Fin 3 => extDeriv (𝓡 3) α p ![EuclideanSpace.single (j + 1) (1 : ℝ),
      EuclideanSpace.single (j + 2) (1 : ℝ)]) = ![p 0 / 2, p 1 / 2, -p 2])
    (hη : (fun k => η p fun _ => neckFrame w s k p) = ![0, 0, 1]) :
    IsUnitAt α η (neckFrame w s) p := by
  have h1 (j k : Fin 3) : extDeriv (𝓡 3) α p ![neckFrame w s j p, neckFrame w s k p] =
      ![p 0 / 2, p 1 / 2, -p 2] ⬝ᵥ ((neckFrame w s j p).ofLp ⨯₃ (neckFrame w s k p).ofLp) :=
    (twoForm_apply (extDeriv (𝓡 3) α p) _ _).trans (congrArg (· ⬝ᵥ _) hα)
  have h2 : (fun k => extDeriv (𝓡 3) α p ![neckFrame w s (k + 1) p, neckFrame w s (k + 2) p]) =
      ![0, 0, 1] := by
    funext k
    rw [h1]
    fin_cases k
    · simp [neckFrame, cross_apply]
      ring
    · simp [neckFrame, cross_apply]
      ring
    · simp [neckFrame, cross_apply]
      field_simp
  refine ⟨fun a b => ?_, ?_⟩
  · rw [hη, ← h2]
    exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) α p)
      (fun k => neckFrame w s k p) a b
  · rw [hη]
    simp

/-- The points of the neck in coordinates. -/
theorem neckPoint_eq (w : ℝ) (R : ℝ → ℝ) (q : ℂ × ℝ) : neckPoint w R q =
    !₂[R q.2 * Real.cos (2 * π * q.1.re / w), R q.2 * Real.sin (2 * π * q.1.re / w),
      w * q.1.im / (π * R q.2 ^ 2)] := by
  have h1 : exp (2 * π * q.1.re / w * Complex.I) =
      exp ((2 * π * q.1.re / w : ℝ) * Complex.I) := by push_cast; rfl
  simp only [neckPoint, spacePoint, h1, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]

/-- The distance of the points of the neck from the axis. -/
theorem neckPoint_sq_add_sq (w : ℝ) (R : ℝ → ℝ) (q : ℂ × ℝ) :
    neckPoint w R q 0 ^ 2 + neckPoint w R q 1 ^ 2 = R q.2 ^ 2 := by
  simp only [neckPoint_eq, cons_val_zero, cons_val_one]
  linear_combination R q.2 ^ 2 * Real.sin_sq_add_cos_sq (2 * π * q.1.re / w)

/-- The coordinates of a neck are smooth. -/
theorem contDiff_neckPoint (w : ℝ) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (h0 : ∀ t, R t ≠ 0) :
    ContDiff ℝ ∞ (neckPoint w R) := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => R q.2 := hR.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := reCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := imCLM.contDiff.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ fun q : ℂ × ℝ => 2 * π * q.1.re / w :=
    (contDiff_const.mul h2).div_const w
  rw [funext (neckPoint_eq w R)]
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact h1.mul h4.cos
  · exact h1.mul h4.sin
  · exact (contDiff_const.mul h3).div (contDiff_const.mul (h1.pow 2)) fun q =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (h0 _))

/-- The differential of the coordinates of a neck. -/
theorem fderiv_neckPoint {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {q : ℂ × ℝ} (hs : 0 < s (neckPoint w (fun t => ρ * Real.exp t) q)) (v : ℂ × ℝ) :
    fderiv ℝ (neckPoint w fun t => ρ * Real.exp t) q v =
      ∑ k, ![s (neckPoint w (fun t => ρ * Real.exp t) q) * v.1.re,
        v.1.im / s (neckPoint w (fun t => ρ * Real.exp t) q), v.2] k •
          neckFrame w s k (neckPoint w (fun t => ρ * Real.exp t) q) := by
  set R : ℝ → ℝ := fun t => ρ * Real.exp t
  have hR (t : ℝ) : R t ≠ 0 := (mul_pos hρ (Real.exp_pos t)).ne'
  have hRd (t : ℝ) : HasDerivAt R (R t) t := (Real.hasDerivAt_exp t).const_mul ρ
  have hn : ContDiff ℝ ∞ (neckPoint w R) :=
    contDiff_neckPoint w (contDiff_const.mul Real.contDiff_exp) hR
  have h1 (k : Fin 3) : HasDerivAt (fun a : ℝ => neckPoint w R (q + a • v) k)
      (fderiv ℝ (neckPoint w R) q v k) 0 := by
    have h2 : HasDerivAt (fun a : ℝ => q + a • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h3 : HasFDerivAt (neckPoint w R) (fderiv ℝ (neckPoint w R) q) (q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hn.differentiable (by simp) q).hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h3.comp_hasDerivAt (0 : ℝ) h2)
  have h2 (x y : ℝ) : HasDerivAt (fun a : ℝ => x + a * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have h3 : HasDerivAt (fun a : ℝ => R (q.2 + a * v.2)) (R q.2 * v.2) 0 := by
    have h4 := hRd (q.2 + 0 * v.2)
    rw [zero_mul, add_zero] at h4
    exact HasDerivAt.comp (h₂ := R) 0 (by simpa using hRd q.2) (h2 q.2 v.2)
  have h4 : HasDerivAt (fun a : ℝ => 2 * π * (q.1.re + a * v.1.re) / w) (2 * π * v.1.re / w) 0 :=
    ((h2 _ _).const_mul (2 * π)).div_const w
  have h5 := h3.mul h4.cos
  have h6 := h3.mul h4.sin
  have h7 := ((h2 q.1.im v.1.im).const_mul w).div ((h3.pow 2).const_mul π)
    (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hR _)))
  have h8 (a : ℝ) : neckPoint w R (q + a • v) =
      !₂[R (q.2 + a * v.2) * Real.cos (2 * π * (q.1.re + a * v.1.re) / w),
        R (q.2 + a * v.2) * Real.sin (2 * π * (q.1.re + a * v.1.re) / w),
        w * (q.1.im + a * v.1.im) / (π * R (q.2 + a * v.2) ^ 2)] := by
    simp [neckPoint_eq]
  simp only [h8] at h1
  have h9 := neckPoint_sq_add_sq w R q
  have h10 : neckPoint w R q 0 = R q.2 * Real.cos (2 * π * q.1.re / w) := by simp [neckPoint_eq]
  have h11 : neckPoint w R q 1 = R q.2 * Real.sin (2 * π * q.1.re / w) := by simp [neckPoint_eq]
  have h12 : neckPoint w R q 2 = w * q.1.im / (π * R q.2 ^ 2) := by simp [neckPoint_eq]
  have h13 := hR q.2
  have hw' := hw.ne'
  have hs' := hs.ne'
  ext k
  fin_cases k
  · refine (h1 0).unique h5 |>.trans ?_
    simp [Fin.sum_univ_three, neckFrame, h10, h11]
    field_simp
    ring
  · refine (h1 1).unique h6 |>.trans ?_
    simp [Fin.sum_univ_three, neckFrame, h10, h11]
    field_simp
    ring
  · refine (h1 2).unique h7 |>.trans ?_
    simp [Fin.sum_univ_three, neckFrame, h9, h12]
    field_simp
    ring

/-- The coordinates of the neck run along the field, if the lengths are those of the neck. -/
theorem isLineMap_neckPoint {H : ExactField (Manifold.Orientation.euclidean 3)}
    {η : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ} {w ρ : ℝ}
    (hw : 0 < w) (hρ : 0 < ρ) {s : EuclideanSpace ℝ (Fin 3) → ℝ} {q : ℂ × ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : neckPoint w (fun t => ρ * Real.exp t) q = p)
    (hs : 0 < s p) (hH : HasSameLengths H.frame (neckFrame w s) p)
    (hη : IsUnitAt H.form η H.frame p) (hη' : IsUnitAt H.form η (neckFrame w s) p)
    (hηn : (fun k => η p fun _ => neckFrame w s k p) = ![0, 0, 1]) :
    H.IsLineMap 1 (s p ^ 2 * Complex.I) (neckPoint w fun t => ρ * Real.exp t) q := by
  have hp0 : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rw [← hp, neckPoint_sq_add_sq]
    exact pow_pos (mul_pos hρ (Real.exp_pos _)) 2
  have hn : ContDiff ℝ ∞ (neckPoint w fun t => ρ * Real.exp t) :=
    contDiff_neckPoint w (contDiff_const.mul Real.contDiff_exp)
      fun t => (mul_pos hρ (Real.exp_pos t)).ne'
  have h1 (v : ℂ × ℝ) : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (neckPoint w fun t => ρ * Real.exp t) q v =
      ∑ k, ![s p * v.1.re, v.1.im / s p, v.2] k • neckFrame w s k p := by
    subst hp
    rw [mfderiv_eq_fderiv]
    exact fderiv_neckPoint hw hρ hs v
  have hf := isLocalFrameOn_neckFrame hw (U := {p}) (s := s)
    (fun x hx => by rw [mem_singleton_iff.1 hx]; exact contDiffWithinAt_singleton)
    (fun x hx => by rwa [mem_singleton_iff.1 hx]) fun x hx => by rwa [mem_singleton_iff.1 hx]
  have h2 := hH.sum_form_smul H.isFrame (mem_univ p) hf (mem_singleton p) (η := η)
  have h3 : TurnsTo η H.frame p (∑ k, ![s p, 0, 0] k • neckFrame w s k p)
      (∑ k, ![0, s p, 0] k • neckFrame w s k p) := by
    have h4 : ![0, 0, 1] ⨯₃ ![s p, 0, 0] = ![0, s p, 0] := by simp [cross_apply]
    refine hH.symm.turnsTo hf (mem_singleton p) H.isFrame (mem_univ p) hη' hη ⟨_, rfl, ?_⟩
    rw [hηn, h4]
    rfl
  have h4 (x y : ℝ) (v : ℂ × ℝ) (hv : ![s p * v.1.re, v.1.im / s p, v.2] = ![x, y, 0]) :
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (neckPoint w fun t => ρ * Real.exp t) q v =
        ∑ k, ![x, y, 0] k • neckFrame w s k p := by
    rw [h1, hv]
  refine ⟨hn.contMDiff.contMDiffAt, ?_, ?_, ?_, ?_⟩
  · rw [hp, hη.field_eq]
    exact hη.dotProduct_self
  · rw [h1, one_smul, hp, hη.field_eq]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h2.symm
    refine congrArg (fun c : ℝ => c • neckFrame w s k p) (Eq.trans ?_ (congrFun hηn k).symm)
    simp
  · intro D
    obtain ⟨b, hb, hb'⟩ := h3
    have h5 : D 1 = (0, H.vector b p) :=
      congrArg (Prod.mk (0 : ℝ)) ((h4 (s p) 0 _ (by simp)).trans hb)
    have h6 : D (s p ^ 2 * Complex.I) = (0, H.vector (H.field p ⨯₃ b) p) := by
      refine congrArg (Prod.mk (0 : ℝ)) ((h4 0 (s p) _ ?_).trans (hb'.trans ?_))
      · have h7 : ((s p : ℂ) ^ 2 * Complex.I).re = 0 ∧
            ((s p : ℂ) ^ 2 * Complex.I).im = s p ^ 2 := by
          rw [← ofReal_pow, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
          exact ⟨mul_zero _, mul_one _⟩
        rw [h7.1, h7.2, mul_zero, sq, mul_div_cancel_right₀ _ hs.ne']
      · rw [hη.field_eq]
        rfl
    have h7 : H.field p ⬝ᵥ b = 0 := by
      rw [hη.field_eq, ← form_sum_smul, ← hb]
      refine (form_sum_smul η (neckFrame w s) p ![s p, 0, 0]).trans ?_
      rw [hηn]
      simp
    rw [h5, h6, hp]
    refine (H.leftMul_eq p _).trans (Prod.ext ?_ ?_)
    · change -(H.field p ⬝ᵥ H.coord p (H.vector b p)) = 0
      rw [H.coord_vector, h7, neg_zero]
    · change H.vector ((0 : ℝ) • H.field p + H.field p ⨯₃ H.coord p (H.vector b p)) p = _
      rw [H.coord_vector, zero_smul, zero_add]
  · rw [h4 (s p) 0 _ (by simp), h4 0 (s p)⁻¹ _ (by simp), hp]
    refine (hη'.extDeriv_apply _ _).trans ?_
    rw [hηn]
    simp [cross_apply, hs.ne']

end SeibergWitten.HeegaardPlug
