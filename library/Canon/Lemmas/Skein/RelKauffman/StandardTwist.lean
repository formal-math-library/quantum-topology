/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.RelKauffman.CanonBand
import Canon.Lemmas.Skein.RelKauffman.StandardRectangles
import Canon.Lemmas.Skein.TorusChart
import Canon.Lemmas.Skein.RelKauffman.Directed

/-!
# A full turn of the twist angle of a standard rectangle is a twist of the framing

In the middle of its slab a standard band is a straight vertical ribbon through the axis of the
cylinder, turned by its twist angle.  Where the twist angle is constant, an affine chart
`Skein.RelKauffmanCylinder.twistChart` carries the flat strip of the standard pictures onto this
ribbon, and the twisted strip onto the ribbon whose twist angle makes one more full turn.

## Main results

* `Skein.RelKauffmanCylinder.isOrientedBall_twistChart`: the chart is an oriented ball.
* `Skein.RelKauffmanCylinder.isRelFramingTwist_modelArcs`: one more full turn of the twist angle
  of one standard rectangle is a positive twist of the framing.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}

/-! ### The chart -/

/-- The affine chart of the twist: the first coordinate runs upwards, at the speed `η / 64` from
the height `B + η / 2`, the second one horizontally in the direction of the angle `al - π / 2`
and the third one in the direction of the angle `al`, both at the speed `1 / 8`. -/
def twistChart (al B η : ℝ) (p : E3) : E3 :=
  !₂[p 1 / 8 * Real.sin al + p 2 / 8 * Real.cos al,
    -(p 1 / 8) * Real.cos al + p 2 / 8 * Real.sin al, B + η / 2 + p 0 * (η / 64)]

/-- The chart is smooth. -/
theorem contDiff_twistChart (al B η : ℝ) : ContDiff ℝ ∞ (twistChart al B η) := by
  have h0 : ContDiff ℝ ∞ fun p : E3 => p 0 := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ fun p : E3 => p 1 := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ ∞ fun p : E3 => p 2 := contDiff_piLp_apply 2
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((h1.div_const 8).mul contDiff_const).add ((h2.div_const 8).mul contDiff_const)
  · exact ((h1.div_const 8).neg.mul contDiff_const).add ((h2.div_const 8).mul contDiff_const)
  · exact contDiff_const.add (h0.mul contDiff_const)

/-- The derivative of the chart in the direction `v`, coordinate by coordinate. -/
theorem fderiv_twistChart_apply (al B η : ℝ) (x v : E3) :
    fderiv ℝ (twistChart al B η) x v =
      !₂[v 1 / 8 * Real.sin al + v 2 / 8 * Real.cos al,
        -(v 1 / 8) * Real.cos al + v 2 / 8 * Real.sin al, v 0 * (η / 64)] := by
  have hd : DifferentiableAt ℝ (twistChart al B η) x :=
    (contDiff_twistChart al B η).differentiable (by simp) x
  have hc : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => x k + s * v k) (v k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
  ext k
  fin_cases k
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 0
    simp only [twistChart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := (((hc 1).div_const 8).mul_const (Real.sin al)).add
      (((hc 2).div_const 8).mul_const (Real.cos al))
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 1
    simp only [twistChart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := (((hc 1).div_const 8).neg.mul_const (Real.cos al)).add
      (((hc 2).div_const 8).mul_const (Real.sin al))
    simpa using h1.unique h2
  · have h1 := TorusChart.hasDerivAt_line_apply hd v 2
    simp only [twistChart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 := ((hc 0).mul_const (η / 64)).const_add (B + η / 2)
    simpa using h1.unique h2

/-- The Jacobian determinant of the chart. -/
theorem det_fderiv_twistChart (al B η : ℝ) (x : E3) :
    (fderiv ℝ (twistChart al B η) x).det = η / 4096 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, fderiv_twistChart_apply]
  simp
  linear_combination (η / 4096) * Real.sin_sq_add_cos_sq al

/-- The chart is injective. -/
theorem twistChart_injective (al B : ℝ) {η : ℝ} (hη : 0 < η) :
    Function.Injective (twistChart al B η) := by
  intro p q h
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [twistChart, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hs := Real.sin_sq_add_cos_sq al
  ext k
  fin_cases k
  · have e : (p 0 - q 0) * (η / 64) = 0 := by linarith
    have e' := (mul_eq_zero.1 e).resolve_right (by positivity)
    change p 0 = q 0
    linarith
  · change p 1 = q 1
    linear_combination (8 * Real.sin al) * h0 - (8 * Real.cos al) * h1 - (p 1 - q 1) * hs
  · change p 2 = q 2
    linear_combination (8 * Real.cos al) * h0 + (8 * Real.sin al) * h1 - (p 2 - q 2) * hs

/-- The chart is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_twistChart (al B : ℝ) {η : ℝ} (hη : 0 < η) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (twistChart al B η) :=
  ⟨(contDiff_twistChart al B η).contMDiff, fun _ =>
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [det_fderiv_twistChart]
      positivity), (twistChart_injective al B hη).injOn⟩

/-- The image of the standard ball under the chart of a slab lies in the interior of the
cylinder. -/
theorem twistChart_mem_interior_cyl (al : ℝ) {g : ℕ} (hg : g < 2 * n) {p : E3}
    (hp : p ∈ standardBall) : twistChart al (slabLevel n g) (slabStep n) p ∈ interior cyl := by
  have hη := slabStep_pos n
  obtain ⟨p0l, p0u⟩ := abs_le.1 (hp 0)
  have h1 := sq_le_sq' (abs_le.1 (hp 1)).1 (abs_le.1 (hp 1)).2
  have h2 := sq_le_sq' (abs_le.1 (hp 2)).1 (abs_le.1 (hp 2)).2
  have hl := half_lt_slabLevel n g
  have hu := slabLevel_add_lt hg
  refine mem_interior_cyl ?_ ?_ ?_
  · have hrad : twistChart al (slabLevel n g) (slabStep n) p 0 ^ 2 +
        twistChart al (slabLevel n g) (slabStep n) p 1 ^ 2 = (p 1 ^ 2 + p 2 ^ 2) / 64 := by
      simp only [twistChart, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((p 1 ^ 2 + p 2 ^ 2) / 64) * Real.sin_sq_add_cos_sq al
    rw [hrad]
    linarith
  · simp only [twistChart, Fin.isValue, Matrix.cons_val]
    nlinarith
  · simp only [twistChart, Fin.isValue, Matrix.cons_val]
    nlinarith

/-- The chart carries the flat strip onto a straight vertical ribbon. -/
theorem twistChart_flatStrip (al B η u t : ℝ) :
    twistChart al B η (flatStrip (u, t)) =
      !₂[t * (1 / 32) * Real.sin al, -(t * (1 / 32) * Real.cos al),
        B + η * (1 / 2 + u / 64)] := by
  ext k
  fin_cases k
  · simp only [twistChart, flatStrip]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · simp only [twistChart, flatStrip]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · simp only [twistChart, flatStrip]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- The chart carries the twisted strip onto a vertical ribbon which makes one full turn. -/
theorem twistChart_twistedStrip (al B η u t : ℝ) :
    twistChart al B η (twistedStrip (u, t)) =
      !₂[t * (1 / 32) * Real.sin (al + twistAngle u),
        -(t * (1 / 32) * Real.cos (al + twistAngle u)), B + η * (1 / 2 + u / 64)] := by
  ext k
  fin_cases k
  · simp only [twistChart, twistedStrip, Real.sin_add]
    simp
    ring
  · simp only [twistChart, twistedStrip, Real.cos_add]
    simp
    ring
  · simp only [twistChart, twistedStrip]
    simp
    ring

/-! ### The standard band in the middle of its slab -/

/-- For `τ` in `[3/8, 5/8]` the standard band is a straight vertical ribbon through the axis of
the cylinder. -/
theorem canonBand_of_mid {θa θb : ℝ} {g : ℕ} {γ : ℝ → ℝ} {τ : ℝ} (h0 : 3 / 8 ≤ τ)
    (h1 : τ ≤ 5 / 8) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) =
      !₂[t * (1 / 32) * Real.sin (θa + γ τ), -(t * (1 / 32) * Real.cos (θa + γ τ)),
        slabLevel n g + slabStep n * τ] := by
  rw [canonBand_of_mem (by linarith) (by linarith), radLow_of_ge h0, radLow_of_ge (by linarith),
    canonHeight_of_mem n g (by linarith) (by linarith)]
  ext k
  fin_cases k <;> simp

/-- A full turn of the twist angle does not change the standard band. -/
theorem canonBand_add_two_pi {θa θb : ℝ} {g : ℕ} {γ γ' : ℝ → ℝ} {τ : ℝ}
    (h : γ' τ = γ τ + 2 * Real.pi) (t : ℝ) :
    canonBand θa θb w n g γ' (τ, t) = canonBand θa θb w n g γ (τ, t) := by
  simp only [canonBand, h, ← add_assoc, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- A point of a standard band which lies in the image of the standard ball under the chart of
a slab belongs to the band of this slab, in the middle of the slab. -/
theorem canonBand_eq_twistChart {θa θb al : ℝ} {g g₀ : ℕ} {γ : ℝ → ℝ} {τ t : ℝ} {q : E3}
    (hq : q ∈ standardBall)
    (h : canonBand θa θb w n g γ (τ, t) = twistChart al (slabLevel n g₀) (slabStep n) q) :
    g = g₀ ∧ τ = 1 / 2 + q 0 / 64 := by
  have hη := slabStep_pos n
  obtain ⟨q0l, q0u⟩ := abs_le.1 (hq 0)
  have hrad : twistChart al (slabLevel n g₀) (slabStep n) q 0 ^ 2 +
      twistChart al (slabLevel n g₀) (slabStep n) q 1 ^ 2 = (q 1 ^ 2 + q 2 ^ 2) / 64 := by
    simp only [twistChart, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((q 1 ^ 2 + q 2 ^ 2) / 64) * Real.sin_sq_add_cos_sq al
  have hle : (q 1 ^ 2 + q 2 ^ 2) / 64 ≤ 72 / 256 := by
    have h1 := sq_le_sq' (abs_le.1 (hq 1)).1 (abs_le.1 (hq 1)).2
    have h2 := sq_le_sq' (abs_le.1 (hq 2)).1 (abs_le.1 (hq 2)).2
    linarith
  have h2 : twistChart al (slabLevel n g₀) (slabStep n) q 2 =
      slabLevel n g₀ + slabStep n * (1 / 2 + q 0 / 64) := by
    simp only [twistChart, Fin.isValue, Matrix.cons_val]
    ring
  have hτ0 : 1 / 16 < τ := by
    by_contra hcon
    rw [not_lt] at hcon
    have e := canonBand_sq_add_sq_of_le (θa := θa) (θb := θb) (w := w) (n := n) (g := g)
      (γ := γ) hcon t
    rw [h, hrad] at e
    nlinarith
  have hτ1 : τ < 15 / 16 := by
    by_contra hcon
    rw [not_lt] at hcon
    have e := canonBand_sq_add_sq_of_ge (θa := θa) (θb := θb) (w := w) (n := n) (g := g)
      (γ := γ) hcon t
    rw [h, hrad] at e
    nlinarith
  have hh : slabLevel n g + slabStep n * τ =
      slabLevel n g₀ + slabStep n * (1 / 2 + q 0 / 64) := by
    rw [← h2, ← h, canonBand_apply_two, canonHeight_of_mem n g (by linarith) (by linarith)]
  have hg : g = g₀ := by
    rcases lt_trichotomy g g₀ with hlt | heq | hgt
    · exfalso
      have h3 := slabLevel_add_le n hlt
      nlinarith [mul_pos hη (by linarith : 0 < 3 + 1 / 2 + q 0 / 64 - τ)]
    · exact heq
    · exfalso
      have h3 := slabLevel_add_le n hgt
      nlinarith [mul_pos hη (by linarith : 0 < 3 + τ - 1 / 2 - q 0 / 64)]
  subst hg
  exact ⟨rfl, mul_left_cancel₀ hη.ne' (by linarith)⟩

/-- A twist angle with one more full turn in the middle is a twist angle. -/
theorem IsTwistAngle.add_twistAngle {θa θb : ℝ} {γ : ℝ → ℝ} (h : IsTwistAngle θa θb γ) :
    IsTwistAngle θa θb fun τ => γ τ + twistAngle (64 * (τ - 1 / 2)) := by
  obtain ⟨h1, h2, k, h3⟩ := h
  refine ⟨h1.add ?_, fun τ hτ => ?_, k + 1, fun τ hτ => ?_⟩
  · unfold twistAngle
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  · change γ τ + twistAngle (64 * (τ - 1 / 2)) = 0
    rw [h2 τ hτ, twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
      add_zero]
  · change γ τ + twistAngle (64 * (τ - 1 / 2)) = _
    rw [h3 τ hτ, twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    push_cast
    ring

/-! ### The twist -/

/-- The standard rectangle of a pair is the standard band of the smaller point of the pair. -/
theorem modelArcs_of_pairLo_eq {m : Matching n} (Γ : Fin (2 * n) → ℝ → ℝ) {j : Fin n}
    {g₀ : Fin (2 * n)} (hj : pairLo m j = g₀) (s t : ℝ) :
    modelArcs θ w m Γ j (s, t) =
      canonBand (θ g₀) (θ (m.1 g₀)) w n g₀ (Γ g₀) (-(3 / 8) + 7 / 4 * s, t) := by
  subst hj
  rfl

/-- The twisted strip lies in the standard ball where its first parameter does. -/
theorem twistedStrip_mem_standardBall {u t : ℝ} (hu : |u| ≤ 3) (ht : |t| ≤ 1) :
    twistedStrip (u, t) ∈ standardBall := by
  have h4 : |t / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  intro k
  fin_cases k
  · simpa [twistedStrip] using hu
  · have h : |t / 4 * Real.cos (twistAngle u)| ≤ 3 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (t / 4), Real.abs_cos_le_one (twistAngle u),
        abs_nonneg (Real.cos (twistAngle u))]
    simpa [twistedStrip] using h
  · have h : |t / 4 * Real.sin (twistAngle u)| ≤ 3 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (t / 4), Real.abs_sin_le_one (twistAngle u),
        abs_nonneg (Real.sin (twistAngle u))]
    simpa [twistedStrip] using h

/-- **A full turn is a twist of the framing.**  One more full turn of the twist angle of one
standard rectangle, made in the middle of its slab where the twist angle is constant, is a
positive twist of the framing: the new family of standard rectangles is obtained from the old
one by `Skein.Directed.IsRelFramingTwist`, in the chart `twistChart` of the slab. -/
theorem isRelFramingTwist_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    {g₀ : Fin (2 * n)} (hg₀ : g₀ < m.1 g₀)
    (hflat : ∃ c, ∀ τ ∈ Icc (7 / 16 : ℝ) (9 / 16), γ g₀ τ = c) :
    Directed.IsRelFramingTwist (Manifold.Orientation.euclidean 3) cyl (stdPts θ w)
      (arcSet (modelArcs θ w m γ))
      (arcSet (modelArcs θ w m
        (Function.update γ g₀ fun τ => γ g₀ τ + twistAngle (64 * (τ - 1 / 2))))) := by
  obtain ⟨c, hc⟩ := hflat
  have hη := slabStep_pos n
  obtain ⟨j₀, hj₀⟩ : ∃ j, pairLo m j = g₀ := (Classical.choose_spec (exists_pairs m)).2.2 g₀ hg₀
  -- the new twist angles
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Fin (2 * n) → ℝ → ℝ,
      γ' = Function.update γ g₀ fun τ => γ g₀ τ + twistAngle (64 * (τ - 1 / 2)) := ⟨_, rfl⟩
  rw [← hγ']
  have hγ₀ : ∀ τ, γ' g₀ τ = γ g₀ τ + twistAngle (64 * (τ - 1 / 2)) := fun τ => by
    rw [hγ', Function.update_self]
  have hγne : ∀ g, g ≠ g₀ → γ' g = γ g := fun g hg => by
    rw [hγ', Function.update_of_ne hg]
  have hγt : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ' g) := by
    intro g hg
    by_cases h : g = g₀
    · subst h
      have e : γ' g = fun τ => γ g τ + twistAngle (64 * (τ - 1 / 2)) := funext hγ₀
      rw [e]
      exact (hγ g hg).add_twistAngle
    · rw [hγne g h]
      exact hγ g hg
  -- the two bands in the middle of the slab
  have hmid : ∀ u : ℝ, |u| ≤ 3 → (3 / 8 : ℝ) ≤ 1 / 2 + u / 64 ∧ 1 / 2 + u / 64 ≤ 5 / 8 ∧
      (1 / 2 + u / 64) ∈ Icc (7 / 16 : ℝ) (9 / 16) := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hflatEq : ∀ u t : ℝ, |u| ≤ 3 →
      canonBand (θ g₀) (θ (m.1 g₀)) w n g₀ (γ g₀) (1 / 2 + u / 64, t) =
        twistChart (θ g₀ + c) (slabLevel n g₀) (slabStep n) (flatStrip (u, t)) := by
    intro u t hu
    obtain ⟨a1, a2, a3⟩ := hmid u hu
    rw [twistChart_flatStrip, canonBand_of_mid a1 a2, hc _ a3]
  have htwEq : ∀ u t : ℝ, |u| ≤ 3 →
      canonBand (θ g₀) (θ (m.1 g₀)) w n g₀ (γ' g₀) (1 / 2 + u / 64, t) =
        twistChart (θ g₀ + c) (slabLevel n g₀) (slabStep n) (twistedStrip (u, t)) := by
    intro u t hu
    obtain ⟨a1, a2, a3⟩ := hmid u hu
    have e : 64 * (1 / 2 + u / 64 - 1 / 2) = u := by ring
    rw [twistChart_twistedStrip, canonBand_of_mid a1 a2, hγ₀, hc _ a3, e, add_assoc]
  -- outside the ball nothing changes
  have key : ∀ (j : Fin n) (s t : ℝ), |t| ≤ 1 →
      modelArcs θ w m γ' j (s, t) = modelArcs θ w m γ j (s, t) ∨
        (modelArcs θ w m γ j (s, t) ∈
            twistChart (θ g₀ + c) (slabLevel n g₀) (slabStep n) '' standardBall ∧
          modelArcs θ w m γ' j (s, t) ∈
            twistChart (θ g₀ + c) (slabLevel n g₀) (slabStep n) '' standardBall) := by
    intro j s t ht
    by_cases hj : pairLo m j = g₀
    · rw [modelArcs_of_pairLo_eq γ' hj, modelArcs_of_pairLo_eq γ hj]
      have hu : -(3 / 8) + 7 / 4 * s = 1 / 2 + 64 * (-(3 / 8) + 7 / 4 * s - 1 / 2) / 64 := by
        ring
      rcases le_or_gt (64 * (-(3 / 8) + 7 / 4 * s - 1 / 2)) (-1) with h1 | h1
      · left
        refine canonBand_congr ?_ t
        rw [hγ₀, twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero,
          add_zero]
      · rcases le_or_gt 1 (64 * (-(3 / 8) + 7 / 4 * s - 1 / 2)) with h2 | h2
        · left
          refine canonBand_add_two_pi ?_ t
          rw [hγ₀, twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
        · right
          have h3 : |64 * (-(3 / 8) + 7 / 4 * s - 1 / 2)| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
          have hfl : flatStrip (64 * (-(3 / 8) + 7 / 4 * s - 1 / 2), t) ∈ standardBall := by
            intro k
            fin_cases k
            · simpa [flatStrip] using h3
            · have h : |t / 4| ≤ 3 := by
                rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                linarith
              simpa [flatStrip] using h
            · simp [flatStrip]
          rw [hu, hflatEq _ t h3, htwEq _ t h3]
          exact ⟨mem_image_of_mem _ hfl,
            mem_image_of_mem _ (twistedStrip_mem_standardBall h3 ht)⟩
    · left
      rw [modelArcs, modelArcs, hγne _ hj]
  refine ⟨isRelLink_arcSet (isRelLinkParam_modelArcs hθ m hγt),
    twistChart (θ g₀ + c) (slabLevel n g₀) (slabStep n), isOrientedBall_twistChart _ _ hη, ?_,
    ⟨0, n, fun i => i.elim0, modelArcs θ w m γ, isRelLinkParam_modelArcs hθ m hγ, ?_,
      Or.inr ⟨j₀, 1 / 2, 1 / 112, 1, by norm_num, abs_one, fun t ht s hs => ?_⟩⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact twistChart_mem_interior_cyl _ g₀.2 hp
  · ext p
    simp only [bandSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact Or.inr hp
    · rintro (⟨i, -⟩ | hp)
      · exact i.elim0
      · exact hp
  · have ht' : |t| ≤ 3 := abs_le.2 ⟨ht.1, ht.2⟩
    refine ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩
    rw [modelArcs_of_pairLo_eq γ hj₀, one_mul, ← hflatEq t s ht']
    congr 2
    ring
  · ext x
    constructor
    · rintro ⟨⟨j, s, t, hs0, hs1, ht, hx⟩, q, hq, rfl⟩
      have hK := canonBand_eq_twistChart hq hx
      have hj : pairLo m j = g₀ := Fin.ext hK.1
      rw [modelArcs_of_pairLo_eq γ hj, hK.2, hflatEq (q 0) t (hq 0)] at hx
      exact ⟨q, ⟨⟨(q 0, t), ht, twistChart_injective _ _ hη hx⟩, hq⟩, rfl⟩
    · rintro ⟨q, ⟨⟨⟨u, t⟩, ht, rfl⟩, hq⟩, rfl⟩
      have hu : |u| ≤ 3 := by simpa [flatStrip] using hq 0
      refine ⟨⟨j₀, 1 / 2 + u / 112, t, by linarith [(abs_le.1 hu).1],
        by linarith [(abs_le.1 hu).2], ht, ?_⟩, _, hq, rfl⟩
      rw [modelArcs_of_pairLo_eq γ hj₀, ← hflatEq u t hu]
      congr 2
      ring
  · ext x
    constructor
    · rintro ⟨⟨j, s, t, hs0, hs1, ht, hx⟩, q, hq, rfl⟩
      have hK := canonBand_eq_twistChart hq hx
      have hj : pairLo m j = g₀ := Fin.ext hK.1
      rw [modelArcs_of_pairLo_eq γ' hj, hK.2, htwEq (q 0) t (hq 0)] at hx
      exact ⟨q, ⟨⟨(q 0, t), ht, twistChart_injective _ _ hη hx⟩, hq⟩, rfl⟩
    · rintro ⟨q, ⟨⟨⟨u, t⟩, ht, rfl⟩, hq⟩, rfl⟩
      have hu : |u| ≤ 3 := by simpa [twistedStrip] using hq 0
      refine ⟨⟨j₀, 1 / 2 + u / 112, t, by linarith [(abs_le.1 hu).1],
        by linarith [(abs_le.1 hu).2], ht, ?_⟩, _, hq, rfl⟩
      rw [modelArcs_of_pairLo_eq γ' hj₀, ← htwEq u t hu]
      congr 2
      ring
  · ext x
    constructor
    · rintro ⟨⟨j, s, t, hs0, hs1, ht, rfl⟩, hx⟩
      rcases key j s t ht with h | h
      · exact ⟨⟨j, s, t, hs0, hs1, ht, h⟩, hx⟩
      · exact absurd h.1 hx
    · rintro ⟨⟨j, s, t, hs0, hs1, ht, rfl⟩, hx⟩
      rcases key j s t ht with h | h
      · exact ⟨⟨j, s, t, hs0, hs1, ht, h.symm⟩, hx⟩
      · exact absurd h.2 hx

end RelKauffmanCylinder

end Skein
