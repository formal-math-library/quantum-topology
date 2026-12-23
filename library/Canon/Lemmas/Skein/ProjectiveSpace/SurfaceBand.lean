/-
The bands of real projective three-space on the torus of the points `[z, w]` with `w / z` real.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.TorusVec
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bands on the torus `w / z` real

In projective space the points `[cos θ e^{iπs}, sin θ e^{iπs}]` form a torus, the set of the
points `[z, w]` with `w / z` real or infinite; it contains the circles `w = 0` (at `θ = 0`) and
`z = 0` (at `θ = π / 2`).  For `0 < c < π / 2` the map
`(s, t) ↦ [cos (c t) e^{iπs}, sin (c t) e^{iπs}]` is a band on this torus around the circle
`w = 0`: the band `Skein.RP3.coreBand` is the case `c = π / 8`.

## Main definitions and results

* `Skein.RP3.bandVec c`, `Skein.RP3.surfaceBand c`: the unit vector and the point at `(s, t)`.
* `Skein.RP3.contMDiff_surfaceBand`, `Skein.RP3.surfaceBand_add_one`,
  `Skein.RP3.injective_mfderiv_surfaceBand`, `Skein.RP3.eq_of_surfaceBand_eq`: the band is
  smooth, of period `1`, an immersion, and injective on the strip up to the period.
* `Skein.RP3.isBandFamily_surfaceBand`: it is a family of one band.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-! ### The unit vector -/

/-- The unit vector `(cos (c t) e^{iπs}, sin (c t) e^{iπs})` at `(s, t)`. -/
def bandVec (c : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusVec (c * p.2) (Circle.exp (Real.pi * p.1)) (Circle.exp (Real.pi * p.1))

/-- The coordinate `0` of the unit vector of the band at `(s, t)` is `cos (c t) cos (π s)`. -/
theorem bandVec_apply_zero (c : ℝ) (p : ℝ × ℝ) :
    bandVec c p 0 = Real.cos (c * p.2) * Real.cos (Real.pi * p.1) := by
  change Real.cos (c * p.2) * (Circle.exp (Real.pi * p.1) : ℂ).re = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The coordinate `1` of the unit vector of the band at `(s, t)` is `cos (c t) sin (π s)`. -/
theorem bandVec_apply_one (c : ℝ) (p : ℝ × ℝ) :
    bandVec c p 1 = Real.cos (c * p.2) * Real.sin (Real.pi * p.1) := by
  change Real.cos (c * p.2) * (Circle.exp (Real.pi * p.1) : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The coordinate `2` of the unit vector of the band at `(s, t)` is `sin (c t) cos (π s)`. -/
theorem bandVec_apply_two (c : ℝ) (p : ℝ × ℝ) :
    bandVec c p 2 = Real.sin (c * p.2) * Real.cos (Real.pi * p.1) := by
  change Real.sin (c * p.2) * (Circle.exp (Real.pi * p.1) : ℂ).re = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The coordinate `3` of the unit vector of the band at `(s, t)` is `sin (c t) sin (π s)`. -/
theorem bandVec_apply_three (c : ℝ) (p : ℝ × ℝ) :
    bandVec c p 3 = Real.sin (c * p.2) * Real.sin (Real.pi * p.1) := by
  change Real.sin (c * p.2) * (Circle.exp (Real.pi * p.1) : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The vector of the band is a unit vector. -/
theorem norm_bandVec (c : ℝ) (p : ℝ × ℝ) : ‖bandVec c p‖ = 1 :=
  norm_torusVec _ _ _

/-- Going once along the band changes the sign of the vector. -/
theorem bandVec_add_one (c s t : ℝ) : bandVec c (s + 1, t) = -bandVec c (s, t) := by
  have h : Circle.exp (Real.pi * (s + 1)) = -Circle.exp (Real.pi * s) := by
    ext
    simp [Circle.coe_exp, mul_add, Complex.exp_pi_mul_I]
  unfold bandVec
  rw [h, torusVec_neg]

/-- The vector of the band is a smooth function of the point of the strip. -/
theorem contDiff_bandVec (c : ℝ) : ContDiff ℝ ∞ (bandVec c) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, bandVec_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, bandVec_apply_one]
    fun_prop
  · simp only [Fin.reduceFinMk, bandVec_apply_two]
    fun_prop
  · simp only [Fin.reduceFinMk, bandVec_apply_three]
    fun_prop

/-- The derivative of the vector of the band along a vector `v` of the strip, coordinate by
coordinate. -/
theorem hasDerivAt_bandVec_apply (c : ℝ) (p v : ℝ × ℝ) (i : Fin 4) :
    HasDerivAt (fun τ : ℝ => bandVec c (p + τ • v) i) (fderiv ℝ (bandVec c) p v i) 0 := by
  have hline : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd : HasFDerivAt (bandVec c) (fderiv ℝ (bandVec c) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_bandVec c).differentiable (by simp) p).hasFDerivAt
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hline)

/-- The differential of the vector of the band is injective at every point, for `c ≠ 0`. -/
theorem injective_fderiv_bandVec {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (bandVec c) p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hθ : HasDerivAt (fun τ : ℝ => c * (p + τ • v).2) (c * v.2) 0 := by
    have h : HasDerivAt (fun τ : ℝ => c * (p.2 + τ * v.2)) (c * v.2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).const_mul c
    simpa using h
  have hα : HasDerivAt (fun τ : ℝ => Real.pi * (p + τ • v).1) (Real.pi * v.1) 0 := by
    have h : HasDerivAt (fun τ : ℝ => Real.pi * (p.1 + τ * v.1)) (Real.pi * v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul Real.pi
    simpa using h
  have h0 := (hasDerivAt_bandVec_apply c p v 0).unique (by
    simp only [bandVec_apply_zero]
    exact hθ.cos.mul hα.cos)
  have h1 := (hasDerivAt_bandVec_apply c p v 1).unique (by
    simp only [bandVec_apply_one]
    exact hθ.cos.mul hα.sin)
  have h2 := (hasDerivAt_bandVec_apply c p v 2).unique (by
    simp only [bandVec_apply_two]
    exact hθ.sin.mul hα.cos)
  have h3 := (hasDerivAt_bandVec_apply c p v 3).unique (by
    simp only [bandVec_apply_three]
    exact hθ.sin.mul hα.sin)
  rw [hv] at h0 h1 h2 h3
  simp only [PiLp.zero_apply, zero_smul, add_zero] at h0 h1 h2 h3
  have e1 := Real.sin_sq_add_cos_sq (c * p.2)
  have e2 := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have hX : c * v.2 = 0 := by
    linear_combination (Real.sin (c * p.2) * Real.cos (Real.pi * p.1)) * h0 +
      (Real.sin (c * p.2) * Real.sin (Real.pi * p.1)) * h1 -
      (Real.cos (c * p.2) * Real.cos (Real.pi * p.1)) * h2 -
      (Real.cos (c * p.2) * Real.sin (Real.pi * p.1)) * h3 -
      c * v.2 * (Real.sin (Real.pi * p.1) ^ 2 + Real.cos (Real.pi * p.1) ^ 2) * e1 -
      c * v.2 * e2
  have hY : Real.pi * v.1 = 0 := by
    linear_combination (Real.cos (c * p.2) * Real.sin (Real.pi * p.1)) * h0 -
      (Real.cos (c * p.2) * Real.cos (Real.pi * p.1)) * h1 +
      (Real.sin (c * p.2) * Real.sin (Real.pi * p.1)) * h2 -
      (Real.sin (c * p.2) * Real.cos (Real.pi * p.1)) * h3 -
      Real.pi * v.1 * (Real.sin (Real.pi * p.1) ^ 2 + Real.cos (Real.pi * p.1) ^ 2) * e1 -
      Real.pi * v.1 * e2
  exact Prod.ext ((mul_eq_zero.1 hY).resolve_left Real.pi_ne_zero)
    ((mul_eq_zero.1 hX).resolve_left hc)

/-! ### The band -/

/-- The band `(s, t) ↦ [cos (c t) e^{iπs}, sin (c t) e^{iπs}]` of projective space: it lies on
the torus of the points `[z, w]` with `w / z` real, and runs along the circle `w = 0`. -/
def surfaceBand (c : ℝ) (p : ℝ × ℝ) : Space :=
  point (bandVec c p)

/-- The band around the circle `w = 0` is the band of the torus with `c = π / 8`. -/
theorem coreBand_eq_surfaceBand : coreBand = surfaceBand (Real.pi / 8) :=
  rfl

/-- The band of the torus is smooth. -/
theorem contMDiff_surfaceBand (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (surfaceBand c) :=
  contMDiff_point_comp (contDiff_bandVec c).contMDiff
    fun p => ne_zero_of_norm_eq_one (norm_bandVec c p)

/-- The band of the torus has period `1` along its core. -/
theorem surfaceBand_add_one (c s t : ℝ) : surfaceBand c (s + 1, t) = surfaceBand c (s, t) := by
  unfold surfaceBand
  rw [bandVec_add_one, point_neg]

/-- The differential of the band of the torus is injective at every point, for `c ≠ 0`. -/
theorem injective_mfderiv_surfaceBand {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (surfaceBand c) p) := by
  refine injective_mfderiv_point_comp (contDiff_bandVec c).contMDiff (norm_bandVec c) ?_
  rw [mfderiv_eq_fderiv]
  exact injective_fderiv_bandVec hc p

/-- Two points of the strip `|t| ≤ 1` with the same image under the band of the torus, for
`0 < c < π / 2`, have the same second coordinate and first coordinates differing by an
integer. -/
theorem eq_of_surfaceBand_eq {c : ℝ} (hc : 0 < c) (hc' : c < Real.pi / 2) {s t s' t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : surfaceBand c (s, t) = surfaceBand c (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have hmem : ∀ τ : ℝ, |τ| ≤ 1 → c * τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := abs_le.1 hτ
    constructor <;> nlinarith
  have hC := Real.cos_pos_of_mem_Ioo (hmem t ht)
  have hC' := Real.cos_pos_of_mem_Ioo (hmem t' ht')
  have e := Real.sin_sq_add_cos_sq (Real.pi * s)
  have e' := Real.sin_sq_add_cos_sq (Real.pi * s')
  -- the two vectors agree up to a sign
  obtain ⟨ε, hε, hε', hvec⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ i, bandVec c (s', t') i = ε * bandVec c (s, t) i := by
    rcases (point_eq_point_iff_of_norm_eq_one (norm_bandVec c _) (norm_bandVec c _)).1 h
      with h1 | h1
    · exact ⟨1, by norm_num, Or.inl rfl, fun i => by rw [h1, one_mul]⟩
    · exact ⟨-1, by norm_num, Or.inr rfl, fun i => by rw [h1]; simp⟩
  have h0 := hvec 0
  have h1 := hvec 1
  have h2 := hvec 2
  have h3 := hvec 3
  rw [bandVec_apply_zero, bandVec_apply_zero] at h0
  rw [bandVec_apply_one, bandVec_apply_one] at h1
  rw [bandVec_apply_two, bandVec_apply_two] at h2
  rw [bandVec_apply_three, bandVec_apply_three] at h3
  simp only at h0 h1 h2 h3
  -- the cosines of the levels agree
  have hCC : Real.cos (c * t') = Real.cos (c * t) := by
    have hsq : Real.cos (c * t') ^ 2 = Real.cos (c * t) ^ 2 := by
      have : Real.cos (c * t') ^ 2 * (Real.sin (Real.pi * s') ^ 2 + Real.cos (Real.pi * s') ^ 2) =
          ε * ε * Real.cos (c * t) ^ 2 *
            (Real.sin (Real.pi * s) ^ 2 + Real.cos (Real.pi * s) ^ 2) := by
        linear_combination (Real.cos (c * t') * Real.cos (Real.pi * s') +
          ε * (Real.cos (c * t) * Real.cos (Real.pi * s))) * h0 +
          (Real.cos (c * t') * Real.sin (Real.pi * s') +
          ε * (Real.cos (c * t) * Real.sin (Real.pi * s))) * h1
      rwa [e, e', hε, mul_one, one_mul, mul_one] at this
    exact (sq_eq_sq₀ hC'.le hC.le).1 hsq
  rw [hCC] at h0 h1
  have hx : Real.cos (Real.pi * s') = ε * Real.cos (Real.pi * s) :=
    mul_left_cancel₀ hC.ne' (by linear_combination h0)
  have hy : Real.sin (Real.pi * s') = ε * Real.sin (Real.pi * s) :=
    mul_left_cancel₀ hC.ne' (by linear_combination h1)
  -- the sines of the levels agree
  have hSS : Real.sin (c * t') = Real.sin (c * t) := by
    rw [hx] at h2
    rw [hy] at h3
    linear_combination (ε * Real.cos (Real.pi * s)) * h2 + (ε * Real.sin (Real.pi * s)) * h3 +
      (Real.sin (c * t) - Real.sin (c * t')) * (Real.sin (Real.pi * s) ^ 2 +
        Real.cos (Real.pi * s) ^ 2) * hε +
      (Real.sin (c * t) - Real.sin (c * t')) * e
  have htt : t' = t :=
    mul_left_cancel₀ hc.ne' (Real.injOn_sin (Ioo_subset_Icc_self (hmem t' ht'))
      (Ioo_subset_Icc_self (hmem t ht)) hSS)
  refine ⟨htt.symm, ?_⟩
  rcases hε' with rfl | rfl
  · have hang : ((Real.pi * s' : ℝ) : Real.Angle) = ((Real.pi * s : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj (by rw [hx, one_mul]) (by rw [hy, one_mul])
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨2 * m, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    push_cast
    linear_combination hm
  · have hang : ((Real.pi * s' : ℝ) : Real.Angle) = ((Real.pi * s + Real.pi : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj (by rw [hx, Real.cos_add_pi, neg_one_mul])
        (by rw [hy, Real.sin_add_pi, neg_one_mul])
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨2 * m + 1, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    push_cast
    linear_combination hm

/-- The band of the torus is a family of one band, for `0 < c < π / 2`. -/
theorem isBandFamily_surfaceBand {c : ℝ} (hc : 0 < c) (hc' : c < Real.pi / 2) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => surfaceBand c := by
  have : BoundarylessManifold (𝓡 3) Space := Manifold3.SphereQuotient.boundarylessManifold _
  exact ⟨fun _ => contMDiff_surfaceBand c, fun _ s t => surfaceBand_add_one c s t,
    fun _ s t _ => injective_mfderiv_surfaceBand hc.ne' (s, t),
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, eq_of_surfaceBand_eq hc hc' ht ht' h⟩,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩

end Skein.RP3
