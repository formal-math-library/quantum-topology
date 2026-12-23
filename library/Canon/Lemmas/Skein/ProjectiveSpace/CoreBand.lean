/-
The Heegaard data of the model of real projective three-space and the band around its core.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.TorusVec
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Skein.Cable
import Canon.Manifold3.SolidTorusCore
import Canon.Skein.CableOf
import Canon.Skein.Framing

/-!
# The two solid tori of the model and the framed core

The solid tori `Skein.RP3.solidA` and `Skein.RP3.solidB` of real projective three-space form a
Heegaard splitting of genus one, and the circle `Skein.RP3.coreA` is a core of the first of them.
The band `Skein.RP3.coreBand` around this circle is the image of the strip `ℝ × [-1, 1]` under
`(s, u) ↦ [cos (π u / 8) e^{iπs}, sin (π u / 8) e^{iπs}]`.  Its lift
`Skein.RP3.coreVec` to the unit sphere of `ℝ⁴` is an immersion with `coreVec (s + 1, u) =
-coreVec (s, u)`, and on the strip two of its values are equal or opposite only at points with
the same `u` whose `s` differ by an integer; so the band is an embedded annulus.

## Main results

* `Skein.RP3.isHeegaardSplitting_solidA_solidB`, `Skein.RP3.isSolidTorusCore_coreA`: the
  Heegaard data.
* `Skein.RP3.isBandFamily_coreBands`: the band is a family of one band.
* `Skein.RP3.isFramingOf_coreLink`: the framed knot `Skein.RP3.coreLink` is a framing of the
  circle `Skein.RP3.coreA`.
* `Skein.RP3.isCableOf_coreCable`, `Skein.RP3.coreCable_zero`, `Skein.RP3.coreCable_one`: the
  cables of the framed knot.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-! ### The Heegaard data -/

/-- The two solid tori form a Heegaard splitting of genus one. -/
theorem isHeegaardSplitting_solidA_solidB : Manifold3.IsHeegaardSplitting 1 solidA solidB :=
  Manifold3.isHeegaardSplitting_projectiveCover.symm

/-- The circle `w = 0` is a core of the solid torus `|w| ≤ |z|`. -/
theorem isSolidTorusCore_coreA : Manifold3.IsSolidTorusCore solidA coreA :=
  Manifold3.exists_homeomorph_projectiveCover_core

/-! ### The unit vector of the band -/

/-- The unit vector `(cos (π u / 8) e^{iπs}, sin (π u / 8) e^{iπs})` over the point `(s, u)` of
the band around the circle `w = 0`. -/
def coreVec (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusVec (Real.pi / 8 * p.2) (Circle.exp (Real.pi * p.1)) (Circle.exp (Real.pi * p.1))

/-- The band is the image in projective space of its unit vector. -/
theorem coreBand_eq (p : ℝ × ℝ) : coreBand p = point (coreVec p) :=
  rfl

/-- The unit vector of the band in coordinates. -/
theorem coreVec_apply (p : ℝ × ℝ) :
    coreVec p = !₂[Real.cos (Real.pi / 8 * p.2) * Real.cos (Real.pi * p.1),
      Real.cos (Real.pi / 8 * p.2) * Real.sin (Real.pi * p.1),
      Real.sin (Real.pi / 8 * p.2) * Real.cos (Real.pi * p.1),
      Real.sin (Real.pi / 8 * p.2) * Real.sin (Real.pi * p.1)] :=
  torusVec_exp _ _ _

/-- The vector of the band is a unit vector. -/
theorem norm_coreVec (p : ℝ × ℝ) : ‖coreVec p‖ = 1 :=
  norm_torusVec _ _ _

/-- Going once along the band changes the sign of the unit vector. -/
theorem coreVec_add_one (s u : ℝ) : coreVec (s + 1, u) = -coreVec (s, u) := by
  rw [coreVec_apply, coreVec_apply]
  simp only [mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
  ext i
  fin_cases i <;> simp

/-- The unit vector of the band depends smoothly on the point of the plane. -/
theorem contDiff_coreVec : ContDiff ℝ ∞ coreVec := by
  have h : coreVec = fun p : ℝ × ℝ =>
      (!₂[Real.cos (Real.pi / 8 * p.2) * Real.cos (Real.pi * p.1),
        Real.cos (Real.pi / 8 * p.2) * Real.sin (Real.pi * p.1),
        Real.sin (Real.pi / 8 * p.2) * Real.cos (Real.pi * p.1),
        Real.sin (Real.pi / 8 * p.2) * Real.sin (Real.pi * p.1)] : EuclideanSpace ℝ (Fin 4)) :=
    funext coreVec_apply
  rw [h, contDiff_euclidean]
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The unit vector of the band is an immersion of the plane into `ℝ⁴`. -/
theorem injective_fderiv_coreVec (p : ℝ × ℝ) : Injective (fderiv ℝ coreVec p) := by
  have hfun : coreVec = fun p : ℝ × ℝ =>
      (!₂[Real.cos (Real.pi / 8 * p.2) * Real.cos (Real.pi * p.1),
        Real.cos (Real.pi / 8 * p.2) * Real.sin (Real.pi * p.1),
        Real.sin (Real.pi / 8 * p.2) * Real.cos (Real.pi * p.1),
        Real.sin (Real.pi / 8 * p.2) * Real.sin (Real.pi * p.1)] : EuclideanSpace ℝ (Fin 4)) :=
    funext coreVec_apply
  have hd : ∀ i, HasFDerivAt (fun q : ℝ × ℝ => coreVec q i)
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i ∘L fderiv ℝ coreVec p) p := fun i =>
    (hasStrictFDerivAt_euclidean.1
      (contDiff_coreVec.contDiffAt.hasStrictFDerivAt (by simp)) i).hasFDerivAt
  simp only [coreVec_apply] at hd
  have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.pi * q.1)
      (Real.pi • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul Real.pi
  have hu : HasFDerivAt (fun q : ℝ × ℝ => Real.pi / 8 * q.2)
      ((Real.pi / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd.const_mul (Real.pi / 8)
  refine (injective_iff_map_eq_zero (fderiv ℝ coreVec p)).2 fun d hd0 => ?_
  have e0 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L d) ((hd 0).unique (hu.cos.mul hs.cos))
  have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L d) ((hd 1).unique (hu.cos.mul hs.sin))
  have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L d) ((hd 2).unique (hu.sin.mul hs.cos))
  have e3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L d) ((hd 3).unique (hu.sin.mul hs.sin))
  simp only [ContinuousLinearMap.comp_apply, hd0] at e0 e1 e2 e3
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, map_zero] at e0 e1 e2 e3
  have hS := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have hθ := Real.sin_sq_add_cos_sq (Real.pi / 8 * p.2)
  have h1 : Real.pi * d.1 = 0 := by
    linear_combination
      (Real.sin (Real.pi * p.1) * Real.cos (Real.pi / 8 * p.2)) * e0 -
      (Real.cos (Real.pi * p.1) * Real.cos (Real.pi / 8 * p.2)) * e1 +
      (Real.sin (Real.pi * p.1) * Real.sin (Real.pi / 8 * p.2)) * e2 -
      (Real.cos (Real.pi * p.1) * Real.sin (Real.pi / 8 * p.2)) * e3 -
      (Real.pi * d.1 * (Real.cos (Real.pi / 8 * p.2) ^ 2 + Real.sin (Real.pi / 8 * p.2) ^ 2)) * hS -
      (Real.pi * d.1) * hθ
  have h2 : Real.pi / 8 * d.2 = 0 := by
    linear_combination
      (Real.cos (Real.pi * p.1) * Real.sin (Real.pi / 8 * p.2)) * e0 +
      (Real.sin (Real.pi * p.1) * Real.sin (Real.pi / 8 * p.2)) * e1 -
      (Real.cos (Real.pi * p.1) * Real.cos (Real.pi / 8 * p.2)) * e2 -
      (Real.sin (Real.pi * p.1) * Real.cos (Real.pi / 8 * p.2)) * e3 -
      (Real.pi / 8 * d.2 * (Real.cos (Real.pi / 8 * p.2) ^ 2 + Real.sin (Real.pi / 8 * p.2) ^ 2)) *
        hS - (Real.pi / 8 * d.2) * hθ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hpi)
    ((mul_eq_zero.1 h2).resolve_left (div_ne_zero hpi (by norm_num)))

/-- On the strip `ℝ × [-1, 1]` the unit vector of the band takes the same value only at points
with the same second coordinate whose first coordinates differ by an even integer. -/
theorem eq_of_coreVec_eq {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : coreVec (s', t') = coreVec (s, t)) : t = t' ∧ ∃ k : ℤ, s' = s + 2 * k := by
  rw [coreVec_apply, coreVec_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have hpi := Real.pi_pos
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨ht1', ht2'⟩ := abs_le.1 ht'
  have hmem : Real.pi / 8 * t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith, by nlinarith⟩
  have hmem' : Real.pi / 8 * t' ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith, by nlinarith⟩
  have hc : 0 < Real.cos (Real.pi / 8 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hc' : 0 < Real.cos (Real.pi / 8 * t') :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hP := Real.sin_sq_add_cos_sq (Real.pi * s)
  have hP' := Real.sin_sq_add_cos_sq (Real.pi * s')
  -- the two cosines of the colatitude agree
  have hsq : Real.cos (Real.pi / 8 * t') ^ 2 = Real.cos (Real.pi / 8 * t) ^ 2 := by
    linear_combination
      (Real.cos (Real.pi / 8 * t') * Real.cos (Real.pi * s') +
        Real.cos (Real.pi / 8 * t) * Real.cos (Real.pi * s)) * h0 +
      (Real.cos (Real.pi / 8 * t') * Real.sin (Real.pi * s') +
        Real.cos (Real.pi / 8 * t) * Real.sin (Real.pi * s)) * h1 -
      Real.cos (Real.pi / 8 * t') ^ 2 * hP' + Real.cos (Real.pi / 8 * t) ^ 2 * hP
  have hcc : Real.cos (Real.pi / 8 * t') = Real.cos (Real.pi / 8 * t) :=
    (sq_eq_sq₀ hc'.le hc.le).1 hsq
  -- so the two points of the circle agree
  rw [hcc] at h0 h1
  have hC : Real.cos (Real.pi * s') = Real.cos (Real.pi * s) := mul_left_cancel₀ hc.ne' h0
  have hS : Real.sin (Real.pi * s') = Real.sin (Real.pi * s) := mul_left_cancel₀ hc.ne' h1
  rw [hC] at h2
  rw [hS] at h3
  -- and the two sines of the colatitude
  have hss : Real.sin (Real.pi / 8 * t') = Real.sin (Real.pi / 8 * t) := by
    linear_combination Real.cos (Real.pi * s) * h2 + Real.sin (Real.pi * s) * h3 -
      (Real.sin (Real.pi / 8 * t') - Real.sin (Real.pi / 8 * t)) * hP
  have hθ : Real.pi / 8 * t' = Real.pi / 8 * t := Real.injOn_sin hmem' hmem hss
  refine ⟨(mul_left_cancel₀ (div_ne_zero hpi.ne' (by norm_num)) hθ).symm, ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hC hS)
  refine ⟨k, mul_left_cancel₀ hpi.ne' ?_⟩
  linear_combination hk

/-! ### The band and the framed core -/

/-- The band around the circle `w = 0` is a family of bands. -/
theorem isBandFamily_coreBands : IsBandFamily (𝓡 3) coreBands := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ coreVec :=
    contDiff_coreVec.contMDiff
  have hper : ∀ s t, coreBand (s + 1, t) = coreBand (s, t) := fun s t => by
    rw [coreBand_eq, coreBand_eq, coreVec_add_one, point_neg]
  refine ⟨fun _ => contMDiff_point_comp hsm fun p => ne_zero_of_norm_eq_one (norm_coreVec p),
    fun _ => hper, fun _ s t _ => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine injective_mfderiv_point_comp hsm norm_coreVec ?_
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_coreVec (s, t)
  · refine ⟨Subsingleton.elim i j, ?_⟩
    rcases (point_eq_point_iff_of_norm_eq_one (norm_coreVec _) (norm_coreVec _)).1 h with h1 | h1
    · obtain ⟨h2, k, hk⟩ := eq_of_coreVec_eq ht ht' h1
      exact ⟨h2, 2 * k, by rw [hk]; push_cast; ring⟩
    · rw [← coreVec_add_one] at h1
      obtain ⟨h2, k, hk⟩ := eq_of_coreVec_eq ht ht' h1
      exact ⟨h2, 2 * k + 1, by rw [hk]; push_cast; ring⟩

/-- The underlying set of the framed knot `coreLink` is the band. -/
theorem coe_coreLink : (coreLink : Set Space) = bandSet coreBands :=
  FramedLink.coe_ofSet_bandSet isBandFamily_coreBands

/-- The centre line of the band is the circle `w = 0`. -/
theorem setOf_coreBands_zero : coreA = {x | ∃ (i : Fin 1) (s : ℝ), coreBands i (s, 0) = x} := by
  have hvec : ∀ s : ℝ, coreVec (s, 0) =
      !₂[Real.cos (Real.pi * s), Real.sin (Real.pi * s), 0, 0] := fun s => by
    rw [coreVec_apply]
    simp
  ext x
  constructor
  · rintro ⟨y, ⟨hy2, hy3⟩, rfl⟩
    -- the point `(y₀, y₁)` of the unit circle is `e^{iφ}`
    set z : ℂ := ⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ with hz
    have hnorm : ‖z‖ = 1 := by
      have h := Manifold3.norm_sq_fin_four (y : EuclideanSpace ℝ (Fin 4))
      rw [mem_sphere_zero_iff_norm.1 y.2, hy2, hy3] at h
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Manifold3.norm_sq_complex_mk]
      linarith
    have hcos := Complex.norm_mul_cos_arg z
    have hsin := Complex.norm_mul_sin_arg z
    rw [hnorm, one_mul] at hcos hsin
    refine ⟨0, Complex.arg z / Real.pi, ?_⟩
    change point (coreVec (Complex.arg z / Real.pi, 0)) = _
    rw [← point_coe y]
    congr 1
    rw [hvec, mul_div_cancel₀ _ Real.pi_ne_zero, hcos, hsin]
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hy2.symm
    · exact hy3.symm
  · rintro ⟨-, s, rfl⟩
    change point (coreVec (s, 0)) ∈ coreA
    have h := point_coe ⟨coreVec (s, 0), mem_sphere_zero_iff_norm.2 (norm_coreVec _)⟩
    simp only at h
    rw [h]
    exact mem_image_of_mem _ ⟨by simp [hvec], by simp [hvec]⟩

/-- The framed knot `coreLink` is a framing of the circle `w = 0`. -/
theorem isFramingOf_coreLink : coreLink.IsFramingOf coreA :=
  ⟨inferInstance, inferInstance, 1, coreBands, isBandFamily_coreBands, coe_coreLink,
    setOf_coreBands_zero⟩

/-- The cables of the framed knot. -/
theorem isCableOf_coreCable (k : ℕ) : (coreCable k).IsCableOf k coreLink :=
  ⟨1, coreBands, isBandFamily_coreBands, coe_coreLink, rfl⟩

/-- No copies: the empty link. -/
theorem coreCable_zero : coreCable 0 = ∅ :=
  cable_zero coreBands

/-- One copy: the framed knot itself. -/
theorem coreCable_one : coreCable 1 = coreLink :=
  cable_one isBandFamily_coreBands coreLink coe_coreLink

end Skein.RP3
