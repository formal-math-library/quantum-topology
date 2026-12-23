/-
Stereographic coordinates of the sphere centred at points of the equator.
-/
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereRelations

/-!
# Stereographic coordinates centred on the equator

For a point `q(α)` of the equator the stereographic projection from its antipode identifies the
plane with the sphere less that antipode, preserving orientation: the equator becomes the real
axis in the direction of growing angle and the rays pointing north become upward.  The rotations
about `q(α)` become multiplications by unit numbers, and the coordinates centred at two points
differ by a real Möbius map.

## Main definitions and results

* `BordismB.MarkedSurface.equatorChart α`, `BordismB.MarkedSurface.equatorCoord α`: the chart and
  its inverse.
* `BordismB.MarkedSurface.equatorTurn_equatorChart`: turns about the centre.
* `BordismB.MarkedSurface.equatorMobius k`: the change of centre;
  `BordismB.MarkedSurface.equatorChart_add`: it changes the centre.
* `BordismB.MarkedSurface.exists_mfderiv_equatorChart_I`: upward is north on the real axis.
* `BordismB.MarkedSurface.isMarkedDiffeo_of_charts`: a diffeomorphism whose derivatives in such
  coordinates keep upward at the standard points is one of the standard marked sphere.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Metric

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

open Surface.CircleDomain (planeEquiv planeEquiv_zero)

/-- The imaginary part is the second coordinate in the plane. -/
theorem planeEquiv_one (z : ℂ) : planeEquiv z 1 = z.im := by
  simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

/-- The rotation which carries `(0, 0, 1)` to the point of the equator at the angle `α`. -/
def chartIso (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Surface.coordCycle.symm.trans (Surface.equatorFrame α).symm

/-- The rotation in coordinates. -/
theorem chartIso_apply (α : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    chartIso α a = !₂[a 1, Real.cos α * a 2 - Real.sin α * a 0,
      Real.sin α * a 2 + Real.cos α * a 0] := by
  rw [chartIso, LinearIsometryEquiv.trans_apply, Surface.equatorFrame_symm_apply]
  ext i
  fin_cases i <;> simp <;> first | rfl | exact Or.inl rfl

/-- The rotation back in coordinates. -/
theorem chartIso_symm_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (chartIso α).symm p = !₂[-Real.sin α * p 1 + Real.cos α * p 2, p 0,
      Real.cos α * p 1 + Real.sin α * p 2] := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rw [chartIso_apply]
  ext i
  fin_cases i <;> simp
  · linear_combination -(p 1) * Real.sin_sq_add_cos_sq α
  · linear_combination -(p 2) * Real.sin_sq_add_cos_sq α

/-- The stereographic coordinates centred at the point of the equator at the angle `α`, as a map of
the plane into three-space. -/
def chartVec (α : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  chartIso α (StereoSphere.vec (planeEquiv z))

/-- The map into three-space in coordinates. -/
theorem chartVec_apply (α : ℝ) (z : ℂ) :
    chartVec α z = (1 + z.re ^ 2 + z.im ^ 2)⁻¹ •
      !₂[2 * z.im, Real.cos α * (1 - z.re ^ 2 - z.im ^ 2) - Real.sin α * (2 * z.re),
        Real.sin α * (1 - z.re ^ 2 - z.im ^ 2) + Real.cos α * (2 * z.re)] := by
  rw [chartVec, chartIso_apply]
  ext i
  fin_cases i <;> simp [StereoSphere.vec, planeEquiv_zero, planeEquiv_one] <;> ring

/-- The coordinates are unit vectors. -/
theorem norm_chartVec (α : ℝ) (z : ℂ) : ‖chartVec α z‖ = 1 := by
  rw [chartVec, LinearIsometryEquiv.norm_map, StereoSphere.norm_vec]

/-- The coordinates depend smoothly on the point of the plane. -/
theorem contDiff_chartVec (α : ℝ) : ContDiff ℝ ∞ (chartVec α) :=
  (chartIso α).contDiff.comp (StereoSphere.contDiff_vec.comp planeEquiv.contDiff)

/-- **The stereographic chart centred at the point of the equator at the angle `α`.** -/
def equatorChart (α : ℝ) (z : ℂ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨chartVec α z, mem_sphere_zero_iff_norm.2 (norm_chartVec α z)⟩

/-- The chart is smooth. -/
theorem contMDiff_equatorChart (α : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (equatorChart α) :=
  (contDiff_chartVec α).contMDiff.codRestrict_sphere fun z =>
    mem_sphere_zero_iff_norm.2 (norm_chartVec α z)

/-- The inverse coordinate: the stereographic projection from the antipode. -/
def equatorCoord (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  planeEquiv.symm (StereoSphere.unproj ((chartIso α).symm p))

/-- The coordinate of the chart. -/
theorem equatorCoord_chartVec (α : ℝ) (z : ℂ) : equatorCoord α (chartVec α z) = z := by
  rw [equatorCoord, chartVec, LinearIsometryEquiv.symm_apply_apply, StereoSphere.unproj_vec,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The chart is injective. -/
theorem injective_equatorChart (α : ℝ) : Function.Injective (equatorChart α) := fun z w h => by
  have h' := congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier => equatorCoord α x.1) h
  simpa [equatorChart, equatorCoord_chartVec] using h'

/-- Off the antipode of the centre the chart undoes the coordinate. -/
theorem chartVec_equatorCoord {α : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
    (h : ⟪Surface.equatorPoint α, p⟫ ≠ -1) : chartVec α (equatorCoord α p) = p := by
  have hne : (⟨(chartIso α).symm p, mem_sphere_zero_iff_norm.2
      (((chartIso α).symm.norm_map p).trans hp)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ StereoSphere.pole := fun he => h <| by
    have h2 := congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (q : EuclideanSpace ℝ (Fin 3)) 2) he
    simp [chartIso_symm_apply, StereoSphere.pole] at h2
    rw [← Surface.equatorFrame_zero, Surface.equatorFrame_apply]
    simpa using h2
  rw [chartVec, equatorCoord, ContinuousLinearEquiv.apply_symm_apply]
  exact (congrArg (chartIso α) (StereoSphere.vec_unproj hne)).trans
    ((chartIso α).apply_symm_apply p)

/-- The height of a point of the chart over the centre. -/
theorem inner_chartVec (α : ℝ) (z : ℂ) :
    ⟪Surface.equatorPoint α, chartVec α z⟫ =
      (1 - z.re ^ 2 - z.im ^ 2) / (1 + z.re ^ 2 + z.im ^ 2) := by
  rw [← Surface.equatorFrame_zero, Surface.equatorFrame_apply, chartVec_apply]
  simp
  field_simp
  linear_combination (1 - z.re ^ 2 - z.im ^ 2) * Real.sin_sq_add_cos_sq α

/-- The chart misses the antipode of the centre. -/
theorem inner_chartVec_ne (α : ℝ) (z : ℂ) : ⟪Surface.equatorPoint α, chartVec α z⟫ ≠ -1 := by
  rw [inner_chartVec]
  intro h
  rw [div_eq_iff (by positivity)] at h
  linarith

/-- The coordinate is smooth off the antipode of the centre. -/
theorem contDiffAt_equatorCoord {α : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ⟪Surface.equatorPoint α, p⟫ ≠ -1) : ContDiffAt ℝ ∞ (equatorCoord α) p := by
  have hne : 1 + (chartIso α).symm p 2 ≠ 0 := by
    rw [chartIso_symm_apply]
    simp only [← Surface.equatorFrame_zero, Surface.equatorFrame_apply] at h
    simp at h ⊢
    exact fun h0 => h (by linarith)
  have hc : ∀ i, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (chartIso α).symm q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (chartIso α).symm.contDiff
  refine planeEquiv.symm.contDiff.contDiffAt.comp p ?_
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i <;> simp [StereoSphere.unproj] <;>
    exact (hc _).contDiffAt.div (contDiff_const.add (hc 2)).contDiffAt hne

/-- The rotations about the polar axis move the centre of the chart. -/
theorem rotAxis_chartVec (a α : ℝ) (z : ℂ) :
    Surface.rotAxis a (chartVec α z) = chartVec (α + a) z := by
  rw [chartVec_apply, chartVec_apply, map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [Surface.rotAxis_apply, Real.cos_add, Real.sin_add] <;> ring

/-- **A turn about the centre multiplies the coordinate by a unit number.** -/
theorem equatorTurn_equatorChart (α : ℝ) (θ : ℝ → ℝ) (z : ℂ) :
    Surface.equatorTurn α θ (chartVec α z) =
      chartVec α (z * Complex.exp ((θ ⟪Surface.equatorPoint α, chartVec α z⟫ : ℝ) * Complex.I)) :=
    by
  generalize hφ : θ ⟪Surface.equatorPoint α, chartVec α z⟫ = φ
  rw [Surface.equatorTurn_congr (η := fun _ => φ) (by rw [hφ]) (by rw [hφ])]
  unfold Surface.equatorTurn
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  have hre : (z * Complex.exp ((φ : ℂ) * Complex.I)).re =
      z.re * Real.cos φ - z.im * Real.sin φ := by
    simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (z * Complex.exp ((φ : ℂ) * Complex.I)).im =
      z.re * Real.sin φ + z.im * Real.cos φ := by
    simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hsq : (z.re * Real.cos φ - z.im * Real.sin φ) ^ 2 +
      (z.re * Real.sin φ + z.im * Real.cos φ) ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    linear_combination (z.re ^ 2 + z.im ^ 2) * Real.sin_sq_add_cos_sq φ
  rw [chartVec_apply, chartVec_apply, map_smul, map_smul, hre, him, sub_sub, sub_sub, add_assoc,
    add_assoc, hsq, Surface.axisTwist_apply]
  ext i
  fin_cases i <;> simp [Surface.equatorFrame_apply]
  · exact Or.inl (by ring)
  · linear_combination (2 * z.im * Real.sin φ * (1 + z.re ^ 2 + z.im ^ 2)⁻¹) *
      Real.sin_sq_add_cos_sq α
  · linear_combination (2 * z.re * Real.sin φ * (1 + z.re ^ 2 + z.im ^ 2)⁻¹) *
      Real.sin_sq_add_cos_sq α

/-- The change of centre by the angle whose half has tangent `k`: a real Möbius map. -/
def equatorMobius (k : ℝ) (z : ℂ) : ℂ :=
  (z + k) / (1 - k * z)

/-- The change of centre has the derivative `(1 + k²) / (1 - k z)²`. -/
theorem hasDerivAt_equatorMobius {k : ℝ} {z : ℂ} (h : 1 - (k : ℂ) * z ≠ 0) :
    HasDerivAt (equatorMobius k) ((1 + (k : ℂ) ^ 2) / (1 - k * z) ^ 2) z := by
  refine (((hasDerivAt_id z).add_const (k : ℂ)).div
    (((hasDerivAt_id z).const_mul (k : ℂ)).const_sub 1) h).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- **The change of centre**: the chart centred `δ` further on reads the real Möbius map of
`tan (δ / 2)`. -/
theorem equatorChart_add (μ : ℝ) {δ : ℝ} (hδ : Real.cos (δ / 2) ≠ 0) {z : ℂ}
    (h : 1 - (Real.tan (δ / 2) : ℂ) * z ≠ 0) :
    chartVec (μ + δ) z = chartVec μ (equatorMobius (Real.tan (δ / 2)) z) := by
  set k := Real.tan (δ / 2) with hk
  have hk2 : 0 < 1 + k ^ 2 := by positivity
  have hc : Real.cos δ = (1 - k ^ 2) / (1 + k ^ 2) := by
    rw [hk, Real.tan_eq_sin_div_cos, show δ = 2 * (δ / 2) by ring, Real.cos_two_mul']
    rw [show 2 * (δ / 2) / 2 = δ / 2 by ring]
    field_simp
    linear_combination (Real.cos (δ / 2) ^ 2 - Real.sin (δ / 2) ^ 2) *
      Real.sin_sq_add_cos_sq (δ / 2)
  have hs : Real.sin δ = 2 * k / (1 + k ^ 2) := by
    rw [hk, Real.tan_eq_sin_div_cos, show δ = 2 * (δ / 2) by ring, Real.sin_two_mul]
    rw [show 2 * (δ / 2) / 2 = δ / 2 by ring]
    field_simp
    linear_combination Real.sin (δ / 2) * Real.sin_sq_add_cos_sq (δ / 2)
  have hN : 0 < (1 - k * z.re) ^ 2 + (k * z.im) ^ 2 := by
    rcases eq_or_ne ((1 - k * z.re) ^ 2 + (k * z.im) ^ 2) 0 with h0 | h0
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      rw [sq_eq_zero_iff] at h1 h2
      refine absurd (Complex.ext ?_ ?_) h
      · simpa using h1
      · simpa using h2
    · exact lt_of_le_of_ne (by positivity) h0.symm
  have hns : Complex.normSq (1 - (k : ℂ) * z) = (1 - k * z.re) ^ 2 + (k * z.im) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hre : (equatorMobius k z).re =
      ((z.re + k) * (1 - k * z.re) - k * z.im ^ 2) / ((1 - k * z.re) ^ 2 + (k * z.im) ^ 2) := by
    rw [equatorMobius, Complex.div_re, hns]
    simp
    ring
  have him : (equatorMobius k z).im =
      (z.im * (1 + k ^ 2)) / ((1 - k * z.re) ^ 2 + (k * z.im) ^ 2) := by
    rw [equatorMobius, Complex.div_im, hns]
    simp
    ring
  have hsum : 1 + (equatorMobius k z).re ^ 2 + (equatorMobius k z).im ^ 2 =
      (1 + k ^ 2) * (1 + z.re ^ 2 + z.im ^ 2) / ((1 - k * z.re) ^ 2 + (k * z.im) ^ 2) := by
    rw [hre, him]
    generalize hD : (1 - k * z.re) ^ 2 + (k * z.im) ^ 2 = D at hN ⊢
    field_simp
    subst hD
    ring
  have hdif : 1 - (equatorMobius k z).re ^ 2 - (equatorMobius k z).im ^ 2 =
      ((1 - k ^ 2) * (1 - z.re ^ 2 - z.im ^ 2) - 4 * k * z.re) /
        ((1 - k * z.re) ^ 2 + (k * z.im) ^ 2) := by
    rw [hre, him]
    generalize hD : (1 - k * z.re) ^ 2 + (k * z.im) ^ 2 = D at hN ⊢
    field_simp
    subst hD
    ring
  rw [chartVec_apply, chartVec_apply, hsum, hdif, hre, him, Real.cos_add, Real.sin_add, hc, hs]
  generalize hD : (1 - k * z.re) ^ 2 + (k * z.im) ^ 2 = D at hN ⊢
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The real axis is the equator: the coordinate `tan (β / 2)` is the point at the angle `α + β`. -/
theorem chartVec_tan (α β : ℝ) (hβ : Real.cos (β / 2) ≠ 0) :
    chartVec α (Real.tan (β / 2) : ℝ) = Surface.equatorPoint (α + β) := by
  have h := equatorChart_add α (z := 0) hβ (by simp)
  simp only [equatorMobius, zero_add, mul_zero, sub_zero, div_one] at h
  rw [← h, chartVec_apply]
  ext i
  fin_cases i <;> simp [Surface.equatorPoint]

/-- **On the real axis upward is north**: the derivative of the chart along `i` is a positive
multiple of the north vector. -/
theorem hasDerivAt_chartVec_I (α x : ℝ) :
    HasDerivAt (fun t : ℝ => chartVec α ((x : ℂ) + t * Complex.I))
      ((2 / (1 + x ^ 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
  have hd : DifferentiableAt ℝ StereoSphere.vec (planeEquiv (x : ℂ)) :=
    StereoSphere.contDiff_vec.differentiable (by simp) _
  have hl : HasDerivAt (fun t : ℝ => planeEquiv ((x : ℂ) + t * Complex.I))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        (x : ℂ)
    refine (planeEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_deriv ?_
    ext i
    fin_cases i <;> simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply]
  have h0 : planeEquiv ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = planeEquiv (x : ℂ) := by simp
  have h2 := ((chartIso α).toLinearIsometry.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) ((h0 ▸ hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl)
  refine h2.congr_deriv ?_
  rw [h0]
  show chartIso α (fderiv ℝ StereoSphere.vec (planeEquiv (x : ℂ))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = _
  rw [StereoSphere.fderiv_vec, chartIso_apply]
  ext i
  fin_cases i <;> simp [planeEquiv_zero, planeEquiv_one]
  field_simp

/-- A tangent vector of the sphere at a standard point whose vector in space points north is a
positive multiple of the north vector there. -/
theorem exists_smul_standardVector {n : ℕ} (j : Fin n) {v : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hv : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → EuclideanSpace ℝ (Fin (2 + 1)))
      (standardPoint n j) v = c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
    v = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → EuclideanSpace ℝ (Fin (2 + 1)))
      (standardPoint n j)
  apply Manifold.injective_mfderiv_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1)))
    (standardPoint n j)
  refine hv.trans (Eq.trans ?_ (L.map_smul c (standardVector n j : EuclideanSpace ℝ (Fin 2))).symm)
  refine congrArg (c • ·) ?_
  have hder : HasDerivAt (fun t => meridian (standardAngle n j) t)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun t => EuclideanSpace.equiv (Fin 3) ℝ (meridian (standardAngle n j) t))
      (f' := EuclideanSpace.equiv (Fin 3) ℝ _) (hasDerivAt_pi.2 fun i => ?_) |>.congr_deriv
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply _)
    fin_cases i <;> simp [meridian]
    · simpa using Real.hasDerivAt_sin 0
    · simpa using (Real.hasDerivAt_cos 0).mul_const (Real.cos (standardAngle n j))
    · simpa using (Real.hasDerivAt_cos 0).mul_const (Real.sin (standardAngle n j))
  refine Eq.symm ?_
  refine (mfderiv_comp_apply (0 : ℝ) ((contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt
    (by simp)) ((contMDiff_standardMeridian n j).mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans ?_
  rw [show (Subtype.val ∘ standardMeridian n j) = fun t => meridian (standardAngle n j) t from rfl,
    mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv]
  exact one_smul ℝ _

/-- The derivative of the chart along `i` at the real point of a standard point is north. -/
theorem exists_mfderiv_equatorChart_I {n : ℕ} (j : Fin n) (α x : ℝ)
    (hx : equatorChart α (x : ℂ) = standardPoint n j) :
    ∃ c : ℝ, 0 < c ∧ (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart α) (x : ℂ) Complex.I :
      EuclideanSpace ℝ (Fin 2)) = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨2 / (1 + x ^ 2), by positivity, exists_smul_standardVector j ?_⟩
  rw [← hx]
  refine (mfderiv_comp_apply (x : ℂ) ((contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt
    (by simp)) ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) Complex.I).symm.trans ?_
  rw [show (Subtype.val ∘ equatorChart α) = chartVec α from rfl, mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
      (x : ℂ)
  have h2 := ((contDiff_chartVec α).differentiable (by simp) (x : ℂ)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  exact h3.unique (hasDerivAt_chartVec_I α x)

/-- The differential of a chart of the sphere after a map of the plane: the differential of the
chart at the image point after the derivative of the map. -/
theorem mfderiv_equatorChart_comp_apply (β : ℝ) {g : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} {z w : ℂ}
    (hg : HasFDerivAt g D z) (hw : g z = w) (v : ℂ) :
    @Eq (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β ∘ g) z v)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β) w (D v)) := by
  subst hw
  exact DFunLike.congr_fun ((((contMDiff_equatorChart β).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp z hg.hasMFDerivAt).mfderiv) v

/-- **A diffeomorphism which reads in such coordinates with a derivative keeping upward at the
standard points**, mapping them to standard points, is one of the standard marked sphere. -/
theorem isMarkedDiffeo_of_charts {n : ℕ}
    (f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (ho : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) f)
    (σ : _root_.Equiv.Perm (Fin n))
    (h : ∀ j, ∃ (α β x y c : ℝ) (g : ℂ → ℂ) (D : ℂ →L[ℝ] ℂ), 0 < c ∧
      D Complex.I = c • Complex.I ∧ equatorChart α (x : ℂ) = standardPoint n j ∧
      equatorChart β (y : ℂ) = standardPoint n (σ j) ∧ g (x : ℂ) = (y : ℂ) ∧
      HasFDerivAt g D (x : ℂ) ∧
        (fun z => f (equatorChart α z)) =ᶠ[𝓝 (x : ℂ)] fun z => equatorChart β (g z)) :
    Morphism.IsMarkedDiffeo (standardSphere n) (standardSphere n) f := by
  have hp : ∀ j, f (standardPoint n j) = standardPoint n (σ j) := fun j => by
    obtain ⟨α, β, x, y, c, g, D, -, -, hx, hy, hgx, -, he⟩ := h j
    rw [← hx, ← hy]
    exact he.eq_of_nhds.trans (congrArg _ hgx)
  refine ⟨ho, ?_, fun p hp' => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_map.2 ⟨σ j, Finset.mem_univ _, (hp j).symm⟩
    · intro hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨standardPoint n (σ.symm j), Finset.mem_map.2 ⟨_, Finset.mem_univ _, rfl⟩,
        (hp _).trans (congrArg (standardPoint n) (σ.apply_symm_apply j))⟩
  · obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    have hray := @standardSphere_ray_numbering n
    refine (Morphism.ray_congr (standardSphere n) (hp j) hp'
      (standardNumbering n (σ j)).2).trans ((hray (σ j)).trans ?_)
    refine Eq.trans ?_ (congrArg (Module.Ray.map _) (hray j).symm)
    refine Eq.trans ?_ (Module.Ray.map_apply _ _ _).symm
    obtain ⟨α, β, x, y, c, g, D, hc, hDI, hx, hy, hgx, hg, he⟩ := h j
    obtain ⟨a, ha, hna⟩ := exists_mfderiv_equatorChart_I j α x hx
    obtain ⟨b, hb, hnb⟩ := exists_mfderiv_equatorChart_I (σ j) β y hy
    have hgm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (x : ℂ) D := hg.hasMFDerivAt
    have hk : @Eq (EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => f (equatorChart α z)) (x : ℂ) Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β ∘ g) (x : ℂ) Complex.I) :=
      by rw [he.mfderiv_eq]; rfl
    have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => f (equatorChart α z)) (x : ℂ) Complex.I :
        EuclideanSpace ℝ (Fin 2)) =
        a • (mfderiv (𝓡 2) (𝓡 2) f (standardPoint n j) (standardVector n j) :
          EuclideanSpace ℝ (Fin 2)) := by
      refine (mfderiv_comp_apply (x : ℂ) (f.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) Complex.I).trans ?_
      rw [hx]
      let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡 2) (𝓡 2) f (standardPoint n j)
      exact (congrArg F hna).trans (F.map_smul a (standardVector n j : EuclideanSpace ℝ (Fin 2)))
    have e2 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β ∘ g) (x : ℂ) Complex.I :
        EuclideanSpace ℝ (Fin 2)) =
        (c * b) • (standardVector n (σ j) : EuclideanSpace ℝ (Fin 2)) := by
      refine (mfderiv_equatorChart_comp_apply β hg hgx Complex.I).trans ?_
      let F : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart β) (y : ℂ)
      exact ((congrArg F hDI).trans (F.map_smul c Complex.I)).trans ((congrArg (c • ·) hnb).trans
        (smul_smul (α := EuclideanSpace ℝ (Fin 2)) c b (standardVector n (σ j))))
    have key : (mfderiv (𝓡 2) (𝓡 2) f (standardPoint n j) (standardVector n j) :
        EuclideanSpace ℝ (Fin 2)) =
        (a⁻¹ * (c * b)) • (standardVector n (σ j) : EuclideanSpace ℝ (Fin 2)) := by
      rw [mul_smul a⁻¹]
      refine Eq.trans ?_ (congrArg (a⁻¹ • ·) (e1.symm.trans (hk.trans e2)))
      exact (inv_smul_smul₀ (α := ℝ) (β := EuclideanSpace ℝ (Fin 2)) ha.ne' _).symm
    refine ((ray_eq_iff _ _).2 ?_).symm
    refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) =>
      SameRay ℝ w (standardVector n (σ j))) key).mpr ?_
    exact SameRay.sameRay_pos_smul_left _ (show 0 < a⁻¹ * (c * b) by positivity)

end MarkedSurface

end BordismB
