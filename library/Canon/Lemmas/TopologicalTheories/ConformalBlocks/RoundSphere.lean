/-
The round sphere as the Riemann sphere.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The round sphere as the Riemann sphere

For `σ = 1` and `σ = -1` the stereographic projection `p ↦ (p₁ + σ i p₂) / (1 + σ p₀)` of the unit
sphere of three-space is centred at the pole `(σ, 0, 0)`.  The change from one to the other is
`z ↦ z⁻¹`, so the two make the sphere a Riemann surface, whose underlying smooth structure and
orientation are the standard ones.  This is an example of a complex structure on a closed oriented
surface.

## Main definitions and results

* `FarTopology.RoundSphere.poleChart`: the two stereographic charts.
* `FarTopology.RoundSphere.chartedSpace`, `FarTopology.RoundSphere.riemannSurface`: the Riemann
  surface.
* `FarTopology.RoundSphere.contMDiffOn_poleChart`, `FarTopology.RoundSphere.contMDiff_poleInverse`:
  its charts are smooth for the standard structure, both ways.
* `FarTopology.RoundSphere.preservesAt_poleInverse`,
  `FarTopology.RoundSphere.preservesAt_poleChart`:
  they are positive for the standard orientation.
* `FarTopology.RoundSphere.scaledChart`, `FarTopology.RoundSphere.affineChart`: their multiples
  and affine changes, which are holomorphic charts.
-/

open Set Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.RoundSphere

/-- Three-space has dimension `2 + 1`. -/
theorem fact_finrank : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [local instance] fact_finrank

/-- The two signs, one for each pole. -/
abbrev Sign : Type := {σ : ℝ // σ = 1 ∨ σ = -1}

/-- The positive sign, for the pole `(1, 0, 0)`. -/
def pos : Sign := ⟨1, Or.inl rfl⟩

/-- The negative sign, for the pole `(-1, 0, 0)`. -/
def neg : Sign := ⟨-1, Or.inr rfl⟩

/-- A sign squares to one. -/
theorem Sign.mul_self (σ : Sign) : (σ : ℝ) * σ = 1 := by
  rcases σ.2 with h | h <;> simp [h]

/-- The stereographic coordinate `(p₁ + σ i p₂) / (1 + σ p₀)`. -/
def poleCoordinate (σ : Sign) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((p 1 : ℂ) + (σ : ℝ) * p 2 * Complex.I) / ((1 + (σ : ℝ) * p 0 : ℝ) : ℂ)

/-- The point of three-space with the stereographic coordinate `z`. -/
def polePoint (σ : Sign) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Complex.normSq z)⁻¹ • !₂[(σ : ℝ) * (1 - Complex.normSq z), 2 * z.re, 2 * (σ : ℝ) * z.im]

/-- `1 + |z|²` is positive. -/
theorem one_add_normSq_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

/-- The point with a given coordinate is on the sphere. -/
theorem polePoint_mem (σ : Sign) (z : ℂ) :
    polePoint σ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := one_add_normSq_pos z
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [polePoint, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hσ := σ.mul_self
  rw [Complex.normSq_apply] at h ⊢
  field_simp
  linear_combination ((1 - (z.re * z.re + z.im * z.im)) ^ 2 + 4 * z.im ^ 2) * hσ

/-- The inverse of the stereographic coordinate, with values in the sphere. -/
def poleInverse (σ : Sign) (z : ℂ) : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨polePoint σ z, polePoint_mem σ z⟩

/-- The squares of the coordinates of a point of the sphere add up to one. -/
theorem sum_sq (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have h : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at h

/-- The coordinate of the point with coordinate `z` is `z`. -/
theorem poleCoordinate_poleInverse (σ : Sign) (z : ℂ) :
    poleCoordinate σ (poleInverse σ z) = z := by
  have h := (one_add_normSq_pos z).ne'
  have hσ := σ.mul_self
  have hd : 1 + (σ : ℝ) * (polePoint σ z) 0 = 2 * (1 + Complex.normSq z)⁻¹ := by
    simp only [polePoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp
    linear_combination (1 - Complex.normSq z) * hσ
  change poleCoordinate σ (polePoint σ z) = z
  rw [poleCoordinate, hd]
  simp only [polePoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val]
  apply Complex.ext
  · rw [Complex.div_ofReal_re, div_eq_iff (mul_ne_zero two_ne_zero (inv_ne_zero h))]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.div_ofReal_im, div_eq_iff (mul_ne_zero two_ne_zero (inv_ne_zero h))]
    simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination (2 * (1 + Complex.normSq z)⁻¹ * z.im) * hσ

/-- Off the opposite pole a point is the point with its coordinate. -/
theorem poleInverse_poleCoordinate (σ : Sign) {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hp : 1 + (σ : ℝ) * p.1 0 ≠ 0) :
    poleInverse σ (poleCoordinate σ p) = p := by
  have hσ := σ.mul_self
  have hs := sum_sq p
  have hre : (poleCoordinate σ p.1).re = p.1 1 / (1 + (σ : ℝ) * p.1 0) := by
    rw [poleCoordinate, Complex.div_ofReal_re]
    simp
  have him : (poleCoordinate σ p.1).im = (σ : ℝ) * p.1 2 / (1 + (σ : ℝ) * p.1 0) := by
    rw [poleCoordinate, Complex.div_ofReal_im]
    simp
  have hn : 1 + Complex.normSq (poleCoordinate σ p.1) = 2 / (1 + (σ : ℝ) * p.1 0) := by
    rw [Complex.normSq_apply, hre, him]
    field_simp
    linear_combination hs + ((p.1 0) ^ 2 + (p.1 2) ^ 2) * hσ
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change polePoint σ (poleCoordinate σ p.1) i = p.1 i
  fin_cases i <;> simp only [polePoint, PiLp.smul_apply, smul_eq_mul, hn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, inv_div]
  · rw [eq_sub_of_add_eq' hn]
    field_simp
    linear_combination 2 * (p.1 0) * hσ
  · rw [hre]; field_simp
  · rw [him]; field_simp
    linear_combination (p.1 2) * hσ

/-- The stereographic chart centred at the pole `(σ, 0, 0)`, defined off the other pole. -/
def poleChart (σ : Sign) : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ where
  toFun p := poleCoordinate σ p
  invFun := poleInverse σ
  source := {p | 1 + (σ : ℝ) * p.1 0 ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := by
    have h := one_add_normSq_pos z
    have hd : 1 + (σ : ℝ) * (polePoint σ z) 0 = 2 * (1 + Complex.normSq z)⁻¹ := by
      simp only [polePoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp
      linear_combination (1 - Complex.normSq z) * σ.mul_self
    change 1 + (σ : ℝ) * (polePoint σ z) 0 ≠ 0
    rw [hd]
    positivity
  left_inv' _ hp := poleInverse_poleCoordinate σ hp
  right_inv' z _ := poleCoordinate_poleInverse σ z
  open_source := isOpen_ne.preimage (by fun_prop)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
    exact_mod_cast hp
  continuousOn_invFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    unfold polePoint
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun z => (one_add_normSq_pos z).ne') ?_
    fun_prop

/-- The chart is the stereographic coordinate. -/
@[simp] theorem poleChart_apply (σ : Sign) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    poleChart σ p = poleCoordinate σ p := rfl

/-- The inverse of the chart is the inverse of the coordinate. -/
@[simp] theorem poleChart_symm_apply (σ : Sign) (z : ℂ) :
    (poleChart σ).symm z = poleInverse σ z := rfl

/-- The chart is defined off the opposite pole. -/
@[simp] theorem mem_poleChart_source {σ : Sign} {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    p ∈ (poleChart σ).source ↔ 1 + (σ : ℝ) * p.1 0 ≠ 0 := Iff.rfl

/-- The coordinates at the two poles multiply to one. -/
theorem poleCoordinate_mul (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpos : p ∈ (poleChart pos).source)
    (hneg : p ∈ (poleChart neg).source) :
    poleCoordinate pos p * poleCoordinate neg p = 1 := by
  simp only [mem_poleChart_source, pos, neg] at hpos hneg
  simp only [poleCoordinate, pos, neg]
  rw [div_mul_div_comm, div_eq_one_iff_eq (by exact_mod_cast mul_ne_zero hpos hneg)]
  apply Complex.ext <;> simp
  · linear_combination sum_sq p
  · ring

/-- A change of the two charts is the inversion, on the plane without the origin. -/
theorem poleChart_change {σ τ : Sign} (h : σ ≠ τ) {z : ℂ}
    (hz : z ∈ ((poleChart σ).symm ≫ₕ poleChart τ).source) :
    z ≠ 0 ∧ poleCoordinate τ (poleInverse σ z) = z⁻¹ := by
  have hmem : poleInverse σ z ∈ (poleChart τ).source := hz.2
  have hmem' : poleInverse σ z ∈ (poleChart σ).source := (poleChart σ).map_target (mem_univ z)
  have key : z * poleCoordinate τ (poleInverse σ z) = 1 := by
    obtain ⟨s, hs⟩ := σ
    obtain ⟨t, ht⟩ := τ
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl h
    · have := poleCoordinate_mul _ hmem' hmem
      change poleCoordinate pos (poleInverse pos z) * poleCoordinate neg (poleInverse pos z) = 1
        at this
      rwa [poleCoordinate_poleInverse] at this
    · have := poleCoordinate_mul _ hmem hmem'
      rw [mul_comm] at this
      change poleCoordinate neg (poleInverse neg z) * poleCoordinate pos (poleInverse neg z) = 1
        at this
      rwa [poleCoordinate_poleInverse] at this
    · exact absurd rfl h
  exact ⟨left_ne_zero_of_mul_eq_one key, eq_inv_of_mul_eq_one_right key⟩

/-- The two stereographic charts, as an atlas in the complex plane. -/
@[instance_reducible] def chartedSpace : ChartedSpace ℂ (sphere (0 : EuclideanSpace ℝ
    (Fin 3)) 1) where
  atlas := range poleChart
  chartAt p := if 0 ≤ p.1 0 then poleChart pos else poleChart neg
  mem_chart_source p := by
    split_ifs with h <;> simp only [mem_poleChart_source, pos, neg] <;> linarith
  chart_mem_atlas p := by split_ifs <;> exact mem_range_self _

attribute [local instance] chartedSpace

/-- The two charts make the sphere a complex manifold. -/
theorem isManifold : IsManifold 𝓘(ℂ) ω (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e e' he he' => by
    obtain ⟨σ, rfl⟩ := he
    obtain ⟨τ, rfl⟩ := he'
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
    by_cases h : σ = τ
    · subst h
      exact contDiffOn_id.congr fun z _ => poleCoordinate_poleInverse σ z
    · exact (contDiffOn_inv ℂ).congr_mono (fun z hz => (poleChart_change h hz).2)
        fun z hz => (poleChart_change h hz).1

/-- The round sphere with the two stereographic charts is a Riemann surface. -/
theorem riemannSurface : RiemannSurface (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  @RiemannSurface.mk _ _ chartedSpace isManifold inferInstance

/-- The charts are smooth for the standard structure of the sphere. -/
theorem contMDiffOn_poleChart (σ : Sign) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (poleChart σ) (poleChart σ).source := by
  have hs : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 1 + (σ : ℝ) * p 0 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have h : ContDiffOn ℝ ∞ (poleCoordinate σ) {p | 1 + (σ : ℝ) * p 0 ≠ 0} := by
    have hden : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ((1 + (σ : ℝ) * p 0 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ)
            (0 : Fin 3)).contDiff))
    have hnum : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        ((p 1 : ℂ) + (σ : ℝ) * p 2 * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
        ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (by fun_prop))).mul contDiff_const)
    unfold poleCoordinate
    simp only [div_eq_mul_inv]
    exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun p hp => Complex.ofReal_ne_zero.2 hp)
  exact h.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn fun p hp => hp

/-- The point with a given coordinate depends smoothly on it. -/
theorem contDiff_polePoint (σ : Sign) : ContDiff ℝ ∞ (polePoint σ) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  refine ((contDiff_const.add hn).inv fun z => (one_add_normSq_pos z).ne').smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceFinMk]
  · exact contDiff_const.mul (contDiff_const.sub hn)
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff

/-- The inverses of the charts are smooth for the standard structure of the sphere. -/
theorem contMDiff_poleInverse (σ : Sign) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (poleInverse σ) :=
  (contDiff_polePoint σ).contMDiff.codRestrict_sphere (polePoint_mem σ)

/-- The coordinates of the plane, as a complex number. -/
def planeCoordinate : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The differential of the inverse of a chart, coordinate by coordinate: the derivative of the
product of `(1 + |z|²)⁻¹` with `(σ (1 - |z|²), 2 x, 2 σ y)`. -/
theorem fderiv_polePoint (σ : Sign) (z v : ℂ) :
    fderiv ℝ (polePoint σ) z v =
      (1 + Complex.normSq z)⁻¹ •
          !₂[-(σ : ℝ) * (2 * (z.re * v.re + z.im * v.im)), 2 * v.re, 2 * (σ : ℝ) * v.im] +
        (-(2 * (z.re * v.re + z.im * v.im)) / (1 + Complex.normSq z) ^ 2) •
          !₂[(σ : ℝ) * (1 - Complex.normSq z), 2 * z.re, 2 * (σ : ℝ) * z.im] := by
  set Q : ℂ →L[ℝ] ℝ := (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM
  have hn : HasFDerivAt (fun w : ℂ => Complex.normSq w) Q z := by
    simp only [Complex.normSq_apply]
    exact (((Complex.reCLM.hasFDerivAt (x := z)).fun_mul Complex.reCLM.hasFDerivAt).fun_add
      ((Complex.imCLM.hasFDerivAt (x := z)).fun_mul Complex.imCLM.hasFDerivAt)).congr_fderiv
        (by ext w; simp [Q]; ring)
  have hi : HasFDerivAt (fun w : ℂ => (1 + Complex.normSq w)⁻¹)
      ((-((1 + Complex.normSq z) ^ 2)⁻¹) • Q) z :=
    (hasDerivAt_inv (one_add_normSq_pos z).ne').comp_hasFDerivAt z (hn.const_add (1 : ℝ))
  have hre : HasFDerivAt (fun w : ℂ => 2 * w.re) ((2 : ℝ) • Complex.reCLM) z :=
    Complex.reCLM.hasFDerivAt.const_mul 2
  have him : HasFDerivAt (fun w : ℂ => 2 * (σ : ℝ) * w.im) ((2 * (σ : ℝ)) • Complex.imCLM) z :=
    Complex.imCLM.hasFDerivAt.const_mul _
  have hd : DifferentiableAt ℝ (polePoint σ) z :=
    ((contDiff_polePoint σ).differentiable (by simp)).differentiableAt
  ext i
  have hproj : fderiv ℝ (polePoint σ) z v i = fderiv ℝ (fun w => polePoint σ w i) z v :=
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
      hd.hasFDerivAt).fderiv v).symm
  rw [hproj]
  fin_cases i <;> simp only [polePoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
  · rw [(hi.fun_mul ((hn.const_sub (1 : ℝ)).const_mul (σ : ℝ))).fderiv]
    simp [Q]; ring
  · rw [(hi.fun_mul hre).fderiv]
    simp [Q]; ring
  · rw [(hi.fun_mul him).fderiv]
    simp [Q]; ring

/-- The charts are positive for the standard orientation of the sphere. -/
theorem preservesAt_poleInverse (σ : Sign) (x : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
      (fun v => poleInverse σ (planeCoordinate v)) x := by
  have hm : ContMDiff (𝓡 2) (𝓡 2) ∞ fun v => poleInverse σ (planeCoordinate v) :=
    (contMDiff_poleInverse σ).comp planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hm.mdifferentiableAt (by simp))]
  have hd : ∀ v, fderiv ℝ (fun y => (poleInverse σ (planeCoordinate y)).1) x v =
      fderiv ℝ (polePoint σ) (planeCoordinate x) (planeCoordinate v) := fun v => by
    rw [show (fun y => (poleInverse σ (planeCoordinate y)).1) =
        polePoint σ ∘ planeCoordinate.toContinuousLinearEquiv from rfl,
      ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  set z := planeCoordinate x
  have h1 := one_add_normSq_pos z
  simp only [hd, fderiv_polePoint, Basis.det_apply]
  rw [Matrix.det_fin_three]
  refine lt_of_lt_of_eq (show (0 : ℝ) < 4 / (1 + Complex.normSq z) ^ 2 by positivity) ?_
  simp [Basis.toMatrix, planeCoordinate, Complex.orthonormalBasisOneI, EuclideanSpace.basisFun,
    poleInverse, polePoint, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Matrix.vecHead,
    Matrix.vecTail, Matrix.cons_val_two]
  field_simp
  rw [Complex.normSq_apply]
  rcases σ.2 with h | h <;> simp only [h] <;> ring

/-- The standard coordinates of the plane are positive for the orientation of `(1, i)`. -/
theorem preservesAt_planeCoordinate (x : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
        (_root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
          Complex.orientation)) planeCoordinate x := by
  refine ⟨planeCoordinate.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun planeCoordinate.toContinuousLinearEquiv.fderiv v).symm
  · change _root_.Orientation.reindex ℝ ℂ (finCongr planeCoordinate.toLinearEquiv.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
        planeCoordinate.toLinearEquiv
        (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
          (finCongr finrank_euclideanSpace_fin.symm)
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)) =
      _root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
        Complex.orientation
    rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex,
      Complex.orientation, ← Basis.orientation_reindex]
    congr 1
    ext i : 1
    simp only [Basis.coe_reindex, Basis.coe_map, Function.comp_apply]
    obtain ⟨i, rfl⟩ := (finCongr Complex.finrank_real_complex.symm).surjective i
    fin_cases i <;> simp [planeCoordinate, EuclideanSpace.basisFun, Complex.orthonormalBasisOneI,
      show (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm =
        LinearIsometryEquiv.refl ℝ _ from rfl]

/-- The stereographic coordinates are positive for the orientation of the sphere. -/
theorem preservesAt_poleChart (σ : Sign)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∈ (poleChart σ).source) :
    (Manifold.sphereOrientation 2).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
        (_root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
          Complex.orientation)) (poleChart σ) p := by
  obtain ⟨x, rfl⟩ : ∃ x, poleInverse σ (planeCoordinate x) = p :=
    ⟨planeCoordinate.symm (poleCoordinate σ p),
      by rw [LinearIsometryEquiv.apply_symm_apply]; exact poleInverse_poleCoordinate σ hp⟩
  refine (preservesAt_poleInverse σ x).of_comp_right ?_ ?_ ?_
  · rw [show (poleChart σ) ∘ (fun v => poleInverse σ (planeCoordinate v)) = planeCoordinate from
      funext fun v => poleCoordinate_poleInverse σ _]
    exact preservesAt_planeCoordinate x
  · exact ((contMDiffOn_poleChart σ).contMDiffAt
      ((poleChart σ).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  · exact ((contMDiff_poleInverse σ).comp
      planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff).mdifferentiableAt (by simp)

/-- The stereographic charts are holomorphic charts. -/
theorem poleChart_mem_maximalAtlas (σ : Sign) :
    poleChart σ ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω _ _ chartedSpace :=
  let := chartedSpace
  have := isManifold
  IsManifold.subset_maximalAtlas ⟨σ, rfl⟩

/-- A chart of the Riemann sphere followed by a biholomorphism of the plane is a holomorphic
chart. -/
theorem transHomeomorph_mem_maximalAtlas (g : ℂ ≃ₜ ℂ) (hg : ContDiff ℂ ω g)
    (hg' : ContDiff ℂ ω g.symm) {e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ
        (Fin 3)) 1) ℂ}
    (he : e ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω _ _ chartedSpace) :
    e.transHomeomorph g ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω _ _ chartedSpace := by
  intro e' he'
  have hmem : g.toOpenPartialHomeomorph ∈ contDiffGroupoid ω 𝓘(ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id]
    exact ⟨hg.contDiffOn, hg'.contDiffOn⟩
  obtain ⟨h1, h2⟩ := he e' he'
  rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans ((contDiffGroupoid ω 𝓘(ℂ)).symm hmem) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans h2 hmem

/-- The multiple of a stereographic chart by a non-zero number. -/
def scaledChart (σ : Sign) {a : ℂ} (ha : a ≠ 0) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
  (poleChart σ).transHomeomorph (Homeomorph.mulLeft₀ a ha)

/-- The values of the multiple of a chart. -/
theorem scaledChart_apply (σ : Sign) {a : ℂ} (ha : a ≠ 0)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    scaledChart σ ha p = a * poleCoordinate σ p := rfl

/-- A multiple of a stereographic chart is a holomorphic chart. -/
theorem scaledChart_mem_maximalAtlas (σ : Sign) {a : ℂ} (ha : a ≠ 0) :
    scaledChart σ ha ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω _ _ chartedSpace :=
  transHomeomorph_mem_maximalAtlas _ (contDiff_const.mul contDiff_id)
    (contDiff_const.mul contDiff_id) (poleChart_mem_maximalAtlas σ)

/-- The differentials of a chart and of its inverse are inverse to each other. -/
theorem mfderiv_poleChart_comp (σ : Sign) (z v : ℂ) :
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) (poleInverse σ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) z v) : ℂ) = v := by
  have h : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) (poleInverse σ z) :=
    ((contMDiffOn_poleChart σ).contMDiffAt ((poleChart σ).open_source.mem_nhds
      ((poleChart σ).map_target (Set.mem_univ z)))).mdifferentiableAt (by simp)
  rw [← mfderiv_comp_apply z h ((contMDiff_poleInverse σ).mdifferentiableAt (by simp)) v,
    show (poleChart σ) ∘ poleInverse σ = id from funext (poleCoordinate_poleInverse σ), mfderiv_id]
  rfl

/-- The tangent vector at a pole which its coordinate takes to `1`. -/
def poleVector (σ : Sign) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) 0 (1 : ℂ)

/-- The vector at a pole which the coordinate takes to `1` is not zero. -/
theorem poleVector_ne_zero (σ : Sign) : poleVector σ ≠ 0 := fun h => by
  have := mfderiv_poleChart_comp σ 0 1
  rw [show mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ) 0 (1 : ℂ) = (0 : EuclideanSpace ℝ (Fin 2)) from h]
    at this
  exact zero_ne_one (α := ℂ)
    ((map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) (poleInverse σ 0))).symm.trans this)

/-- The coordinate `a (z - b)`. -/
def affineChart {a : ℂ} (ha : a ≠ 0) (b : ℂ) : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ
    (Fin 3)) 1) ℂ :=
  ((poleChart pos).transHomeomorph (Homeomorph.addRight (-b))).transHomeomorph
    (Homeomorph.mulLeft₀ a ha)

/-- The values of the coordinate `a (z - b)`. -/
theorem affineChart_apply {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    affineChart ha b p = a * (poleCoordinate pos p - b) := by
  simp [affineChart, sub_eq_add_neg]

/-- The inverse of the coordinate `a (z - b)`. -/
theorem affineChart_symm_apply {a : ℂ} (ha : a ≠ 0) (b s : ℂ) :
    (affineChart ha b).symm s = poleInverse pos (a⁻¹ * s + b) := by
  rw [show (affineChart ha b).symm s = poleInverse pos (a⁻¹ * s + - -b) from rfl, neg_neg]

/-- The coordinate `a (z - b)` is a holomorphic chart. -/
theorem affineChart_mem_maximalAtlas {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    affineChart ha b ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω _ _ chartedSpace :=
  transHomeomorph_mem_maximalAtlas _ (contDiff_const.mul contDiff_id)
    (contDiff_const.mul contDiff_id) (transHomeomorph_mem_maximalAtlas _
      (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
      (poleChart_mem_maximalAtlas pos))

/-- The sphere is connected. -/
theorem preconnectedSpace_sphere :
    PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.preconnectedSpace (isPreconnected_sphere (by rw [← finrank_eq_rank]; norm_num) 0 1)

end FarTopology.RoundSphere

end
