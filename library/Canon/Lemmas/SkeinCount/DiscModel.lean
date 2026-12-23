/-
The closed disc and its map to ℂ³ with boundary in ℝ³ meeting the flat chain once.
-/
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Intersection
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Determinant

/-!
# A disc on the flat brane

The closed unit disc with its complex orientation, and the map `z ↦ u(z)` whose boundary is the
unit circle of the plane `x₃ = 0` of `ℝ³` and whose centre lies on the four-chain.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Disc

/-- The frame of the model half-plane: along the boundary, then inwards. -/
def boundaryFrame : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
    (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    ((Equiv.swap 0 1).trans (finCongr finrank_euclideanSpace_fin.symm))

/-- The complex coordinate of the model plane. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { planeCoord.toLinearMap with
      invFun := fun z => WithLp.toLp 2 ![z.im, z.re]
      left_inv := fun w => by
        ext i
        fin_cases i <;> simp [planeCoord_apply]
      right_inv := fun z => by
        apply Complex.ext <;> simp [planeCoord_apply] }

theorem planeEquiv_apply (w : EuclideanSpace ℝ (Fin 2)) : planeEquiv w = planeCoord w := rfl

theorem planeEquiv_symm_apply (z : ℂ) :
    planeEquiv.symm z = WithLp.toLp 2 ![z.im, z.re] := rfl

/-- A change of coordinates of the disc, read in the plane. -/
def transMap (b c : Bool) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv.symm (cayley c (invCayley b (planeEquiv u)))

/-- The determinant of a complex number acting on the plane is its squared norm. -/
theorem det_mul_complex (h : ℂ →L[ℂ] ℂ) :
    LinearMap.det ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Complex.normSq (h 1) := by
  have e : ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (h 1) := by
    refine LinearMap.ext fun z => ?_
    show h z = h 1 * z
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- The change of coordinates between two preferred charts preserves orientation. -/
theorem det_tangentCoordChange_nonneg {x x₀ : Surface}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 ≤ LinearMap.det ((tangentCoordChange (𝓡∂ 2) x x₀ x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  classical
  set b := decide (val x ≠ 1) with hb
  set c := decide (val x₀ ≠ 1) with hc
  set w := extChartAt (𝓡∂ 2) x x with hw
  have hev : ∀ᶠ u in 𝓝[range (𝓡∂ 2)] w, planeEquiv u ∈ transDomain b c ∧
      (extChartAt (𝓡∂ 2) x₀ ∘ (extChartAt (𝓡∂ 2) x).symm) u = transMap b c u := by
    have hmem : ((extChartAt (𝓡∂ 2) x).symm ⁻¹' (extChartAt (𝓡∂ 2) x₀).source) ∈
        𝓝[range (𝓡∂ 2)] w := by
      have hnh : (extChartAt (𝓡∂ 2) x₀).source ∈ 𝓝 x :=
        (isOpen_extChartAt_source x₀).mem_nhds (by rwa [extChartAt_source])
      have h := extChartAt_preimage_mem_nhdsWithin (I := 𝓡∂ 2) (s := univ) (x := x)
        (by rwa [nhdsWithin_univ])
      simpa [hw] using h
    filter_upwards [hmem, self_mem_nhdsWithin] with u hu hur
    rw [mem_preimage, extChartAt_source] at hu
    have hv : ((𝓡∂ 2).symm u) ∈ ((chart b).symm ≫ₕ chart c).source := ⟨trivial, hu⟩
    obtain ⟨h1, h2⟩ := trans_spec hv
    have hp : toComplex ((𝓡∂ 2).symm u) = planeEquiv u := by
      have h := (𝓡∂ 2).right_inv hur
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      rw [planeEquiv_apply, planeCoord_apply, toComplex, h]
    rw [hp] at h1 h2
    refine ⟨h1, ?_⟩
    show (chart c ((chart b).symm ((𝓡∂ 2).symm u))).val = _
    refine planeEquiv.injective ?_
    rw [transMap, ContinuousLinearEquiv.apply_symm_apply, ← h2, planeEquiv_apply, planeCoord_apply]
    rfl
  have hwr : w ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨hwdom, hweq⟩ := hev.self_of_nhdsWithin hwr
  have hd : HasFDerivAt (fun z => cayley c (invCayley b z))
      (fderiv ℂ (fun z => cayley c (invCayley b z)) (planeEquiv w)) (planeEquiv w) :=
    ((differentiableOn_trans b c).differentiableAt
      ((isOpen_transDomain b c).mem_nhds hwdom)).hasFDerivAt
  set h := fderiv ℂ (fun z => cayley c (invCayley b z)) (planeEquiv w) with hh
  have hG : HasFDerivAt (transMap b c)
      ((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((h.restrictScalars ℝ).comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) w :=
    planeEquiv.symm.hasFDerivAt.comp w ((hd.restrictScalars ℝ).comp w planeEquiv.hasFDerivAt)
  have hF := (hG.hasFDerivWithinAt (s := range (𝓡∂ 2))).congr_of_eventuallyEq
    (hev.mono fun u hu => hu.2) hweq
  rw [tangentCoordChange_def, hF.fderivWithin ((𝓡∂ 2).uniqueDiffOn w hwr)]
  have e : (((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((h.restrictScalars ℝ).comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (planeEquiv.symm.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (planeEquiv.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun _ => rfl
  rw [e, LinearMap.det_conj, det_mul_complex]
  exact Complex.normSq_nonneg _

/-- The complex orientation of the disc. -/
def orientation : Manifold.Orientation (𝓡∂ 2) Surface where
  toFun _ := boundaryFrame.orientation
  locally_const x₀ := by
    filter_upwards [(chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
      (mem_chart_source _ x₀)] with x hx
    have hx₀ : x ∈ (extChartAt (𝓡∂ 2) x₀).source := by rwa [extChartAt_source]
    have hxx : x ∈ (extChartAt (𝓡∂ 2) x).source := mem_extChartAt_source x
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { (tangentCoordChange (𝓡∂ 2) x x₀ x).toLinearMap with
        invFun := tangentCoordChange (𝓡∂ 2) x₀ x x
        left_inv := fun v => by
          show tangentCoordChange (𝓡∂ 2) x₀ x x (tangentCoordChange (𝓡∂ 2) x x₀ x v) = v
          rw [tangentCoordChange_comp ⟨⟨hxx, hx₀⟩, hxx⟩, tangentCoordChange_self hxx]
        right_inv := fun v => by
          show tangentCoordChange (𝓡∂ 2) x x₀ x (tangentCoordChange (𝓡∂ 2) x₀ x x v) = v
          rw [tangentCoordChange_comp ⟨⟨hx₀, hxx⟩, hx₀⟩, tangentCoordChange_self hx₀] }
    refine ⟨A, fun v => rfl, ?_⟩
    refine (Orientation.map_eq_iff_det_pos boundaryFrame.orientation A (by simp)).2 ?_
    exact lt_of_le_of_ne (det_tangentCoordChange_nonneg hx) (LinearEquiv.isUnit_det' A).ne_zero.symm

/-- The formula of the map on the plane. -/
def discFormula (z : ℂ) : Fin 3 → ℂ :=
  ![⟨(3 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.re, -((1 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.im)⟩,
    ⟨(3 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.im, (1 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.re⟩,
    ⟨0, (1 - (z.re ^ 2 + z.im ^ 2)) ^ 2⟩]

theorem discFormula_eq : discFormula = fun z : ℂ =>
    ![(((3 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.re : ℝ) : ℂ) +
        ((-((1 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.im) : ℝ) : ℂ) * Complex.I,
      (((3 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.im : ℝ) : ℂ) +
        (((1 - (z.re ^ 2 + z.im ^ 2)) / 2 * z.re : ℝ) : ℂ) * Complex.I,
      (((1 - (z.re ^ 2 + z.im ^ 2)) ^ 2 : ℝ) : ℂ) * Complex.I] := by
  funext z k
  apply Complex.ext <;> fin_cases k <;> simp [discFormula, pow_two]

theorem contDiff_discFormula : ContDiff ℝ ∞ discFormula := by
  have hr : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have ho : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun z => (f z : ℂ) := fun f hf =>
    Complex.ofRealCLM.contDiff.comp hf
  rw [discFormula_eq]
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact (ho _ (((contDiff_const.sub ((hr.pow 2).add (hi.pow 2))).div_const 2).mul hr)).add
      ((ho _ (((contDiff_const.sub ((hr.pow 2).add (hi.pow 2))).div_const 2).mul hi).neg).mul
        contDiff_const)
  · exact (ho _ (((contDiff_const.sub ((hr.pow 2).add (hi.pow 2))).div_const 2).mul hi)).add
      ((ho _ (((contDiff_const.sub ((hr.pow 2).add (hi.pow 2))).div_const 2).mul hr)).mul
        contDiff_const)
  · exact (ho _ ((contDiff_const.sub ((hr.pow 2).add (hi.pow 2))).pow 2)).mul contDiff_const

/-- The real part of the differential of `x² + y²`, halved. -/
def dot (z h : ℂ) : ℝ := z.re * h.re + z.im * h.im

theorem deriv_discFormula_line (z h : ℂ) :
    HasDerivAt (fun t : ℝ => discFormula (z + t • h))
      ![⟨(3 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.re - dot z h * z.re,
          -((1 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.im - dot z h * z.im)⟩,
        ⟨(3 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.im - dot z h * z.im,
          (1 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.re - dot z h * z.re⟩,
        ⟨0, -4 * dot z h * (1 - (z.re ^ 2 + z.im ^ 2))⟩] 0 := by
  have hx : HasDerivAt (fun t : ℝ => z.re + t * h.re) h.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.re).const_add z.re
  have hy : HasDerivAt (fun t : ℝ => z.im + t * h.im) h.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.im).const_add z.im
  have hq := (hx.pow 2).add (hy.pow 2)
  have key := fun (f g : ℝ → ℝ) (f' g' : ℝ) (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) =>
    hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I)
  have e : (fun t : ℝ => discFormula (z + t • h)) = fun t : ℝ => fun k =>
      discFormula ⟨z.re + t * h.re, z.im + t * h.im⟩ k := by
    funext t k
    congr 1
    apply Complex.ext <;> simp
  rw [e, discFormula_eq]
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · refine ((key _ _ _ _ ((((hq.const_sub 3).div_const 2).mul hx))
      ((((hq.const_sub 1).div_const 2).mul hy).neg))).congr_deriv ?_
    apply Complex.ext <;> simp [dot, pow_two] <;> ring
  · refine ((key _ _ _ _ ((((hq.const_sub 3).div_const 2).mul hy))
      (((hq.const_sub 1).div_const 2).mul hx))).congr_deriv ?_
    apply Complex.ext <;> simp [dot, pow_two] <;> ring
  · refine ((((hq.const_sub 1).pow 2).ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    apply Complex.ext <;> simp [dot, pow_two] <;> ring

/-- The differential of the formula. -/
theorem fderiv_discFormula_apply (z h : ℂ) :
    fderiv ℝ discFormula z h =
      ![⟨(3 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.re - dot z h * z.re,
          -((1 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.im - dot z h * z.im)⟩,
        ⟨(3 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.im - dot z h * z.im,
          (1 - (z.re ^ 2 + z.im ^ 2)) / 2 * h.re - dot z h * z.re⟩,
        ⟨0, -4 * dot z h * (1 - (z.re ^ 2 + z.im ^ 2))⟩] := by
  have h1 : HasFDerivAt discFormula (fderiv ℝ discFormula z) z :=
    ((contDiff_discFormula.differentiable (by norm_num)) z).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have h3 : HasDerivAt (fun t : ℝ => discFormula (z + t • h)) (fderiv ℝ discFormula z h) 0 :=
    (h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp))
  exact h3.unique (deriv_discFormula_line z h)

theorem hasDerivAt_invCayley {b : Bool} {w : ℂ} (hw : w + Complex.I ≠ 0) :
    HasDerivAt (invCayley b) (centre b * (2 * Complex.I) / (w + Complex.I) ^ 2) w := by
  refine ((((hasDerivAt_id w).sub_const Complex.I).const_mul (centre b)).div
    ((hasDerivAt_id w).add_const Complex.I) hw).congr_deriv ?_
  simp only [id_eq]
  congr 1
  ring

/-- The scale of the chart at `p`. -/
def scale (b : Bool) (z : ℂ) : ℂ := -Complex.I * (centre b - z) ^ 2 / (2 * centre b)

theorem scale_eq {b : Bool} {z : ℂ} (hz : z ≠ centre b) :
    centre b * (2 * Complex.I) / (cayley b z + Complex.I) ^ 2 = scale b z := by
  have h0 : centre b - z ≠ 0 := sub_ne_zero.2 fun h => hz h.symm
  have hc := centre_ne_zero b
  have h1 : cayley b z + Complex.I = Complex.I * (2 * centre b) / (centre b - z) := by
    rw [cayley, eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0]; ring
  rw [h1, scale, div_pow, div_div_eq_mul_div]
  field_simp
  linear_combination Complex.I_sq

/-- On the circle the scale is a positive multiple of `i z`. -/
theorem scale_boundary (b : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    scale b z = ((‖centre b - z‖ ^ 2 / 2 : ℝ) : ℂ) * (Complex.I * z) := by
  have h1 : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz]
    norm_num
  have hcc : (starRingEnd ℂ) (centre b) = centre b := by cases b <;> simp [centre]
  have hc2 : centre b * centre b = 1 := by cases b <;> simp [centre]
  have hc := centre_ne_zero b
  rw [scale, Complex.sq_norm, Complex.ofReal_div, ← Complex.mul_conj, map_sub, hcc]
  push_cast
  field_simp
  linear_combination (centre b - z) * centre b * h1 - (centre b - z) * z * hc2

/-- The index of the preferred chart. -/
def index (p : Surface) : Bool :=
  haveI := Classical.propDecidable (val p = 1)
  decide (val p ≠ 1)

theorem val_ne_centre (p : Surface) : val p ≠ centre (index p) := by
  unfold index
  by_cases h : val p = 1 <;> simp [h, centre]
  norm_num

theorem chartAt_eq (p : Surface) : chartAt (EuclideanHalfSpace 2) p = chart (index p) := by
  unfold index
  show chart _ = chart _
  congr

/-- The writing of `val` in the preferred chart. -/
theorem writtenInExtChartAt_val (p : Surface) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ range (𝓡∂ 2)) :
    writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) p val v = invCayley (index p) (planeEquiv v) := by
  have h := (𝓡∂ 2).right_inv hv
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend,
    chartAt_self_eq, chartAt_eq]
  show val ((chart (index p)).symm ((𝓡∂ 2).symm v)) = _
  rw [val_chart_symm, planeEquiv_apply, planeCoord_apply, toComplex, h]

theorem chart_point (p : Surface) :
    planeEquiv (extChartAt (𝓡∂ 2) p p) = cayley (index p) (val p) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_eq]
  show planeEquiv ((chart (index p) p).val) = _
  rw [planeEquiv_apply, planeCoord_apply, ← toComplex_chart]
  rfl

theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ val := by
  intro p
  refine contMDiffAt_iff.2 ⟨continuous_val.continuousAt, ?_⟩
  have hw : planeEquiv (extChartAt (𝓡∂ 2) p p) + Complex.I ≠ 0 := by
    rw [chart_point]
    exact add_I_ne_zero (im_cayley_nonneg _ p)
  have ho : IsOpen {w : ℂ | w + Complex.I ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hd : DifferentiableOn ℂ (invCayley (index p)) {w : ℂ | w + Complex.I ≠ 0} := fun w hw =>
    (hasDerivAt_invCayley hw).differentiableAt.differentiableWithinAt
  have hg : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
      invCayley (index p) (planeEquiv v)) (extChartAt (𝓡∂ 2) p p) :=
    (((hd.contDiffOn ho).restrict_scalars ℝ).contDiffAt (ho.mem_nhds hw)).comp _
      (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).contDiff.contDiffAt
  exact hg.contDiffWithinAt.congr (fun v hv => writtenInExtChartAt_val p hv)
    (writtenInExtChartAt_val p (mem_range_self _))

theorem mfderiv_val (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p v = scale (index p) (val p) * planeEquiv v := by
  have hmem : extChartAt (𝓡∂ 2) p p ∈ range (𝓡∂ 2) :=
    extChartAt_target_subset_range p (mem_extChartAt_target p)
  rw [((contMDiff_val.mdifferentiable (by norm_num)) p).mfderiv]
  have hw : planeEquiv (extChartAt (𝓡∂ 2) p p) + Complex.I ≠ 0 := by
    rw [chart_point]
    exact add_I_ne_zero (im_cayley_nonneg _ p)
  have h1 := ((hasDerivAt_invCayley (b := index p) hw).hasFDerivAt.restrictScalars ℝ).comp
    (extChartAt (𝓡∂ 2) p p) planeEquiv.hasFDerivAt
  have h2 := (h1.hasFDerivWithinAt (s := range (𝓡∂ 2))).congr
    (fun v hv => writtenInExtChartAt_val p hv) (writtenInExtChartAt_val p hmem)
  rw [h2.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hmem)]
  show planeEquiv v * _ = _
  rw [chart_point, scale_eq (val_ne_centre p), mul_comm]

/-- The map of the disc. -/
def discMap (p : Surface) : Fin 3 → ℂ := discFormula (val p)

theorem contMDiff_discMap : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ discMap :=
  contDiff_discFormula.contMDiff.comp contMDiff_val

theorem mfderiv_discMap (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap p v =
      fderiv ℝ discFormula (val p) (scale (index p) (val p) * planeEquiv v) := by
  have h := ((contDiff_discFormula.differentiable (by norm_num)) (val p)).hasFDerivAt.hasMFDerivAt.comp
    p ((contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  rw [← mfderiv_val]
  exact DFunLike.congr_fun h.mfderiv v

/-- The factor by which the chart stretches at a boundary point. -/
def stretch (p : Surface) : ℝ := ‖centre (index p) - val p‖ ^ 2 / 2

theorem stretch_pos (p : Surface) : 0 < stretch p :=
  div_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (val_ne_centre p).symm)) 2) two_pos

theorem planeEquiv_single_zero : planeEquiv (EuclideanSpace.single 0 (1 : ℝ)) = Complex.I := by
  apply Complex.ext <;> simp [planeEquiv_apply, planeCoord_apply]

theorem planeEquiv_single_one : planeEquiv (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
  apply Complex.ext <;> simp [planeEquiv_apply, planeCoord_apply]

/-- The vector `(-y, x, 0)`. -/
def tangentVector (z : ℂ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-z.im, z.re, 0]

theorem sq_add_sq {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (val p).re ^ 2 + (val p).im ^ 2 = 1 := by
  rw [pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm, (mem_boundary_iff p).1 hp,
    one_pow]

/-- Along the boundary. -/
theorem mfderiv_discMap_along {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap p (EuclideanSpace.single 1 (1 : ℝ))) = stretch p • Flat.real (tangentVector (val p)) := by
  show mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap p (EuclideanSpace.single 1 (1 : ℝ)) = _
  rw [mfderiv_discMap, planeEquiv_single_one, mul_one,
    scale_boundary _ ((mem_boundary_iff p).1 hp), fderiv_discFormula_apply, sq_add_sq hp]
  change _ = stretch p • Flat.real (tangentVector (val p))
  rw [show ‖centre (index p) - val p‖ ^ 2 / 2 = stretch p from rfl]
  have hd : dot (val p) ((stretch p : ℂ) * (Complex.I * val p)) = 0 := by
    simp [dot]
    ring
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [hd, tangentVector, Flat.real_apply] <;> ring

/-- Into the disc. -/
theorem mfderiv_discMap_into {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap p (EuclideanSpace.single 0 (1 : ℝ))) = stretch p • Complex.I • Flat.real (tangentVector (val p)) := by
  show mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap p (EuclideanSpace.single 0 (1 : ℝ)) = _
  have h2 := sq_add_sq hp
  rw [mfderiv_discMap, planeEquiv_single_zero,
    scale_boundary _ ((mem_boundary_iff p).1 hp), fderiv_discFormula_apply, h2]
  rw [show ‖centre (index p) - val p‖ ^ 2 / 2 = stretch p from rfl]
  have hd : dot (val p) ((stretch p : ℂ) * (Complex.I * val p) * Complex.I) = -stretch p := by
    simp [dot]
    linear_combination -stretch p * h2
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [hd, tangentVector, Flat.real_apply] <;> ring

theorem discMap_boundary {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    discMap p = Flat.real (WithLp.toLp 2 ![(val p).re, (val p).im, 0]) := by
  have h2 := sq_add_sq hp
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [discMap, discFormula, Flat.real_apply, h2] <;> ring

theorem norm_lt_one {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    (val p).re ^ 2 + (val p).im ^ 2 < 1 := by
  have h : p ∉ (𝓡∂ 2).boundary Surface :=
    Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) hp
  rw [mem_boundary_iff] at h
  rw [pow_two, pow_two, ← Complex.normSq_apply, ← Complex.sq_norm]
  have := norm_val_le p
  nlinarith [norm_nonneg (val p), lt_of_le_of_ne this h]

theorem discMap_notMem {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    discMap p ∉ range Flat.real := by
  rintro ⟨x, hx⟩
  have h := congrArg Complex.im (congrFun hx 2)
  have := norm_lt_one hp
  simp [discMap, discFormula, Flat.real_apply] at h
  nlinarith [sq_nonneg (1 - ((val p).re ^ 2 + (val p).im ^ 2))]

/-- The centre of the disc. -/
def middle : Surface := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem val_middle : val middle = 0 := rfl

theorem middle_mem_interior : middle ∈ (𝓡∂ 2).interior Surface := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint middle with h | h
  · exact h
  · exact absurd ((mem_boundary_iff middle).1 h) (by simp [val_middle])

theorem index_middle : index middle = true := by
  unfold index
  simp [val_middle]

/-- The point `(1, 0, 0, 0)` of the first half of the chain. -/
def chainPoint : EuclideanHalfSpace 4 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The only meeting point with the chain. -/
theorem eq_middle {p : Surface} {w : Flat.Chain} (hp : p ∈ (𝓡∂ 2).interior Surface)
    (h : discMap p = Flat.chainMap w) : p = middle ∧ w = Sum.inl chainPoint := by
  have hlt := norm_lt_one hp
  obtain ⟨e, v, he, hw, hm⟩ : ∃ (e : ℝ) (v : EuclideanHalfSpace 4), (e = 1 ∨ e = -1) ∧
      (e = 1 → w = Sum.inl v) ∧ Flat.chainMap w = Flat.halfLinear e v.val := by
    rcases w with v | v
    · exact ⟨1, v, Or.inl rfl, fun _ => rfl, rfl⟩
    · exact ⟨-1, v, Or.inr rfl, fun h => absurd h (by norm_num), rfl⟩
  rw [hm, Flat.halfLinear_apply] at h
  obtain ⟨h0r, h0i⟩ := Complex.ext_iff.1 (congrFun h 0)
  obtain ⟨h1r, h1i⟩ := Complex.ext_iff.1 (congrFun h 1)
  obtain ⟨h2r, h2i⟩ := Complex.ext_iff.1 (congrFun h 2)
  simp [discMap, discFormula] at h0r h0i h1r h1i h2r h2i
  have hy : (val p).im = 0 := by
    rcases h0i with h | h
    · linarith
    · exact h
  have hx : (val p).re = 0 := by
    rcases h1i with h | h
    · linarith
    · exact h
  rw [hx, hy] at h0r h1r h2i
  have hv0 : (0 : ℝ) ≤ v.val 0 := v.2
  have he1 : e = 1 := by
    rcases he with rfl | rfl
    · rfl
    · norm_num at h2i; linarith
  subst he1
  refine ⟨val_injective (Complex.ext hx hy), ?_⟩
  rw [hw rfl]
  refine congrArg Sum.inl (Subtype.ext ?_)
  ext k
  fin_cases k <;> simp [chainPoint] <;> norm_num at * <;> linarith

theorem discMap_middle : discMap middle = Flat.chainMap (Sum.inl chainPoint) := by
  show discMap middle = Flat.halfLinear 1 chainPoint.val
  rw [Flat.halfLinear_apply]
  funext k
  fin_cases k <;> apply Complex.ext <;> simp [discMap, discFormula, val_middle, chainPoint]

/-- The coordinates of a vector of `ℂ³` in the frame. -/
theorem frame_repr (v : Fin 3 → ℂ) (i : Fin (finrank ℝ (Fin 3 → ℂ))) :
    Flat.frame.repr v i =
      if (i : ℕ) % 2 = 0 then (v ⟨(i : ℕ) / 2, by
        have h := i.2; simp only [Flat.finrank_complex_three] at h; omega⟩).re
      else (v ⟨(i : ℕ) / 2, by
        have h := i.2; simp only [Flat.finrank_complex_three] at h; omega⟩).im := by
  rw [Flat.frame, Basis.repr_reindex_apply, Basis.smulTower_repr]
  rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h2 | h2 <;>
    simp [Complex.coe_basisOneI_repr, finProdFinEquiv, Fin.divNat, Fin.modNat, h2]

/-- The two frames side by side. -/
def jointFrame : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)))) ℝ
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :=
  (boundaryFrame.prod Flat.frameFour).reindex (Orientation.finSumFinrankEquiv ℝ _ _)

theorem finrank_joint :
    finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) = 6 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

theorem jointFrame_apply (i : Fin 6) : jointFrame (i.cast finrank_joint.symm) =
    ![(EuclideanSpace.single 1 1, 0), (EuclideanSpace.single 0 1, 0),
      (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1),
      (0, EuclideanSpace.single 2 1), (0, EuclideanSpace.single 3 1)] i := by
  fin_cases i <;>
    simp [jointFrame, boundaryFrame, Flat.frameFour, Orientation.finSumFinrankEquiv, Fin.addCases,
      finSumFinEquiv] <;>
    congr 1 <;> ext <;> simp

/-- The differentials of the disc and the chain at the meeting point. -/
def crossing : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) →ₗ[ℝ] (Fin 3 → ℂ) :=
  Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) discMap Flat.chainMap middle
    (Sum.inl chainPoint)

theorem crossing_apply (u : EuclideanSpace ℝ (Fin 2)) (ν : EuclideanSpace ℝ (Fin 4)) :
    crossing (u, ν) = ![⟨3 / 4 * u 0 + ν 1, u 1 / 4⟩, ⟨-(3 / 4) * u 1 + ν 2, u 0 / 4⟩,
      ⟨ν 3, ν 0⟩] := by
  show (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap middle u) +
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Flat.chainMap (Sum.inl chainPoint) ν) = _
  rw [mfderiv_discMap, Flat.mfderiv_chainMap_inl, Flat.halfLinear_apply, val_middle,
    fderiv_discFormula_apply, index_middle]
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [dot, scale, centre, planeEquiv_apply, planeCoord_apply] <;> ring

theorem crossing_injective : Function.Injective crossing := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u, ν⟩ h
  rw [crossing_apply] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Complex.ext_iff] at h0 h1 h2
  refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp <;> linarith [h0.1, h0.2, h1.1, h1.2,
    h2.1, h2.2]

theorem crossing_bijective : Function.Bijective crossing :=
  ⟨crossing_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_joint, Flat.finrank_complex_three])).1 crossing_injective⟩

theorem sign_crossing : Manifold.intersectionSign orientation Flat.chainOrientation Flat.ambient
    discMap Flat.chainMap middle (Sum.inl chainPoint) = -1 := by
  have hb := crossing_bijective
  rw [Manifold.intersectionSign, dif_pos ⟨discMap_middle, hb⟩, if_neg]
  intro h
  have e4 : (Matrix.of fun a c : Fin 4 => Flat.frameFour
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm c) a) = 1 := by
    ext a c
    simp [Flat.frameFour, EuclideanSpace.basisFun_apply, Matrix.one_apply]
  have hF : Flat.frameFour.orientation = (Manifold.Orientation.euclidean 4).toFun 0 :=
    (Manifold.orientation_eq_euclidean_iff Flat.frameFour 0).2
      (by rw [e4, Matrix.det_one]; exact one_pos)
  have hc : Flat.chainOrientation.toFun (Sum.inl chainPoint) = -Flat.frameFour.orientation :=
    (congrArg Neg.neg hF).symm
  rw [hc] at h
  have h' : Orientation.reindex ℝ (Fin 3 → ℂ) (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
      (Orientation.map _ (LinearEquiv.ofBijective _ hb)
        (Orientation.prod boundaryFrame.orientation (-Flat.frameFour.orientation))) =
      Flat.frame.orientation := h
  rw [Orientation.prod_neg_right, Orientation.prod_basis_orientation, Orientation.map_neg,
    Orientation.reindex_neg, ← Basis.orientation_map, ← Basis.orientation_reindex] at h'
  refine (Basis.orientation_ne_iff_eq_neg _ _).2 h'.symm ?_
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    ← Matrix.det_reindex_self (finCongr Flat.finrank_complex_three)]
  have e : Matrix.reindex (finCongr Flat.finrank_complex_three)
      (finCongr Flat.finrank_complex_three) (Flat.frame.toMatrix
        ((jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
          (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq))) =
      !![0, 3/4, 0, 1, 0, 0; 1/4, 0, 0, 0, 0, 0; -(3/4), 0, 0, 0, 1, 0; 0, 1/4, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 1; 0, 0, 1, 0, 0, 0] := by
    ext i j
    have hj : (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq).symm
        ((finCongr Flat.finrank_complex_three).symm j) = j.cast finrank_joint.symm := Fin.ext rfl
    have ha : (jointFrame.map (LinearEquiv.ofBijective _ hb)).reindex
          (finCongr (LinearEquiv.ofBijective _ hb).finrank_eq)
          ((finCongr Flat.finrank_complex_three).symm j) =
        crossing (jointFrame (j.cast finrank_joint.symm)) := by
      rw [Basis.reindex_apply, hj, Basis.map_apply]
      rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, ha, jointFrame_apply,
      frame_repr]
    fin_cases i <;> fin_cases j <;> simp [crossing_apply]
  rw [show (boundaryFrame.prod Flat.frameFour).reindex (Orientation.finSumFinrankEquiv ℝ _ _) = jointFrame
    from rfl, e]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

end SkeinsOnBranes.Disc
