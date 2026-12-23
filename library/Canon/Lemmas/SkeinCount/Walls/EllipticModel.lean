/-
Lemmas only: the branch and the smoothing of an elliptic crossing, and the surfaces they fill.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The elliptic model

The branch of an elliptic crossing meets `ℝ³` only at the parameter zero and the chain plane only
at the origin; the smoothing of radius `r` meets the chain plane only on the circle of radius `r`,
which it carries to the circle of radius `2r` of the plane `x₃ = 0`.  A point of a surface reached
from the plane with invertible derivative is interior, and there the sign of the determinant is
the same in all charts.

* `SkeinsOnBranes.mem_interior_of_det_ne_zero`, `SkeinsOnBranes.det_fderiv_coord_nonneg`.
-/

open Set Filter Topology EuclideanHalfSpace
open scoped Manifold ContDiff ComplexConjugate
open Canon.Models.CayleyDisc (planeCoord planeCoord_apply)

noncomputable section

namespace SkeinsOnBranes

/-! ### The model maps -/

/-- The branch is in the chain plane exactly at the origin. -/
theorem ellipticBranch_chainPlane_iff (t : ℝ) (w : ℂ) :
    (ellipticBranch t w 0).im = 0 ∧ (ellipticBranch t w 1).im = 0 ↔ w = 0 := by
  simp [ellipticBranch, Complex.ext_iff, and_comm]

/-- A point of the branch in `ℝ³` is the origin at parameter zero. -/
theorem ellipticBranch_forall_im_eq_zero {t : ℝ} {w : ℂ}
    (h : ∀ k, (ellipticBranch t w k).im = 0) : w = 0 ∧ t = 0 :=
  ⟨(ellipticBranch_chainPlane_iff t w).1 ⟨h 0, h 1⟩, by simpa [ellipticBranch] using h 2⟩

/-- On the circle of radius `r` the inversion is the conjugation. -/
theorem sq_div_eq_conj {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r) :
    (r : ℂ) ^ 2 / w = conj w := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ hr.ne')
  rw [div_eq_iff hw0, Complex.conj_mul', hw]

/-- The smoothing carries its circle to the circle of radius `2r` of the plane `x₃ = 0`. -/
theorem ellipticSmoothing_of_norm_eq {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r) :
    ellipticSmoothing r w = ![((2 * w.re : ℝ) : ℂ), ((2 * w.im : ℝ) : ℂ), 0] := by
  funext k
  fin_cases k <;> simp [ellipticSmoothing, sq_div_eq_conj hr hw, Complex.ext_iff] <;> ring

/-- The smoothing is in the chain plane only on its circle. -/
theorem norm_eq_of_ellipticSmoothing_chainPlane {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : w ∈ ellipticDomain r) (h0 : (ellipticSmoothing r w 0).im = 0)
    (h1 : (ellipticSmoothing r w 1).im = 0) : ‖w‖ = r := by
  have hn : r ≤ ‖w‖ := hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hr.trans_le hn)
  have hq : (r : ℂ) ^ 2 / w = ((r ^ 2 / ‖w‖ ^ 2 : ℝ) : ℂ) * conj w := by
    rw [div_eq_iff hw0, mul_assoc, Complex.conj_mul']
    push_cast
    rw [div_mul_cancel₀]
    exact pow_ne_zero 2 (by exact_mod_cast (norm_pos_iff.2 hw0).ne')
  simp only [ellipticSmoothing, Matrix.cons_val_zero, Matrix.cons_val_one, hq] at h0 h1
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im] at h0 h1
  have hc : r ^ 2 / ‖w‖ ^ 2 = 1 := by
    by_contra hne
    have a : w.im * (1 - r ^ 2 / ‖w‖ ^ 2) = 0 := by linarith
    have b : w.re * (1 - r ^ 2 / ‖w‖ ^ 2) = 0 := by linarith
    exact hw0 (Complex.ext ((mul_eq_zero.1 b).resolve_right (sub_ne_zero.2 (Ne.symm hne)))
      ((mul_eq_zero.1 a).resolve_right (sub_ne_zero.2 (Ne.symm hne))))
  rw [div_eq_one_iff_eq (pow_ne_zero 2 (norm_pos_iff.2 hw0).ne')] at hc
  nlinarith

/-- The complex derivative of the smoothing. -/
theorem hasDerivAt_ellipticSmoothing {r : ℝ} {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (ellipticSmoothing r)
      ![1 - (r : ℂ) ^ 2 / w ^ 2, -Complex.I * (1 + (r : ℂ) ^ 2 / w ^ 2), 0] w := by
  have hdiv : HasDerivAt (fun v : ℂ => (r : ℂ) ^ 2 / v) (-((r : ℂ) ^ 2 / w ^ 2)) w := by
    have := (hasDerivAt_inv hw).const_mul ((r : ℂ) ^ 2)
    simpa [div_eq_mul_inv] using this
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · simpa [ellipticSmoothing, sub_eq_add_neg] using (hasDerivAt_id w).fun_add hdiv
  · simpa [ellipticSmoothing] using ((hasDerivAt_id w).fun_sub hdiv).const_mul (-Complex.I)
  · simpa [ellipticSmoothing] using hasDerivAt_const w (0 : ℂ)

/-- The derivative of the smoothing does not vanish. -/
theorem deriv_ellipticSmoothing_ne_zero {r : ℝ} {w : ℂ} :
    ![1 - (r : ℂ) ^ 2 / w ^ 2, -Complex.I * (1 + (r : ℂ) ^ 2 / w ^ 2), 0] ≠ (0 : Fin 3 → ℂ) := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_eq_zero, neg_eq_zero,
    Complex.I_ne_zero, false_or] at h0 h1
  have : (2 : ℂ) = 0 := by linear_combination h0 + h1
  norm_num at this

/-- The derivative of the smoothing on the clockwise tangent of its circle. -/
theorem smul_deriv_ellipticSmoothing_of_norm_eq {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r) :
    (-Complex.I * w) • ![1 - (r : ℂ) ^ 2 / w ^ 2, -Complex.I * (1 + (r : ℂ) ^ 2 / w ^ 2), 0] =
      ![((2 * w.im : ℝ) : ℂ), ((-(2 * w.re) : ℝ) : ℂ), 0] := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ hr.ne')
  have hq : w * ((r : ℂ) ^ 2 / w ^ 2) = conj w := by
    rw [← sq_div_eq_conj hr hw]
    field_simp
  have e0 : (-Complex.I * w) * (1 - (r : ℂ) ^ 2 / w ^ 2) = -Complex.I * (w - conj w) := by
    rw [← hq]
    ring
  have e1 : (-Complex.I * w) * (-Complex.I * (1 + (r : ℂ) ^ 2 / w ^ 2)) = -(w + conj w) := by
    rw [← hq]
    ring_nf
    rw [Complex.I_sq]
    ring
  funext k
  fin_cases k
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Fin.zero_eta]
    rw [e0]
    simp [Complex.ext_iff]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one]
    rw [e1]
    simp [Complex.ext_iff]
    ring
  · simp

/-! ### Surfaces -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

omit [BorderedRiemannSurface S] in
/-- The complex coordinate of a chart is the plane coordinate of its extension. -/
theorem toComplex_chartAt_eq (q p : S) :
    toComplex (chartAt (EuclideanHalfSpace 2) q p) = planeCoord (extChartAt (𝓡∂ 2) q p) := by
  rw [planeCoord_apply]
  rfl

/-- A point with invertible derivative from the plane in its chart is interior. -/
theorem mem_interior_of_det_ne_zero {ψ : ℂ → S} {z : ℂ}
    (hψ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ z)
    (hdet : LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ψ z) ∘ ψ) z :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ψ z ∈ (𝓡∂ 2).interior S := by
  set G := toComplex ∘ chartAt (EuclideanHalfSpace 2) (ψ z) ∘ ψ with hG
  have hGs : ContDiffAt ℝ ∞ G z := by
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (extChartAt (𝓡∂ 2) (ψ z))
        (ψ z) := contMDiffAt_extChartAt
    have h2 := (planeCoord.contMDiff.contMDiffAt.comp (ψ z) h1).comp z hψ
    rw [contMDiffAt_iff_contDiffAt] at h2
    refine h2.congr_of_eventuallyEq (.of_eq ?_)
    funext y
    exact toComplex_chartAt_eq (ψ z) (ψ y)
  have hstrict := hGs.hasStrictFDerivAt (by simp)
  have hsurj : (fderiv ℝ G z).range = ⊤ :=
    LinearMap.range_eq_top.2
      (LinearMap.equivOfDetNeZero _ hdet).surjective
  have hmap := hstrict.map_nhds_eq_of_surj hsurj
  have hnn : {v : ℂ | 0 ≤ v.im} ∈ 𝓝 (G z) := by
    rw [← hmap, mem_map]
    exact Filter.univ_mem' fun y => (chartAt (EuclideanHalfSpace 2) (ψ z) (ψ y)).2
  have hpos : 0 < (G z).im := by
    have := mem_interior_iff_mem_nhds.2 hnn
    rwa [Complex.interior_setOfPred_le_im] at this
  exact (mem_interior_iff_chart (chart_mem_atlas _ _) (mem_chart_source _ _)).2 hpos

/-- The determinant of a parametrisation at an interior point has one sign in all the charts. -/
theorem det_fderiv_coord_nonneg {ψ : ℂ → S} {z : ℂ}
    (hψ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ z) {q : S}
    (hq : ψ z ∈ (chartAt (EuclideanHalfSpace 2) q).source)
    (hdet : 0 < LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (ψ z) ∘ ψ) z :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :
    0 ≤ LinearMap.det ((fderiv ℝ (fun y => toComplex (chartAt (EuclideanHalfSpace 2) q (ψ y))) z :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  have hint := mem_interior_of_det_ne_zero hψ hdet.ne'
  set e := chartAt (EuclideanHalfSpace 2) q with he
  set e' := chartAt (EuclideanHalfSpace 2) (ψ z) with he'
  set G' := toComplex ∘ e' ∘ ψ with hG'
  set T := toComplex ∘ (e ∘ e'.symm) ∘ ofComplex with hT
  set Z := {u : ℂ | 0 < u.im ∧ ofComplex u ∈ (e'.symm ≫ₕ e).source} with hZ
  have hp : G' z ∈ Z := by
    refine ⟨(mem_interior_iff_chart (chart_mem_atlas _ _) (mem_chart_source _ _)).1 hint, ?_⟩
    show ofComplex (toComplex (e' (ψ z))) ∈ _
    rw [ofComplex_toComplex, OpenPartialHomeomorph.trans_source]
    exact ⟨e'.map_source (mem_chart_source _ _), by
      rw [mem_preimage, e'.left_inv (mem_chart_source _ _)]; exact hq⟩
  have hZo : IsOpen Z := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((e'.symm ≫ₕ e).open_source.preimage continuous_ofComplex)
  have hTd : DifferentiableAt ℂ T (G' z) :=
    (BorderedRiemannSurface.isHolomorphicInside e' (chart_mem_atlas _ _) e (chart_mem_atlas _ _)).differentiableAt
      (hZo.mem_nhds hp)
  have hGd : DifferentiableAt ℝ G' z := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.det_zero' Complex.basisOneI] at hdet
    exact lt_irrefl _ hdet
  have hev : (fun y => toComplex (e (ψ y))) =ᶠ[𝓝 z] T ∘ G' := by
    filter_upwards [hψ.continuousAt.preimage_mem_nhds
      (e'.open_source.mem_nhds (mem_chart_source _ _))] with y hy
    simp only [hT, hG', Function.comp_apply, ofComplex_toComplex, e'.left_inv hy]
  rw [hev.fderiv_eq, (hTd.hasFDerivAt.restrictScalars ℝ |>.comp z hGd.hasFDerivAt).fderiv,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_nonneg ?_ hdet.le
  show 0 ≤ LinearMap.det ((fderiv ℂ T (G' z)).toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- The half-plane touching the disc of radius `r` at `w` is outside it. -/
theorem tangentHalfPlane_subset {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r) :
    {z : ℂ | r ^ 2 ≤ z.re * w.re + z.im * w.im} ⊆ ellipticDomain r := by
  intro z hz
  show r ≤ ‖z‖
  have h1 : z.re * w.re + z.im * w.im ≤ ‖z‖ * ‖w‖ := by
    have := Complex.re_le_norm (z * conj w)
    simpa [Complex.norm_conj, Complex.mul_re] using this
  rw [hw] at h1
  have hz' : r ^ 2 ≤ z.re * w.re + z.im * w.im := hz
  nlinarith

/-- The plane outside a disc has unique derivatives. -/
theorem uniqueDiffWithinAt_tangentHalfPlane {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ = r) :
    UniqueDiffWithinAt ℝ {z : ℂ | r ^ 2 ≤ z.re * w.re + z.im * w.im} w := by
  have hwsq : w.re * w.re + w.im * w.im = r ^ 2 := by
    rw [← hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine uniqueDiffWithinAt_convex ?_ ?_ (subset_closure (by simp only [mem_ofPred_eq, hwsq, le_refl]))
  · exact convex_halfSpace_ge (f := fun z : ℂ => z.re * w.re + z.im * w.im)
      ⟨fun a b => by simp only [Complex.add_re, Complex.add_im]; ring,
        fun c a => by simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]; ring⟩ _
  · refine ⟨2 * w, mem_interior.2 ⟨{z | r ^ 2 < z.re * w.re + z.im * w.im},
      fun z (hz : r ^ 2 < _) => show r ^ 2 ≤ _ from hz.le,
      isOpen_lt continuous_const (by fun_prop), ?_⟩⟩
    show r ^ 2 < _
    simp
    nlinarith

end SkeinsOnBranes
