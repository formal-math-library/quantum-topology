/-
The orientations of the plane and the signs of the coordinate changes along sides.
-/
import Canon.Lemmas.NormalSurfaces.Surface.SimplexClassChange
import Canon.Lemmas.NormalSurfaces.Surface.SideChart
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Signs of coordinate changes along sides

The exponential of a side is holomorphic, so it keeps the orientation of the plane; the turn of a
strip keeps it exactly when the side is reversed.  So the classes in local homology of two charts
of a surface related by these maps correspond with these signs.

## Main definitions and results

* `NormalSurfaces.planeOrientation`: the two orientations of the plane by a Boolean.
* `NormalSurfaces.exists_fderiv_sideExp`, `NormalSurfaces.exists_fderiv_sideExp_turnPlane`: the
  signs of the derivatives.
* `NormalSurfaces.hasSimplexClass_planeChart_change`: classes in two charts.
-/

open Set Metric Module AlgebraicTopology Complex
open scoped Real ComplexConjugate Topology

noncomputable section

namespace NormalSurfaces

/-- The standard orientation of the plane for `false`, the other one for `true`. -/
def planeOrientation (b : Bool) : Orientation ℝ ℂ (Fin 2) :=
  if b then -Complex.orientation else Complex.orientation

/-- The other orientation. -/
theorem planeOrientation_not (b : Bool) : planeOrientation (!b) = -planeOrientation b := by
  cases b
  · simp [planeOrientation]
  · simp only [planeOrientation, Bool.not_true, Bool.false_eq_true, if_true, if_false]
    induction Complex.orientation using Module.Ray.ind with
    | h v hv => simp [neg_rayOfNeZero]

/-- A linear automorphism of the plane on the two orientations. -/
theorem map_planeOrientation {L : ℂ ≃L[ℝ] ℂ} {r : Bool}
    (h : 0 < LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ↔ r = false) (b : Bool) :
    Orientation.map (Fin 2) L.toLinearEquiv (planeOrientation b) =
      planeOrientation (b ^^ r) := by
  rw [orientation_map_eq finrank_real_complex]
  cases r <;> simp [h, planeOrientation_not]

/-- A nonzero complex derivative keeps the orientation. -/
theorem exists_fderiv_of_hasDerivAt {φ : ℂ → ℂ} {c z : ℂ} (hc : c ≠ 0) (h : HasDerivAt φ c z) :
    ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt φ (L : ℂ →L[ℝ] ℂ) z ∧
      0 < LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
  refine ⟨((LinearMap.lsmul ℂ ℂ c).restrictScalars ℝ |> LinearEquiv.ofBijective)
    ⟨mul_right_injective₀ hc, mul_left_surjective₀ hc⟩ |>.toContinuousLinearEquiv, ?_, ?_⟩
  · refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => mul_comm v c
  · have : 0 < Algebra.norm ℝ c := by
      rw [Algebra.norm_complex_apply]
      exact normSq_pos.2 hc
    exact this

/-- The exponential of a side keeps the orientation. -/
theorem exists_fderiv_sideExp {n : ℕ} (hn : n ≠ 0) (k : ℕ) (z : ℂ) :
    ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt (sideExp n k) (L : ℂ →L[ℝ] ℂ) z ∧
      0 < LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
  refine exists_fderiv_of_hasDerivAt ?_
    ((((hasDerivAt_id z).const_add (k : ℂ)).const_mul (((2 * π / n : ℝ) : ℂ) * I)).cexp)
  simp only [ne_eq, mul_eq_zero, exp_ne_zero, false_or, ofReal_eq_zero, I_ne_zero, or_false,
    one_ne_zero]
  exact (div_pos Real.two_pi_pos (by exact_mod_cast hn.bot_lt)).ne'

/-- The exponential after the turn keeps the orientation exactly for a reversed side. -/
theorem exists_fderiv_sideExp_turnPlane {n : ℕ} (hn : n ≠ 0) (k : ℕ) (b : Bool) (z : ℂ) :
    ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt (fun w => sideExp n k (turnPlane b w)) (L : ℂ →L[ℝ] ℂ) z ∧
      (0 < LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ↔ (!b) = false) := by
  obtain ⟨L, hL, hdet⟩ := exists_fderiv_sideExp hn k (turnPlane b z)
  cases b
  · refine ⟨conjCLE.trans L, hL.comp z conjCLE.hasFDerivAt, ?_⟩
    have : LinearMap.det ((conjCLE.trans L).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) * -1 := by
      rw [← det_conjLIE, ← LinearMap.det_comp]
      rfl
    simp only [this, Bool.not_false, Bool.true_eq_false, iff_false, not_lt]
    linarith
  · refine ⟨(ContinuousLinearEquiv.neg ℝ).trans L, ?_, ?_⟩
    · have h : HasFDerivAt (fun w => turnPlane true w)
          ((ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z := by
        refine (((hasFDerivAt_id (𝕜 := ℝ) z).neg).const_add (1 : ℂ)).congr_of_eventuallyEq ?_
        exact Filter.Eventually.of_forall fun w => (turnPlane_true_apply w).trans
            (sub_eq_add_neg 1 w)
      exact hL.comp z h
    · have : LinearMap.det (((ContinuousLinearEquiv.neg ℝ).trans L).toLinearEquiv :
          ℂ →ₗ[ℝ] ℂ) = LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
        rw [show (((ContinuousLinearEquiv.neg ℝ).trans L).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
          (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((-1 : ℝ) • LinearMap.id) by ext v; simp,
          LinearMap.det_comp, LinearMap.det_smul, finrank_real_complex, LinearMap.det_id]
        norm_num
      exact ⟨fun _ => rfl, fun _ => this ▸ hdet⟩

variable {Y : Type} [TopologicalSpace Y]

/-- A chart maps open subsets of its source to open sets. -/
theorem isOpen_image_planeChart (e : OpenPartialHomeomorph ℂ Y) :
    ∀ U ⊆ e.source, IsOpen U → IsOpen (e '' U) := fun _U hU hUo =>
  e.isOpen_image_of_subset_source hUo hU

variable [T2Space Y]

/-- **Classes in two charts.**  Where the chart `f` is the chart `e` after `φ`, whose derivative
has the sign `r`, the class of the orientation `b` in `f` is that of `b ^^ r` in `e`. -/
theorem hasSimplexClass_planeChart_change (e f : OpenPartialHomeomorph ℂ Y) {W : Set ℂ}
    (hW : IsOpen W) (hWs : W ⊆ f.source) {φ : ℂ → ℂ} (hφ : ContinuousOn φ W)
    (hmaps : MapsTo φ W e.source) (hcomp : ∀ q ∈ W, f q = e (φ q)) {p : ℂ} (hp : p ∈ W)
    {r : Bool} {L : ℂ ≃L[ℝ] ℂ} (hL : HasFDerivAt φ (L : ℂ →L[ℝ] ℂ) p)
    (hdet : 0 < LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ↔ r = false) {b : Bool}
    {κ : homologyAlong ℤ ({f p} : Set Y) 2}
    (h : HasSimplexClass f.continuousOn (f p) (planeOrientation b) κ) :
    HasSimplexClass e.continuousOn (f p) (planeOrientation (b ^^ r)) κ := by
  obtain ⟨κ', -, h'⟩ := exists_hasSimplexClass (hg := f.continuousOn.mono hWs)
    finrank_real_complex two_ne_zero hW (f.injOn.mono hWs)
    (fun U hU => isOpen_image_planeChart f U (hU.trans hWs)) hp (planeOrientation b)
  have h2 := hasSimplexClass_comp (hg := f.continuousOn) (LinearEquiv.refl ℝ ℂ) 0
    (fun v hv => by simpa using hWs hv) (fun v _ => by simp) h'
  rw [Orientation.map_refl] at h2
  obtain rfl := h.unique h2 f.open_source f.injOn
  have h3 := hasSimplexClass_comp_of_hasFDerivAt (hg := e.continuousOn) finrank_real_complex
    two_ne_zero e.open_source e.injOn hW (f.injOn.mono hWs) hφ hmaps hcomp hp L hL h'
  rwa [map_planeOrientation hdet] at h3

end NormalSurfaces
