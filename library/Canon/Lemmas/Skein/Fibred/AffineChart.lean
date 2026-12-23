/-
A fibre chart composed with an affine map of `ℝ³` which keeps the vertical direction.
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy

/-!
# Affine changes of a fibre chart

* `Skein.Fibred.IsFibreChart.exists_comp_affine`: a fibre chart `ψ` of a map `p : M → F`,
  composed with an affine map `x ↦ q₀ + r • B x` of `ℝ³` whose linear part maps the vertical
  direction to itself and preserves the orientation, is a fibre chart over another chart of the
  base: the old one followed by the inverse of the affine map which the composite induces on the
  plane.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open BallStandard

open Reidemeister.Smooth (horizLift)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- A point of `ℝ³` is the sum of its horizontal part and its vertical part. -/
theorem horizLift_shadowL_add (x : E3) :
    horizLift (Reidemeister.shadowL x) + x 2 • (EuclideanSpace.single 2 1 : E3) = x := by
  ext i
  fin_cases i <;> simp [horizLift]

/-- A vector of `ℝ³` with vanishing shadow is a multiple of the vertical unit vector. -/
theorem eq_smul_single_of_shadowL_eq_zero {w : E3} (hw : Reidemeister.shadowL w = 0) :
    w = w 2 • (EuclideanSpace.single 2 1 : E3) := by
  have h := horizLift_shadowL_add w
  rw [hw, map_zero, zero_add] at h
  exact h.symm

/-- The map of the plane induced by a linear map of `ℝ³` which maps the vertical direction to
itself. -/
def inducedPlaneMap (B : E3 →L[ℝ] E3) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Reidemeister.shadowL.comp (B.comp horizLift)

/-- If a linear map of `ℝ³` maps the vertical direction to itself, the shadow of the image of a
point is the image of its shadow under the induced map of the plane. -/
theorem shadowL_apply_eq_inducedPlaneMap {B : E3 →L[ℝ] E3}
    (hB : Reidemeister.shadowL (B (EuclideanSpace.single 2 1)) = 0) (x : E3) :
    Reidemeister.shadowL (B x) = inducedPlaneMap B (Reidemeister.shadowL x) := by
  conv_lhs => rw [← horizLift_shadowL_add x]
  rw [map_add, map_smul, map_add, map_smul, hB, smul_zero, add_zero]
  rfl

/-- The map of the plane induced by a linear equivalence of `ℝ³` which maps the vertical
direction to itself is injective. -/
theorem injective_inducedPlaneMap (B : E3 ≃L[ℝ] E3)
    (hB : Reidemeister.shadowL (B (EuclideanSpace.single 2 1)) = 0) :
    Function.Injective (inducedPlaneMap (B : E3 →L[ℝ] E3)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hw : Reidemeister.shadowL (B (horizLift v)) = 0 := hv
  have h1 := eq_smul_single_of_shadowL_eq_zero hw
  have h2 := eq_smul_single_of_shadowL_eq_zero hB
  have hc : (B (EuclideanSpace.single 2 1)) 2 ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at h2
    have h3 : (EuclideanSpace.single 2 1 : E3) = 0 := B.injective (by rw [h2, map_zero])
    have h4 := congrArg (fun q : E3 => q 2) h3
    simp at h4
  set c : ℝ := (B (EuclideanSpace.single 2 1)) 2 with hcdef
  set d : ℝ := (B (horizLift v)) 2 with hddef
  have h5 : B (horizLift v) = B ((d / c) • (EuclideanSpace.single 2 1 : E3)) := by
    rw [map_smul, h1, h2, smul_smul, div_mul_cancel₀ d hc]
  have h6 : horizLift v = (d / c) • (EuclideanSpace.single 2 1 : E3) := B.injective h5
  have h70 := congrArg (fun q : E3 => q 0) h6
  have h71 := congrArg (fun q : E3 => q 1) h6
  simp [horizLift] at h70 h71
  ext i
  fin_cases i
  · simpa using h70
  · simpa using h71

/-- (P5) A fibre chart composed with an affine map of `ℝ³` which maps the vertical direction to
itself and preserves the orientation is a fibre chart, over another chart of the base. -/
theorem IsFibreChart.exists_comp_affine {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : E3 → M}
    (h : IsFibreChart o p e ψ) (B : E3 ≃L[ℝ] E3)
    (hB : Reidemeister.shadowL (B (EuclideanSpace.single 2 1)) = 0)
    (hdet : 0 < (B : E3 →L[ℝ] E3).det) (q₀ : E3) {r : ℝ} (hr : 0 < r) :
    ∃ e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsFibreChart o p e' fun x => ψ (q₀ + r • B x) := by
  -- the induced linear equivalence of the plane
  set B₂ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo (inducedPlaneMap (B : E3 →L[ℝ] E3) : _ →ₗ[ℝ] _)
      (injective_inducedPlaneMap B hB)).toContinuousLinearEquiv with hB₂
  have hB₂a : ∀ v, B₂ v = inducedPlaneMap (B : E3 →L[ℝ] E3) v := fun v => rfl
  -- the induced affine homeomorphism of the plane
  set T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (B₂.toHomeomorph.trans (Homeomorph.smulOfNeZero r hr.ne')).trans
      (Homeomorph.addLeft (Reidemeister.shadowL q₀)) with hT
  have hTa : ∀ v, T v = Reidemeister.shadowL q₀ + r • B₂ v := fun v => rfl
  have haff : ContDiff ℝ ∞ fun x : E3 => q₀ + r • B x :=
    contDiff_const.add (B.contDiff.const_smul r)
  have hainj : Function.Injective fun x : E3 => q₀ + r • B x := fun x y hxy =>
    B.injective (smul_right_injective _ hr.ne' (add_left_cancel hxy))
  refine ⟨e.transHomeomorph T.symm, ?_, h.contMDiff.comp haff.contMDiff, fun x => ?_,
    h.injective.comp hainj, fun q => h.isInteriorPoint _, fun q => ?_, fun x hx hxs => ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_target, h.target_eq, preimage_univ]
  · have hder : HasFDerivAt (fun x : E3 => q₀ + r • B x) (r • (B : E3 →L[ℝ] E3)) x :=
      ((B : E3 →L[ℝ] E3).hasFDerivAt.const_smul r).const_add q₀
    have hdet' : 0 < (fderiv ℝ (fun x : E3 => q₀ + r • B x) x).det := by
      rw [hder.fderiv]
      have h3 : (r • (B : E3 →L[ℝ] E3)).det = r ^ 3 * (B : E3 →L[ℝ] E3).det := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det]
        simp [LinearMap.det_smul]
      rw [h3]
      positivity
    have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet'
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun x : E3 => q₀ + r • B x) (g := ψ) (x := x)
      (h.preserves (q₀ + r • B x)) h1 (h.contMDiff.mdifferentiableAt (by simp))
      (haff.contMDiff.mdifferentiableAt (by simp))
  · show p (ψ (q₀ + r • B q)) = (e.transHomeomorph T.symm).symm !₂[q 0, q 1]
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
      Homeomorph.symm_symm, hTa, hB₂a, h.proj]
    congr 1
    have h1 : ∀ y : E3, (!₂[y 0, y 1] : EuclideanSpace ℝ (Fin 2)) = Reidemeister.shadowL y := by
      intro y
      ext i
      fin_cases i <;> simp
    rw [h1, h1, ← shadowL_apply_eq_inducedPlaneMap hB q, map_add, map_smul]
    rfl
  · rw [OpenPartialHomeomorph.transHomeomorph_source] at hxs
    obtain ⟨q, rfl⟩ := h.mem_range x hx hxs
    refine ⟨B.symm (r⁻¹ • (q - q₀)), ?_⟩
    show ψ (q₀ + r • B (B.symm (r⁻¹ • (q - q₀)))) = ψ q
    rw [B.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

end Skein.Fibred
