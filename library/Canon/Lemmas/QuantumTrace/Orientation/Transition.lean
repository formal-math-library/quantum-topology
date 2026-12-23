/-
The transition between two faces of smooth ideal triangulations preserves orientation.
-/
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Transition maps between faces of smooth ideal triangulations

Two ideal triangulations of a surface that are smooth for the same orientation have faces whose
open triangles are positively oriented immersed pieces of the surface.  Where a face of the one
meets a face of the other, the change of parameters between the two plane triangles is therefore
differentiable with positive Jacobian.

## Main results

* `hasFDerivAt_of_comp_eventuallyEq`: a continuous local solution `κ` of `u ∘ κ = u'` is
  differentiable when `u` is continuously differentiable with invertible derivative.
* `Module.Basis.det_mul_det_pos_of_orientation_eq`: two linear maps that carry a basis to two
  bases with the same orientation have determinants of the same sign.
* `Surface.IdealTriangulation.IsSmooth.exists_hasFDerivAt_det_pos`: the change of parameters
  between faces of two smooth triangulations has positive Jacobian.
-/

open scoped Manifold ContDiff Topology
open Module Filter Set

/-- **A continuous solution of `u ∘ κ = u'` is differentiable.**  Let `u` be continuously
differentiable at `p` with invertible derivative `D`, let `u'` have derivative `D'` at `p'`, and
let `κ` be continuous at `p'` with `κ p' = p` and `u (κ q) = u' q` for `q` near `p'`.  Then `κ`
has derivative `D⁻¹ ∘ D'` at `p'`. -/
theorem hasFDerivAt_of_comp_eventuallyEq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : E → F} {u' : G → F} {κ : G → E} {p : E} {p' : G} {D : E ≃L[ℝ] F}
    {D' : G →L[ℝ] F} (hu : ContDiffAt ℝ 1 u p) (hD : HasFDerivAt u (D : E →L[ℝ] F) p)
    (hD' : HasFDerivAt u' D' p') (hκc : ContinuousAt κ p') (hκp : κ p' = p)
    (hκ : ∀ᶠ q in 𝓝 p', u (κ q) = u' q) :
    HasFDerivAt κ ((D.symm : F →L[ℝ] E).comp D') p' := by
  have hstrict : HasStrictFDerivAt u (D : E →L[ℝ] F) p := hu.hasStrictFDerivAt' hD one_ne_zero
  have hinv := hstrict.to_localInverse
  have hleft := hstrict.eventually_left_inverse
  have hκc' : Tendsto κ (𝓝 p') (𝓝 p) := hκp ▸ hκc
  have h1 : ∀ᶠ q in 𝓝 p', hstrict.localInverse u D p (u (κ q)) = κ q := hκc'.eventually hleft
  have h2 : κ =ᶠ[𝓝 p'] hstrict.localInverse u D p ∘ u' := by
    filter_upwards [h1, hκ] with q hq hq'
    rw [Function.comp_apply, ← hq', hq]
  have hup : u p = u' p' := by
    rw [← hκp]
    exact hκ.self_of_nhds
  have h3 : HasFDerivAt (hstrict.localInverse u D p ∘ u') ((D.symm : F →L[ℝ] E).comp D') p' :=
    HasFDerivAt.comp p' (hup ▸ hinv.hasFDerivAt) hD'
  exact h3.congr_of_eventuallyEq h2

/-- Two linear maps that carry a basis to two bases with the same orientation have determinants
of the same sign. -/
theorem Module.Basis.det_mul_det_pos_of_orientation_eq {P ι : Type*} [AddCommGroup P]
    [Module ℝ P] [Fintype ι] [DecidableEq ι] (e b b' : Basis ι ℝ P) {D D' : P →ₗ[ℝ] P}
    (hb : ∀ i, b i = D (e i)) (hb' : ∀ i, b' i = D' (e i))
    (ho : b.orientation = b'.orientation) : 0 < LinearMap.det D * LinearMap.det D' := by
  have h1 : e.det b = LinearMap.det D := by
    have : (b : ι → P) = D ∘ e := funext hb
    rw [this, Basis.det_comp, Basis.det_self, mul_one]
  have h2 : e.det b' = LinearMap.det D' := by
    have : (b' : ι → P) = D' ∘ e := funext hb'
    rw [this, Basis.det_comp, Basis.det_self, mul_one]
  have h3 : 0 < b.det b' := (Basis.orientation_eq_iff_det_pos b b').1 ho
  have h4 := Basis.det_mul_det e b b'
  have h5 : e.det b ≠ 0 := (e.isUnit_det b).ne_zero
  rw [h1] at h4 h5
  rw [← h2, ← h4, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 h5) h3

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A face of a smooth ideal triangulation, read in the chart at a point `s` of the open face:
the plane map is continuously differentiable at the parameter of `s`, and its derivative there
carries the standard basis of the plane to a basis that defines the orientation at `s`. -/
theorem IsSmooth.exists_hasFDerivAt_extChartAt {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : IdealTriangulation S F E} (hT : T.IsSmooth (𝓡∂ 2) o) (f : F)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ∀ i, 0 < planeToTriangle p i) {s : S}
    (hs : T.faceMap f ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩ = s) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → S)
      (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2),
      (∀ (q : EuclideanSpace ℝ (Fin 2)) (hq : planeToTriangle q ∈ idealTriangle),
        g q = T.faceMap f ⟨planeToTriangle q, hq⟩) ∧
      ContDiffAt ℝ 1 (extChartAt (𝓡∂ 2) s ∘ g) p ∧
      HasFDerivAt (extChartAt (𝓡∂ 2) s ∘ g) D p ∧
      (∀ i, b i = D (EuclideanSpace.single i 1)) ∧
      (b.reindex (finCongr h.symm)).orientation = o.toFun s := by
  subst hs
  obtain ⟨h, hf⟩ := hT
  obtain ⟨g, hg1, hg2, hg3⟩ := hf f
  have hpm : planeToTriangle p ∈ idealTriangle := planeToTriangle_mem_of_pos hp
  have hnhds : planeToTriangle ⁻¹' idealTriangle ∈ 𝓝 p :=
    mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds hp)
      fun q hq => planeToTriangle_mem_of_pos hq
  have hgat : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g p := hg2.contMDiffAt hnhds
  obtain ⟨b, hb, hbo⟩ := hg3 p hpm
  have hgp : g p = T.faceMap f ⟨planeToTriangle p, hpm⟩ := hg1 p hpm
  rw [← hgp]
  refine ⟨g, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g p, b, h, hg1, ?_, ?_, ?_, hbo⟩
  · have h1 := (contMDiffAt_iff.1 hgat).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, id_eq] at h1
    exact h1.of_le (by simp)
  · have h2 := (hgat.mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq] at h2
    exact h2.hasFDerivAt univ_mem
  · intro i
    have h3 := hb i
    rw [mfderivWithin_of_mem_nhds hnhds] at h3
    exact h3

/-- **The change of parameters between two smooth faces has positive Jacobian.**  Let `T` and
`T'` be ideal triangulations of a surface that are smooth for the same orientation, and let `κ`
be a map of the plane, continuous at a point `p'` of the open plane triangle, with `κ p'` in the
open plane triangle, such that near `p'` the face `f'` of `T'` at `q` is the face `f` of `T` at
`κ q`.  Then `κ` is differentiable at `p'` and its derivative has positive determinant. -/
theorem IsSmooth.exists_hasFDerivAt_det_pos {F' E' : Type*}
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E'} (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o)
    (f : F) (f' : F') {κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p' : EuclideanSpace ℝ (Fin 2)} (hp' : ∀ i, 0 < planeToTriangle p' i)
    (hκp : ∀ i, 0 < planeToTriangle (κ p') i) (hκc : ContinuousAt κ p')
    (hκ : ∀ᶠ q in 𝓝 p', ∃ (hq : planeToTriangle q ∈ idealTriangle)
      (hq' : planeToTriangle (κ q) ∈ idealTriangle),
      T.faceMap f ⟨planeToTriangle (κ q), hq'⟩ = T'.faceMap f' ⟨planeToTriangle q, hq⟩) :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt κ A p' ∧ 0 < A.det := by
  obtain ⟨hq0, hq0', hs⟩ := hκ.self_of_nhds
  obtain ⟨g, D, b, h, hg, hgc, hgD, hb, hbo⟩ := hT.exists_hasFDerivAt_extChartAt f hκp rfl
  obtain ⟨g', D', b', h', hg', -, hgD', hb', hbo'⟩ :=
    hT'.exists_hasFDerivAt_extChartAt f' hp' hs.symm
  -- the two bases define the same orientation
  have ho : b.orientation = b'.orientation := by
    have h1 : (b.reindex (finCongr h.symm)).orientation =
        (b'.reindex (finCongr h.symm)).orientation := hbo.trans hbo'.symm
    rw [Basis.orientation_reindex, Basis.orientation_reindex] at h1
    exact (Orientation.reindex ℝ _ (finCongr h.symm)).injective h1
  have hpos := Basis.det_mul_det_pos_of_orientation_eq
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b b' (D := (D : _ →ₗ[ℝ] _))
    (D' := (D' : _ →ₗ[ℝ] _)) (fun i => by simpa using hb i) (fun i => by simpa using hb' i) ho
  -- the derivative of the first face is invertible
  have hDne : D.det ≠ 0 := fun h0 => by
    rw [ContinuousLinearMap.det] at h0
    rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hD : HasFDerivAt (extChartAt (𝓡∂ 2) (T.faceMap f ⟨planeToTriangle (κ p'),
      planeToTriangle_mem_of_pos hκp⟩) ∘ g)
      ((D.toContinuousLinearEquivOfDetNeZero hDne : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
        EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (κ p') := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hgD
  have hκ' : ∀ᶠ q in 𝓝 p', (extChartAt (𝓡∂ 2) (T.faceMap f ⟨planeToTriangle (κ p'),
      planeToTriangle_mem_of_pos hκp⟩) ∘ g) (κ q) =
      (extChartAt (𝓡∂ 2) (T.faceMap f ⟨planeToTriangle (κ p'),
        planeToTriangle_mem_of_pos hκp⟩) ∘ g') q := by
    filter_upwards [hκ] with q hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    rw [Function.comp_apply, Function.comp_apply, hg _ hq2, hg' _ hq1, hq3]
  have hA := hasFDerivAt_of_comp_eventuallyEq hgc hD hgD' hκc rfl hκ'
  refine ⟨_, hA, ?_⟩
  -- the determinant of the derivative
  have hcomp : D.comp (((D.toContinuousLinearEquivOfDetNeZero hDne).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp D') = D' := by
    ext x : 1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← D.toContinuousLinearEquivOfDetNeZero_apply hDne, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hdet : D.det * ((((D.toContinuousLinearEquivOfDetNeZero hDne).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp D').det) = D'.det := by
    have h3 : ∀ B C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        (B.comp C).det = B.det * C.det := fun B C => by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rw [← h3, hcomp]
  have h2 : 0 < D.det * D.det * ((((D.toContinuousLinearEquivOfDetNeZero hDne).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp D').det) := by
    rw [mul_assoc, hdet]
    exact hpos
  exact pos_of_mul_pos_right h2 (mul_self_nonneg _)

end Surface.IdealTriangulation
