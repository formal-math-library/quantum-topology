/-
A surgery map is a surgery map for the tube with another radius.
-/
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Knot.TubePreserves
import Canon.Manifold3.SurgeryMap

/-!
# Surgery maps and the radius of the tube

With the discs of the tube and of the new solid tori dilated by a positive number the data of a
surgery map stay those of a surgery map with the same coefficients.

## Main results

* `Manifold3.IsSurgeryMap.scale`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M} {g : Y → M}

/-- The dilation of the discs by a positive number preserves orientation. -/
theorem preservesAt_discScale {c : ℝ} (hc : 0 < c) (z : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (Knot.Tube.discScale c hc.ne') z := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [(Knot.Tube.discScale c hc.ne').fderiv]
  have e : ((Knot.Tube.discScale c hc.ne' : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id (c • LinearMap.id) :=
    LinearMap.ext fun v => rfl
  show 0 < LinearMap.det _
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  positivity

/-- **A surgery map serves every radius of the tube.** -/
theorem IsSurgeryMap.scale (hg : IsSurgeryMap oY T p q oM g) {c : ℝ} (hc : 0 < c) :
    IsSurgeryMap oY (T.scale c hc.ne') p q oM g := by
  obtain ⟨hT2, hTo, h, r, s, he, hgs, hU, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  set D := Knot.Tube.discScale c hc.ne'
  have hD : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ D :=
    D.toContinuousLinearMap.contMDiff
  refine ⟨hT2, fun i z => ?_, fun i z => h i (D z), r, s, he, hgs, hU,
    fun i => (hhs i).comp hD, fun i z => (hho i (D z)).comp (preservesAt_discScale hc z)
      ((hhs i _).mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp)),
    ?_, hdet, fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · have h1 : (fun z => T.scale c hc.ne' i z) = T i ∘ D := funext fun z =>
      congrArg (T i) (Knot.Tube.discScale_apply c hc.ne' z).symm
    rw [show (T.scale c hc.ne' i : ℝ × ℂ → Y) = T i ∘ D from h1]
    exact (hTo i (D z)).comp (preservesAt_discScale hc z)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp))
  · rw [← hcov]
    refine congrArg _ (iUnion_congr fun i => ?_)
    exact (range_comp _ _).trans (by rw [D.surjective.range_eq, image_univ])
  · simp only [D, Knot.Tube.discScale_apply]
    have key : ∀ a : ℝ, (c : ℂ) * Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I) =
        Complex.exp (((u + Real.log c : ℝ) : ℂ) + (a : ℂ) * Complex.I) := fun a => by
      rw [Complex.exp_add, Complex.exp_add, ← mul_assoc, Complex.ofReal_add, Complex.exp_add,
        ← Complex.ofReal_exp (Real.log c), Real.exp_log hc]
      ring
    rw [key]
    exact hglue i y t (u + Real.log c) θ (hy.trans (by rw [Knot.Tube.scale_apply, key]))
  · obtain ⟨hij, hw, hk⟩ := hinj i j t t' _ _ (by simpa [D, Knot.Tube.discScale_apply] using e)
    exact ⟨hij, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne') hw, hk⟩
  · simpa [D, Knot.Tube.discScale_apply] using hcore i t

end Manifold3

end
