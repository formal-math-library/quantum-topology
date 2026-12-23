/-
Local isometries from Euclidean space preserve volume.
-/
import Canon.Lemmas.Riemannian.Flat.Developing
import Canon.Lemmas.Riemannian.Global.ImageVolume

/-!
# The volume of the image of a local isometry

* `Riemannian.Flat.volumeMeasure_image`: a local isometry from Euclidean space that is injective
  on a Borel set carries its Lebesgue measure to the Riemannian volume of the image.
* `Riemannian.Flat.exists_measurable_section`: the image of an open set is the injective image of
  a Borel subset.
-/

open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Flat

open Coord (Space)

variable {n : ℕ}

/-- The density of the inner product is one. -/
theorem gramDensity_innerSL :
    gramDensity (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      1 := by
  have h : (Matrix.of fun i j : Fin n => innerSL ℝ (EuclideanSpace.single i (1 : ℝ) : Space n)
      (EuclideanSpace.single j (1 : ℝ))) = 1 := by
    ext i j
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
  rw [gramDensity, h, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {F : EuclideanSpace ℝ (Fin n) → M}

/-- **An injective piece of a local isometry has the volume of its image.** -/
theorem volumeMeasure_image (hF : ∀ y, PullsBack g F y) {S : Set (Space n)} (hS : MeasurableSet S)
    (hinj : InjOn F S) : Riemannian.volumeMeasure g (F '' S) = volume S := by
  have hFs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F univ := fun y _ =>
    (hF y).self_of_nhds.1.contMDiffWithinAt
  rw [volumeMeasure_image_eq_lintegral_gramDensity isOpen_univ hFs (G := fun _ => innerSL ℝ)
      (fun y _ a b => (hF y).self_of_nhds.2 a b) hS (subset_univ _) hinj]
  simp [gramDensity_innerSL]

/-- **The image of an open set has a Borel section.** -/
theorem exists_measurable_section (hg : HasConstantCurvature g 0) (hF : ∀ y, PullsBack g F y)
    {B : Set (Space n)} (hB : IsOpen B) :
    ∃ S ⊆ B, MeasurableSet S ∧ InjOn F S ∧ F '' S = F '' B := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun y => (hF y).continuousAt
  have hN : ∀ y, ∃ N : Set (Space n), IsOpen N ∧ y ∈ N ∧ InjOn F N := fun y => by
    obtain ⟨N, hN, hinj⟩ := exists_injOn hg hF y
    exact ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN,
      hinj.mono interior_subset⟩
  exact Riemannian.exists_measurable_section hFc.continuousOn (fun y _ => hN y) hB (subset_univ _)

end Riemannian.Flat
