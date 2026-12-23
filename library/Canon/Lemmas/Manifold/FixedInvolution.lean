/-
Smooth involutions near a fixed point.
-/
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Involutions near a fixed point

The sum of a chart with its image under an involution is a chart again, if the derivative of the
involution at a fixed point is the identity.  So the involution is the identity near this point.

## Main result

* `Manifold.eventually_eq_of_mfderiv_eq_id`
-/

open scoped Manifold ContDiff Topology
open Filter Function

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **An involution is the identity** near a fixed point if its derivative there is. -/
theorem eventually_eq_of_mfderiv_eq_id {ι : M → M} {y : M} (hι : ContMDiff I I ∞ ι)
    (h : Involutive ι) (hy : ι y = y) (hd : ∀ v : E, (mfderiv I I ι y : E → E) v = v) :
    ∀ᶠ z in 𝓝 y, ι z = z := by
  set φ : M → E := fun z => extChartAt I y z
  have hφ : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, E) ∞ φ z := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) y] with z hz
    exact contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hz)
  have hc : Tendsto ι (𝓝 y) (𝓝 y) := by
    have h1 := (hι y).continuousAt.tendsto
    rwa [hy] at h1
  have hφι : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, E) ∞ (φ ∘ ι) z := by
    filter_upwards [hc.eventually hφ] with z hz using hz.comp z (hι z)
  have h1 := hφ.self_of_nhds.mdifferentiableAt (n := ∞) (by simp)
  have h2 := hφι.self_of_nhds.mdifferentiableAt (n := ∞) (by simp)
  have h3 (v : TangentSpace I y) :
      mfderiv I 𝓘(ℝ, E) (φ + φ ∘ ι) y v = (2 : ℝ) • mfderiv I 𝓘(ℝ, E) φ y v := by
    have h4 : mfderiv I 𝓘(ℝ, E) (φ ∘ ι) y v = mfderiv I 𝓘(ℝ, E) φ y v := by
      have h5 : MDifferentiableAt I 𝓘(ℝ, E) φ (ι y) := by rwa [hy]
      rw [mfderiv_comp y h5 ((hι y).mdifferentiableAt (by simp))]
      exact (congrArg (mfderiv I 𝓘(ℝ, E) φ (ι y) : E → E) (hd v)).trans
        (congrArg (fun z => (mfderiv I 𝓘(ℝ, E) φ z : E → E) v) hy)
    have h5 := congrArg (fun L : TangentSpace I y →L[ℝ] E => L v) (mvfderiv_add h1 h2)
    exact h5.trans ((congrArg (mfderiv I 𝓘(ℝ, E) φ y v + ·) h4).trans (two_smul ℝ _).symm)
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) y)
  have h4 : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (φ + φ ∘ ι) y := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (by filter_upwards [hφ, hφι] with z hz hz' using hz.add hz') ?_
    have h5 : Bijective fun v : TangentSpace I y => (2 : ℝ) • mfderiv I 𝓘(ℝ, E) φ y v := by
      rw [← he]
      exact (LinearEquiv.smulOfNeZero ℝ E 2 two_ne_zero).bijective.comp e.bijective
    rwa [funext h3]
  obtain ⟨Φ, hyΦ, hΦ⟩ := h4
  filter_upwards [Φ.open_source.mem_nhds hyΦ, hc.eventually (Φ.open_source.mem_nhds hyΦ)]
    with z hz hz'
  refine Φ.injOn hz' hz ((hΦ hz').symm.trans (Eq.trans ?_ (hΦ hz)))
  show φ _ + φ (ι (ι z)) = φ z + φ _
  rw [h, add_comm]

end Manifold
