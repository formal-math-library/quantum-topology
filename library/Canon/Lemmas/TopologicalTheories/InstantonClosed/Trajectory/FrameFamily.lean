/-
The calculus of a smooth family of frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.Manifold.FrameComparison.Divergence

/-!
# Smooth families of frames

Let the transition from a frame `e` to frames `f t` be smooth in time and point.  Then the
derivatives along `f t` and the density of its volume are smooth in both, the divergences of the
fields are continuous, and the integral of a family for the moving volume has as derivative the
integral of the derivative plus the rate of the volume times the family.

## Main definitions

* `FarTopology.InstantonClosed.volumeRate`: the logarithmic derivative of the moving volume.

## Main results

* `FarTopology.InstantonClosed.isSmoothFamily_frameDeriv`,
  `FarTopology.InstantonClosed.continuous_frameDivergence_family`: smoothness and continuity.
* `FarTopology.InstantonClosed.hasDerivAt_integral_frameVolume`: the derivative of an integral.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {f : ℝ → OrientedFrame o}

/-- The logarithmic derivative in time of the volume of a family of frames. -/
def volumeRate (e : OrientedFrame o) (f : ℝ → OrientedFrame o) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => frameRatio e.isFrame (f s).toFun x) t / frameRatio e.isFrame (f t).toFun x

section Volume

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The moving volume in the fixed one. -/
theorem integral_frameVolume_family (e : OrientedFrame o) (f : ℝ → OrientedFrame o) (t : ℝ)
    (g : M → ℝ) :
    ∫ x, g x ∂frameVolume (f t).toFun =
      ∫ x, frameRatio e.isFrame (f t).toFun x * g x ∂frameVolume e.toFun := by
  rw [integral_frameVolume_eq_integral_frameRatio_smul e.isFrame (f t).isFrame]
  simp only [smul_eq_mul]

end Volume

variable (hf : ∀ a b, IsSmoothFamily fun t x => frameMatrix e.isFrame (f t).toFun x a b)

include hf

/-- The density of the moving volume is smooth. -/
theorem isSmoothFamily_frameRatio :
    IsSmoothFamily fun t x => frameRatio e.isFrame (f t).toFun x := by
  intro p
  have h := hf
  have hdet : IsSmoothFamily fun t x => (frameMatrix e.isFrame (f t).toFun x).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
      (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
        (((h 0 2).mul (h 1 0)).mul (h 2 1)) |>.sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
  have h0 : (frameMatrix e.isFrame (f p.1).toFun p.2).det ≠ 0 :=
    (isUnit_det_frameMatrix e.isFrame (f p.1).isFrame p.2).ne_zero
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => |t|⁻¹) (frameMatrix e.isFrame (f p.1).toFun p.2).det :=
    (contDiffAt_abs h0).inv (abs_pos.2 h0).ne'
  exact ContDiffAt.comp_contMDiffAt (f := fun p : ℝ × M =>
    (frameMatrix e.isFrame (f p.1).toFun p.2).det) h1 (hdet p)

/-- The density of the moving volume has its rate as logarithmic derivative. -/
theorem hasDerivAt_frameRatio (t : ℝ) (x : M) :
    HasDerivAt (fun s => frameRatio e.isFrame (f s).toFun x)
      (volumeRate e f t x * frameRatio e.isFrame (f t).toFun x) t := by
  refine ((contDiff_time (isSmoothFamily_frameRatio hf) x).differentiable (by simp)
    t).hasDerivAt.congr_deriv ?_
  rw [volumeRate, div_mul_cancel₀ _ (frameRatio_pos e.isFrame (f t).isFrame x).ne']

/-- The rate of the volume is smooth. -/
theorem isSmoothFamily_volumeRate : IsSmoothFamily fun t x => volumeRate e f t x :=
  (contMDiff_timeDeriv (isSmoothFamily_frameRatio hf)).mul
    ((isSmoothFamily_frameRatio hf).inv₀ fun p =>
      (frameRatio_pos e.isFrame (f p.1).isFrame p.2).ne')

/-- The derivatives along the moving frame of a smooth family are a smooth family. -/
theorem isSmoothFamily_frameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ → M → V} (hu : IsSmoothFamily u) (i : Fin 3) :
    IsSmoothFamily fun t => frameDeriv (f t).toFun i (u t) := by
  show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × M =>
    frameDeriv (f p.1).toFun i (u p.1) p.2
  simp only [frameDeriv_eq_sum_frameMatrix_smul e.isFrame (f _).toFun i]
  exact contMDiff_finsetSum fun j _ =>
    (hf i j).smul (contMDiff_deriv_family e hu j)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The divergences of the fields of the moving frame are continuous in time and point. -/
theorem continuous_frameDivergence_family (i : Fin 3) :
    Continuous fun p : ℝ × M => frameDivergence (f p.1).isFrame i p.2 := by
  borelize M
  have hρ := isSmoothFamily_frameRatio hf
  simp only [fun p : ℝ × M => show frameDivergence (f p.1).isFrame i p.2 =
      (frameRatio e.isFrame (f p.1).toFun p.2)⁻¹ * ∑ j, (frameDeriv e.toFun j
          (fun y =>
            frameRatio e.isFrame (f p.1).toFun y * frameMatrix e.isFrame (f p.1).toFun y i j)
          p.2 + frameDivergence e.isFrame j p.2 *
            (frameRatio e.isFrame (f p.1).toFun p.2 *
              frameMatrix e.isFrame (f p.1).toFun p.2 i j)) by
    rw [← frameRatio_mul_frameDivergence e.isFrame (f p.1).isFrame i p.2,
      inv_mul_cancel_left₀ (frameRatio_pos e.isFrame (f p.1).isFrame p.2).ne']]
  exact (hρ.continuous.inv₀ fun p => (frameRatio_pos e.isFrame (f p.1).isFrame p.2).ne').mul
    (continuous_finsetSum _ fun j _ =>
      (contMDiff_deriv_family e (F := fun t y => frameRatio e.isFrame (f t).toFun y *
        frameMatrix e.isFrame (f t).toFun y i j) (hρ.mul (hf i j)) j).continuous.add
        (((continuous_frameDivergence e.isFrame j).comp continuous_snd).mul
          (hρ.continuous.mul (hf i j).continuous)))

omit [T2Space M] in
/-- The integral of a continuous family for the moving volume is continuous in the time. -/
theorem continuous_integral_frameVolume {g : ℝ → M → ℝ}
    (hg : Continuous fun p : ℝ × M => g p.1 p.2) :
    Continuous fun t => ∫ x, g t x ∂frameVolume (f t).toFun := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  simp only [integral_frameVolume_family e f]
  exact (continuous_parametric_integral_of_continuous
    ((isSmoothFamily_frameRatio hf).continuous.mul hg) isCompact_univ).congr fun t => by
      rw [Measure.restrict_univ]

/-- **The derivative of an integral for the moving volume.** -/
theorem hasDerivAt_integral_frameVolume {g g' : ℝ → M → ℝ} (hg : ∀ t, Continuous (g t))
    (hg' : Continuous fun p : ℝ × M => g' p.1 p.2) (hgc : Continuous fun p : ℝ × M => g p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun s => g s x) (g' t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, g s x ∂frameVolume (f s).toFun)
      (∫ x, (g' t x + volumeRate e f t x * g t x) ∂frameVolume (f t).toFun) t := by
  simp only [integral_frameVolume_family e f]
  have hρ := isSmoothFamily_frameRatio hf
  refine hasDerivAt_integral_family e
    (f := fun s x => frameRatio e.isFrame (f s).toFun x * g s x)
    (f' := fun s x => frameRatio e.isFrame (f s).toFun x *
      (g' s x + volumeRate e f s x * g s x))
    (fun s => (contMDiff_slice hρ s).continuous.mul (hg s))
    (hρ.continuous.mul (hg'.add ((isSmoothFamily_volumeRate hf).continuous.mul hgc)))
    (fun s x => ?_) t
  exact ((hasDerivAt_frameRatio hf s x).fun_mul (hd s x)).congr_deriv (by ring)

end FarTopology.InstantonClosed

end
