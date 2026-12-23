/-
Frames and spin structures of the thickened Euclidean plane, and the frame loop of the round circle.
-/
import Canon.Lemmas.Skein.BandFrameLoop
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.Matrix.DetPosBlock
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Surface.SpinStructureChart

/-!
# Frames and spin structures of the thickened plane

The thickened Euclidean plane `ℝ² × ℝ` has a spin structure, and every spin structure takes the
value `-1` on the frame loop of the round circle of the plane with its vertical framing: the lift
of this loop does not close up.

The oriented frame bundle of the thickened plane maps to the positive frames of `ℝ⁴`, a frame
`(v₀, v₁, v₂)` going to `(e₀, v₀, v₁, v₂)`, and this map carries rotation loops to rotation
loops; so the homomorphism of `ClosedBall.PositiveFrames.exists_monoidHom_four`, with value `-1`
on the rotation loops, pulls back to a spin structure.  The frame loop of the circle, with the
outward radial vector as third vector, shrinks with the circle to a loop of frames at the origin,
which is the rotation loop of the plane of its third and first vectors.

## Main definitions and results

* `Skein.ThickenedPlane.frame`: the frame at a point with three vectors of positive determinant,
  as a continuous map.
* `Skein.ThickenedPlane.nonempty_spinStructure`: the thickened plane has a spin structure.
* `Skein.ThickenedPlane.circleFrameLoop`: the frame loop of the vertical band over the circle.
* `Skein.ThickenedPlane.spinStructure_circleFrameLoop`: every spin structure takes the value `-1`
  on it.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

/-- A product of two manifolds with global charts has a global chart. -/
instance HasGlobalChart.prod (H H' M M' : Type*) [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H' M']
    [HasGlobalChart H M] [HasGlobalChart H' M'] : HasGlobalChart (ModelProd H H') (M × M') where
  chartAt_eq x y := by
    rw [prodChartedSpace_chartAt, prodChartedSpace_chartAt, HasGlobalChart.chartAt_eq x.1 y.1,
      HasGlobalChart.chartAt_eq x.2 y.2]
  chartAt_source x := by
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source,
      HasGlobalChart.chartAt_source, HasGlobalChart.chartAt_source, Set.univ_prod_univ]

end Manifold

namespace Skein

namespace ThickenedPlane

open Manifold FundamentalGroup

/-- The thickened Euclidean plane has dimension three. -/
theorem finrank_eq : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := by simp

/-- The coordinates of a vector of the thickened plane in the basis `(e₀, 0)`, `(e₁, 0)`,
`(0, 1)`. -/
theorem euclideanLineBasis_repr (v : EuclideanSpace ℝ (Fin 2) × ℝ) (l : Fin 3) :
    euclideanLineBasis.repr v l = ![v.1 0, v.1 1, v.2] l := by
  have hv : v = v.1 0 • euclideanLineBasis 0 + v.1 1 • euclideanLineBasis 1 +
      v.2 • euclideanLineBasis 2 := by
    rw [euclideanLineBasis_zero, euclideanLineBasis_one, euclideanLineBasis_two]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp
    · simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
  fin_cases l <;> simp

/-- The determinant of three vectors of the thickened plane in the basis `(e₀, 0)`, `(e₁, 0)`,
`(0, 1)`. -/
theorem euclideanLineBasis_det (v : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) :
    euclideanLineBasis.det v =
      (v 0).1 0 * ((v 1).1 1 * (v 2).2 - (v 2).1 1 * (v 1).2) -
        (v 1).1 0 * ((v 0).1 1 * (v 2).2 - (v 2).1 1 * (v 0).2) +
        (v 2).1 0 * ((v 0).1 1 * (v 1).2 - (v 1).1 1 * (v 0).2) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, euclideanLineBasis_repr]
  simp
  ring

/-- The orientation of the thickened Euclidean plane. -/
abbrev orientation : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  thickenedOrientation (Manifold.Orientation.euclidean 2)

/-- The `j`-th vector, for `j = 0, 1, 2`, of a frame of the thickened plane, as a vector of the
model space. -/
def vec (p : OrientedFrameBundle orientation) (j : Fin 3) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  OrientedFrameBundle.vec p (Fin.cast finrank_eq j)

/-- The vectors of a positively oriented frame of the thickened plane have positive determinant
in the basis `(e₀, 0)`, `(e₁, 0)`, `(0, 1)`. -/
theorem det_vec_pos (p : OrientedFrameBundle orientation) :
    0 < euclideanLineBasis.det (vec p) := by
  obtain ⟨b, hb, hv⟩ := p.2
  have h1 : b.orientation = (euclideanLineBasis.reindex (finCongr finrank_eq)).orientation :=
    hb.trans (prod_realLine_euclidean_toFun p.1.1)
  have h2 := (Basis.orientation_eq_iff_det_pos _ _).1 h1.symm
  rw [Basis.det_reindex] at h2
  have h3 : (⇑b ∘ ⇑(finCongr finrank_eq)) = vec p := by
    funext j
    change b (Fin.cast finrank_eq j) = (p.1.2 (Fin.cast finrank_eq j)).2
    rw [hv]
  exact h3 ▸ h2

/-- Three vectors of positive determinant form a positively oriented frame at every point of
the thickened plane. -/
theorem isOrientedFrame_of_det_pos (q : EuclideanSpace ℝ (Fin 2) × ℝ)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ} (hv : 0 < euclideanLineBasis.det v) :
    IsOrientedFrame orientation
      (q, fun i => (⟨q, v (Fin.cast finrank_eq.symm i)⟩ :
        TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))) := by
  obtain ⟨hli, hsp⟩ := (euclideanLineBasis.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hv.ne')
  let c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) := Basis.mk hli hsp.ge
  have hc : ⇑c = v := Basis.coe_mk hli _
  refine ⟨c.reindex (finCongr finrank_eq), ?_, fun i => ?_⟩
  · refine Eq.trans ?_ (prod_realLine_euclidean_toFun q).symm
    refine ((Basis.orientation_eq_iff_det_pos (euclideanLineBasis.reindex (finCongr finrank_eq))
      (c.reindex (finCongr finrank_eq))).2 ?_).symm
    rw [Basis.det_reindex]
    have h3 : (⇑(c.reindex (finCongr finrank_eq)) ∘ ⇑(finCongr finrank_eq)) = v := by
      funext j
      simp [hc]
    rw [h3]
    exact hv
  · change (⟨q, v (Fin.cast finrank_eq.symm i)⟩ :
      TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) =
        ⟨q, (c.reindex (finCongr finrank_eq)) i⟩
    rw [Basis.reindex_apply, hc]
    rfl

/-- The frame of the thickened plane at the point `q` with the three vectors `v`, of positive
determinant, as a continuous map of the pair `(q, v)`. -/
def frame : C({x : (EuclideanSpace ℝ (Fin 2) × ℝ) × (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) //
    0 < euclideanLineBasis.det x.2}, OrientedFrameBundle orientation) where
  toFun x := ⟨(x.1.1, fun i => ⟨x.1.1, x.1.2 (Fin.cast finrank_eq.symm i)⟩),
    isOrientedFrame_of_det_pos x.1.1 x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun i => ?_)
    have h1 : Continuous fun x : {x : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) // 0 < euclideanLineBasis.det x.2} =>
        (x.1.1, x.1.2 (Fin.cast finrank_eq.symm i)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))
    exact (continuous_tangentBundle_mk (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := EuclideanSpace ℝ (Fin 2) × ℝ)).comp h1

/-- The base point of `Skein.ThickenedPlane.frame`. -/
theorem frame_fst (x : {x : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
    (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) // 0 < euclideanLineBasis.det x.2}) :
    (frame x).1.1 = x.1.1 := rfl

/-- The entries of `Skein.ThickenedPlane.frame`. -/
theorem frame_snd (x : {x : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
    (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) // 0 < euclideanLineBasis.det x.2}) (j : Fin 3) :
    (frame x).1.2 (Fin.cast finrank_eq j) = ⟨x.1.1, x.1.2 j⟩ := rfl

/-- The vectors of `Skein.ThickenedPlane.frame`. -/
theorem vec_frame (x : {x : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
    (Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ) // 0 < euclideanLineBasis.det x.2}) (j : Fin 3) :
    vec (frame x) j = x.1.2 j := rfl

/-- The vectors of a frame of the thickened plane depend continuously on the frame. -/
theorem continuous_vec (j : Fin 3) :
    Continuous fun p : OrientedFrameBundle orientation => vec p j := by
  have h1 : Continuous fun p : OrientedFrameBundle orientation =>
      p.1.2 (Fin.cast finrank_eq j) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
  exact continuous_snd.comp ((continuous_tangentBundle_toProd (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
    (M := EuclideanSpace ℝ (Fin 2) × ℝ)).comp h1)

/-- The matrix of the coordinates of the vectors of a frame of the thickened plane in the basis
`(e₀, 0)`, `(e₁, 0)`, `(0, 1)`. -/
def coordMatrix (p : OrientedFrameBundle orientation) : Matrix (Fin 3) (Fin 3) ℝ :=
  euclideanLineBasis.toMatrix (vec p)

/-- The matrix of coordinates of a positively oriented frame has positive determinant. -/
theorem det_coordMatrix_pos (p : OrientedFrameBundle orientation) : 0 < (coordMatrix p).det := by
  unfold coordMatrix
  rw [← Basis.det_apply]
  exact det_vec_pos p

/-- The matrix of coordinates depends continuously on the frame. -/
theorem continuous_coordMatrix : Continuous coordMatrix := by
  refine continuous_pi fun l => continuous_pi fun j => ?_
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) × ℝ => euclideanLineBasis.repr v l :=
    ((Finsupp.lapply l).comp euclideanLineBasis.repr.toLinearMap).continuous_of_finiteDimensional
  exact h1.comp (continuous_vec j)

/-- The four vectors of `ℝ⁴` made from a frame of the thickened plane: the first coordinate
vector, followed by the three vectors of the frame, placed in the last three coordinates. -/
def spaceFrame (p : OrientedFrameBundle orientation) : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  fun k => WithLp.toLp 2 fun l => Matrix.succBlock (coordMatrix p) l k

/-- The four vectors made from a positively oriented frame have positive determinant. -/
theorem spaceFrame_mem (p : OrientedFrameBundle orientation) :
    spaceFrame p ∈ ClosedBall.PositiveFrames 4 := by
  change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (spaceFrame p)
  rw [Basis.det_apply]
  have h : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix (spaceFrame p) =
      Matrix.succBlock (coordMatrix p) := by
    ext l k
    simp [Basis.toMatrix_apply, spaceFrame]
  rw [h, Matrix.det_succBlock]
  exact det_coordMatrix_pos p

/-- The map from the oriented frame bundle of the thickened plane to the positive frames of
`ℝ⁴`. -/
def spaceFrames : C(OrientedFrameBundle orientation, ClosedBall.PositiveFrames 4) where
  toFun p := ⟨spaceFrame p, spaceFrame_mem p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    exact (continuous_apply k).comp ((continuous_apply l).comp
      (Matrix.continuous_succBlock.comp continuous_coordMatrix))

/-- The vectors of a rotated frame of the thickened plane. -/
theorem vec_rotationLoop (p : OrientedFrameBundle orientation) (i j : Fin 3)
    (hij : Fin.cast finrank_eq i ≠ Fin.cast finrank_eq j) (z : Circle) (k : Fin 3) :
    vec (OrientedFrameBundle.rotationLoop p (Fin.cast finrank_eq i) (Fin.cast finrank_eq j)
        hij z) k =
      if k = i then (z : ℂ).re • vec p i + (z : ℂ).im • vec p j
      else if k = j then -(z : ℂ).im • vec p i + (z : ℂ).re • vec p j
      else vec p k := by
  change OrientedFrameBundle.rotatedVec p _ _ z (Fin.cast finrank_eq k) = _
  unfold OrientedFrameBundle.rotatedVec
  simp only [Fin.cast_inj]
  rfl

/-- The map to the positive frames of `ℝ⁴` carries rotation loops to rotation loops. -/
theorem spaceFrames_comp_rotationLoop (p : OrientedFrameBundle orientation) (i j : Fin 3)
    (hij : Fin.cast finrank_eq i ≠ Fin.cast finrank_eq j) :
    spaceFrames.comp (OrientedFrameBundle.rotationLoop p (Fin.cast finrank_eq i)
        (Fin.cast finrank_eq j) hij) =
      ClosedBall.PositiveFrames.rotationLoop (spaceFrames p) i.succ j.succ
        (fun h => hij (congrArg (Fin.cast finrank_eq) (Fin.succ_injective _ h))) := by
  ext1 z
  apply Subtype.ext
  funext k
  change spaceFrame (OrientedFrameBundle.rotationLoop p (Fin.cast finrank_eq i)
      (Fin.cast finrank_eq j) hij z) k =
    ClosedBall.PositiveFrames.rotate (spaceFrame p) i.succ j.succ z k
  ext l
  unfold ClosedBall.PositiveFrames.rotate spaceFrame coordMatrix
  refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun l' => ?_) l
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [(Fin.succ_ne_zero _).symm]
  · simp only [Matrix.succBlock_zero_succ, Fin.succ_inj]
    split_ifs <;> simp
  · simp only [Matrix.succBlock_succ_succ, Fin.succ_inj, Basis.toMatrix_apply, vec_rotationLoop]
    split_ifs <;> simp [Basis.toMatrix_apply]

/-- The thickened Euclidean plane has a spin structure at every base frame. -/
theorem nonempty_spinStructure (p₀ : OrientedFrameBundle orientation) :
    Nonempty (SpinStructureB orientation p₀) := by
  obtain ⟨ξ, hξ⟩ := ClosedBall.PositiveFrames.exists_monoidHom_four (spaceFrames p₀)
  refine ⟨⟨ξ.comp (FundamentalGroup.map spaceFrames p₀), fun q i j h g hg => ?_⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i' : Fin 3, i = Fin.cast finrank_eq i' :=
    ⟨Fin.cast finrank_eq.symm i, by simp⟩
  obtain ⟨j, rfl⟩ : ∃ j' : Fin 3, j = Fin.cast finrank_eq j' :=
    ⟨Fin.cast finrank_eq.symm j, by simp⟩
  rw [MonoidHom.comp_apply]
  have h1 := hg.map spaceFrames
  rw [spaceFrames_comp_rotationLoop] at h1
  exact hξ _ _ _ _ _ h1

/-! ### The round circle with its vertical framing -/

/-- The three vectors of the frame loop of the vertical band over the circle of radius `3/2`, at
the point of the circle given by `z`: the velocity of the circle, the upward vertical vector, and
the outward radial vector. -/
def circleVectors (z : Circle) : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![((2 * Real.pi) • Surface.quarterTurn (planeCircle z), 0), (0, 1),
    ((2 * Real.pi) • planeCircle z, 0)]

/-- The three vectors depend continuously on the point of the circle. -/
theorem continuous_circleVectors : Continuous circleVectors := by
  refine continuous_pi fun j => ?_
  have h0 : Continuous fun z : Circle => Surface.quarterTurn (planeCircle z) :=
    Surface.continuous_quarterTurn.comp continuous_planeCircle
  have h1 : Continuous fun z : Circle => (2 * Real.pi) • Surface.quarterTurn (planeCircle z) :=
    h0.const_smul (2 * Real.pi)
  have h2 : Continuous fun z : Circle => (2 * Real.pi) • planeCircle z :=
    continuous_planeCircle.const_smul (2 * Real.pi)
  fin_cases j
  · exact h1.prodMk continuous_const
  · exact continuous_const
  · exact h2.prodMk continuous_const

/-- The three vectors have positive determinant. -/
theorem det_circleVectors_pos (z : Circle) : 0 < euclideanLineBasis.det (circleVectors z) := by
  rw [euclideanLineBasis_det]
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have h1 := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe] at h1
    exact h1.symm
  have hpi := Real.pi_pos
  simp [circleVectors, Surface.quarterTurn, planeCircle]
  nlinarith [mul_pos hpi hpi]

/-- The frames with the vectors `circleVectors z` at the points `u • planeCircle z` of the plane
at height `0`, for `u` in the unit interval: along the circle for `u = 1`, at the origin for
`u = 0`. -/
def circleFrames : C(unitInterval × Circle, OrientedFrameBundle orientation) :=
  frame.comp ⟨fun x => ⟨(((x.1 : ℝ) • planeCircle x.2, 0), circleVectors x.2),
    det_circleVectors_pos x.2⟩, by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk (Continuous.prodMk ?_ continuous_const)
        (continuous_circleVectors.comp continuous_snd)
      exact (continuous_subtype_val.comp continuous_fst).smul
        (continuous_planeCircle.comp continuous_snd)⟩

/-- The frame loop of the vertical band over the circle of radius `3/2`. -/
def circleFrameLoop : C(Circle, OrientedFrameBundle orientation) :=
  circleFrames.comp ⟨fun z => (1, z), by fun_prop⟩

/-- The loop of frames at the origin with the vectors of the frame loop of the circle. -/
def circleFibreLoop : C(Circle, OrientedFrameBundle orientation) :=
  circleFrames.comp ⟨fun z => (0, z), by fun_prop⟩

/-- Shrinking the circle to the origin is a homotopy from the loop of frames at the origin to
the frame loop of the circle. -/
theorem circleFibreLoop_homotopic : circleFibreLoop.Homotopic circleFrameLoop :=
  ⟨⟨circleFrames, fun _ => rfl, fun _ => rfl⟩⟩

/-- The loop of frames at the origin is a rotation loop: it turns the plane of the third and the
first vector of its frame at `z = 1`. -/
theorem circleFibreLoop_eq :
    circleFibreLoop = OrientedFrameBundle.rotationLoop (circleFibreLoop 1)
      (Fin.cast finrank_eq 2) (Fin.cast finrank_eq 0) (by simp) := by
  ext1 z
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ ?_ (fun m => ?_)
  · change (((0 : unitInterval) : ℝ) • planeCircle z, (0 : ℝ)) =
      (((0 : unitInterval) : ℝ) • planeCircle 1, (0 : ℝ))
    simp
  · obtain ⟨m, rfl⟩ : ∃ m' : Fin 3, m = Fin.cast finrank_eq m' :=
      ⟨Fin.cast finrank_eq.symm m, by simp⟩
    change vec (circleFibreLoop z) m = vec (OrientedFrameBundle.rotationLoop (circleFibreLoop 1)
      (Fin.cast finrank_eq 2) (Fin.cast finrank_eq 0) (by simp) z) m
    rw [vec_rotationLoop]
    change circleVectors z m = if m = 2 then (z : ℂ).re • circleVectors 1 2 +
      (z : ℂ).im • circleVectors 1 0 else if m = 0 then -(z : ℂ).im • circleVectors 1 2 +
      (z : ℂ).re • circleVectors 1 0 else circleVectors 1 m
    fin_cases m
    · refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp [circleVectors, planeCircle, Surface.quarterTurn] <;> ring
      · simp [circleVectors]
    · simp [circleVectors]
    · refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp [circleVectors, planeCircle, Surface.quarterTurn] <;> ring
      · simp [circleVectors]

/-- The velocity of the circle of radius `3/2`, run once by an interval of length `1`, is `2π`
times the quarter turn of its position. -/
theorem hasDerivAt_planeCircleTurn (t : ℝ) :
    HasDerivAt planeCircleTurn ((2 * Real.pi) • Surface.quarterTurn (planeCircleTurn t)) t := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact (Surface.hasDerivAt_planeCircleAngle (2 * Real.pi * t)).scomp t hl

/-- The differential of the vertical band over the circle of radius `3/2` at the points of the
circle. -/
theorem mfderiv_verticalBand_planeCircleTurn (t : ℝ) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (verticalBand planeCircleTurn (fun _ => 0) 1)
        (t, 0) w =
      (w.1 • ((2 * Real.pi) • Surface.quarterTurn (planeCircleTurn t)), w.2) := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) planeCircleTurn t :=
    contDiff_planeCircleTurn.contMDiff.mdifferentiableAt (by simp)
  have h1 := mfderiv_verticalBand (I := 𝓡 2) (γ := planeCircleTurn) (h := fun _ => (0 : ℝ)) 1
    (p := (t, 0)) hγ (differentiableAt_const _)
  rw [h1]
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) planeCircleTurn t w.1 =
      w.1 • ((2 * Real.pi) • Surface.quarterTurn (planeCircleTurn t)) := by
    rw [mfderiv_eq_fderiv, (hasDerivAt_planeCircleTurn t).hasFDerivAt.fderiv]
    rfl
  refine Prod.ext h2 ?_
  change deriv (fun _ : ℝ => (0 : ℝ)) t * w.1 + 1 * w.2 = w.2
  simp

/-- Tangent vectors of the thickened plane with equal foot points and equal vector parts are
equal. -/
theorem tangentBundle_mk_congr {q q' w w' : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q = q')
    (hw : w = w') :
    (⟨q, w⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) = ⟨q', w'⟩ := by
  subst hq
  subst hw
  rfl

/-- The loop `circleFrameLoop` is a frame loop of the vertical band over the circle of radius
`3/2`. -/
theorem isBandFrameLoop_circleFrameLoop :
    IsBandFrameLoop (Manifold.Orientation.euclidean 2) finrank_eq
      (verticalBand planeCircleTurn (fun _ => 0) 1) circleFrameLoop := by
  intro t
  have hq : (((1 : unitInterval) : ℝ) • planeCircle (Circle.exp (2 * Real.pi * t)), (0 : ℝ)) =
      verticalBand planeCircleTurn (fun _ => 0) 1 (t, 0) := by
    simp [verticalBand, planeCircleTurn, planeCircle_exp]
  constructor
  · refine tangentBundle_mk_congr hq ?_
    rw [mfderiv_verticalBand_planeCircleTurn]
    simp [circleVectors, planeCircleTurn, planeCircle_exp]
  · refine tangentBundle_mk_congr hq ?_
    rw [mfderiv_verticalBand_planeCircleTurn]
    simp [circleVectors]

variable {p₀ : OrientedFrameBundle orientation}

/-- Every spin structure of the thickened plane takes the value `-1` on the frame loop of the
vertical band over the circle of radius `3/2`. -/
theorem spinStructure_circleFrameLoop (σ : SpinStructureB orientation p₀)
    {g : FundamentalGroup (OrientedFrameBundle orientation) p₀}
    (hg : RepresentsLoop g circleFrameLoop) : σ.1 g = -1 := by
  have h1 : RepresentsLoop g circleFibreLoop := hg.of_homotopic circleFibreLoop_homotopic.symm
  rw [circleFibreLoop_eq] at h1
  exact σ.2 _ _ _ _ g h1

/-- Every spin structure of the thickened plane takes the value `-1` on every frame loop of the
vertical band over the circle of radius `3/2`, whatever the third vectors of its frames are. -/
theorem spinStructure_of_isBandFrameLoop_circle (σ : SpinStructureB orientation p₀)
    {h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {φ : C(Circle, OrientedFrameBundle orientation)}
    (hφ : IsBandFrameLoop (Manifold.Orientation.euclidean 2) h
      (verticalBand planeCircleTurn (fun _ => 0) 1) φ)
    {g : FundamentalGroup (OrientedFrameBundle orientation) p₀} (hg : RepresentsLoop g φ) :
    σ.1 g = -1 :=
  spinStructure_circleFrameLoop σ
    (hg.of_homotopic (hφ.homotopic isBandFrameLoop_circleFrameLoop))

end ThickenedPlane

end Skein
