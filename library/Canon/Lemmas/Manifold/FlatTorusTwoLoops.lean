/-
Loops of frames of the flat two-torus and the values of spin structures on them.
-/
import Canon.Lemmas.Manifold.FlatTorusTwoSpin
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Loops of frames of the flat two-torus

The frame at a point with the columns of a matrix as its vectors depends continuously on the point
and the matrix.  So the tangent frames along a small round circle deform to a turn of one frame,
on which every spin structure is `-1`, while on the constant frames along a coordinate circle two
spin structures differ, that of the invariant framing being `1` there.

## Main definitions and results

* `Manifold.FlatTorus.frameAt`: the frame at a point with given matrix.
* `Manifold.FlatTorus.roundCircle r`, `Manifold.FlatTorus.coordinateCircle`: the two loops.
* `Manifold.FlatTorus.roundCircle_homotopic`: the first deforms to a turn of a frame.
* `Manifold.FlatTorus.exists_rigidSpinStructure_coordinateCircle`: the two values on the second.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- A map into the tangent bundle of the flat torus given by continuous base points and continuous
vectors of `ℝᵈ` is continuous. -/
theorem continuous_totalSpaceMk {X : Type*} [TopologicalSpace X] {f : X → FlatTorus d}
    {v : X → EuclideanSpace ℝ (Fin d)} (w : (x : X) → TangentSpace (𝓡 d) (f x))
    (hf : Continuous f) (hv : Continuous v) (hw : ∀ x, w x = v x) :
    Continuous (fun x => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) (f x) (w x) :
      TangentBundle (𝓡 d) (FlatTorus d))) := by
  refine continuous_iff_continuousAt.2 fun x₀ =>
    (FiberBundle.continuousAt_totalSpace _ _).2 ⟨hf.continuousAt, ?_⟩
  refine hv.continuousAt.congr ?_
  have hs : ∀ᶠ x in 𝓝 x₀, f x ∈ (extChartAt (𝓡 d) (f x₀)).source :=
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x₀))
  filter_upwards [hs] with x hx
  rw [TangentBundle.trivializationAt_apply]
  have h := tangentCoordChange_eq_id (x := f x) (y := f x₀) (z := f x)
    (mem_extChartAt_source (f x)) hx
  rw [tangentCoordChange_def] at h
  simp only [extChartAt, mfld_simps] at h ⊢
  rw [h]
  exact (hw x).symm

/-- The standard basis as a basis of a tangent space of the two-torus. -/
def pointBasis (q : FlatTorus 2) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) q) :=
  frameBasis (d := 2)

/-- The frame at the point `q` whose vectors are the columns of the matrix `A`. -/
def frameAt : C(FlatTorus 2 × ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
    OrientedFrameBundle (FlatTorus.orientation 2)) where
  toFun x := ⟨(x.1, fun i => ⟨x.1, ∑ j, x.2.1 j i • pointBasis x.1 j⟩),
    OrientedFrameBundle.isOrientedFrame_sum_smul (o := FlatTorus.orientation 2) (pointBasis x.1)
      (Basis.orientation_reindex _ _) x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_pi fun i =>
      continuous_totalSpaceMk (v := fun x : FlatTorus 2 × ↥(Matrix.DetPos _) =>
        ∑ j, x.2.1 j i • frameBasis (d := 2) j) _ continuous_fst ?_ fun _ => rfl)) _
    refine continuous_finsetSum _ fun j _ => ?_
    refine Continuous.fun_smul ?_ continuous_const
    exact Continuous.matrix_elem (Continuous.subtype_val continuous_snd) j i

/-- The matrix of `frameAt (q, A)` is `A`. -/
theorem vectorsMatrix_frameAt (q : FlatTorus 2)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) :
    vectorsMatrix (frameAt (q, A)) = A.1 := by
  ext a b
  show (frameBasis (d := 2)).repr (∑ j, A.1 j b • frameBasis (d := 2) j) a = A.1 a b
  rw [Basis.repr_sum_self]

/-- The first index of a frame of the torus. -/
def firstIndex : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := blockIndex.symm 0

/-- The second index of a frame of the torus. -/
def secondIndex : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := blockIndex.symm 1

/-- The two indices differ. -/
theorem firstIndex_ne_secondIndex : firstIndex ≠ secondIndex := fun h =>
  absurd (blockIndex.symm.injective h) (by decide)

/-- The point of the plane with the coordinates of a complex number of absolute value one. -/
def unitVector (z : Circle) : EuclideanSpace ℝ (Fin 2) := !₂[(z : ℂ).re, (z : ℂ).im]

/-- It is continuous. -/
theorem continuous_unitVector : Continuous unitVector := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val

/-- The frames along the round circle of radius `r` about the origin, counterclockwise: at the
point of `z` the velocity and the inward normal, whose matrix is the rotation by `i z`. -/
def roundCircle (r : ℝ) : C(Circle, OrientedFrameBundle (FlatTorus.orientation 2)) :=
  frameAt.comp ⟨fun z => (proj (r • unitVector z),
      Matrix.rotationLoop firstIndex secondIndex firstIndex_ne_secondIndex
        (Circle.exp (Real.pi / 2) * z)),
    (continuous_proj.comp (continuous_unitVector.const_smul r)).prodMk
      ((ContinuousMap.continuous _).comp (continuous_const.mul continuous_id))⟩

/-- The first vector of `roundCircle r` at `z` is the velocity `(-Im z, Re z)` of the circle. -/
theorem roundCircle_apply (r : ℝ) (z : Circle) :
    (roundCircle r z).1.1 = proj (r • unitVector z) ∧
      (((roundCircle r z).1.2 firstIndex).2 : EuclideanSpace ℝ (Fin 2)) =
        !₂[-(z : ℂ).im, (z : ℂ).re] := by
  refine ⟨rfl, ?_⟩
  show ∑ j, Matrix.planeRotation firstIndex secondIndex
    ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) j firstIndex • frameBasis (d := 2) j = _
  rw [← blockIndex.symm.sum_comp, Fin.sum_univ_two]
  have e : ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) = Complex.I * (z : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_exp]
    simp [Complex.exp_pi_div_two_mul_I]
  have h0 : frameBasis (d := 2) (blockIndex.symm 0) = EuclideanSpace.single 0 1 := by
    simp [frameBasis, blockIndex]
  have h1 : frameBasis (d := 2) (blockIndex.symm 1) = EuclideanSpace.single 1 1 := by
    simp [frameBasis, blockIndex]
  rw [h0, h1, e]
  ext i
  fin_cases i <;> simp [Matrix.planeRotation_apply, firstIndex, secondIndex]

/-- The frames along a small round circle deform to a turn of one frame. -/
theorem roundCircle_homotopic (r : ℝ) :
    (roundCircle r).Homotopic
      (OrientedFrameBundle.rotationLoop (frameAt (0, 1)) firstIndex secondIndex
        firstIndex_ne_secondIndex) := by
  let H : C(unitInterval × Circle, OrientedFrameBundle (FlatTorus.orientation 2)) :=
    frameAt.comp ⟨fun x => (proj (((1 - (x.1 : ℝ)) * r) • unitVector x.2),
        Matrix.rotationLoop firstIndex secondIndex firstIndex_ne_secondIndex
          (Circle.exp ((1 - (x.1 : ℝ)) * (Real.pi / 2)) * x.2)),
      (continuous_proj.comp (Continuous.smul
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
        (continuous_unitVector.comp continuous_snd))).prodMk
        ((ContinuousMap.continuous _).comp
          ((Circle.exp.continuous.comp ((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).mul continuous_const)).mul
            continuous_snd))⟩
  refine ⟨{ toContinuousMap := H, map_zero_left := fun z => ?_, map_one_left := fun z => ?_ }⟩
  · simp [H, roundCircle]
  · show H (1, z) = _
    refine (show H (1, z) = frameAt (0, Matrix.rotationLoop firstIndex secondIndex
      firstIndex_ne_secondIndex z) by simp [H, proj_zero]).trans ?_
    rw [← OrientedFrameBundle.frameOfMatrix_rotationLoop]
    refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_
    rw [OrientedFrameBundle.vec_frameOfMatrix]
    show ∑ j, _ • frameBasis (d := 2) j = ∑ j, _ • (∑ l, (1 : Matrix _ _ ℝ) l j •
      frameBasis (d := 2) l)
    simp [Matrix.one_apply]

/-- The constant frames along the first coordinate circle. -/
def coordinateCircle : C(Circle, OrientedFrameBundle (FlatTorus.orientation 2)) :=
  frameAt.comp ⟨fun z => (Function.update (0 : FlatTorus 2) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z), 1),
    (continuous_const.update 0 (Homeomorph.continuous _)).prodMk continuous_const⟩

/-- Two spin structures of the two-torus have the values `1` and `-1` on the constant frames
along a coordinate circle: that of the invariant framing and one twisted along the circle. -/
theorem exists_rigidSpinStructure_coordinateCircle :
    ∃ q q' : RigidSpinStructure (FlatTorus.orientation 2),
      q.toFun (FundamentalGroup.circleLoop coordinateCircle) = 1 ∧
        q'.toFun (FundamentalGroup.circleLoop coordinateCircle) = -1 := by
  obtain ⟨τ, hτr, hτl⟩ := Matrix.exists_transport_detPos (n := 3) rfl
  let c : C(FlatTorus 2, Circle) :=
    ⟨fun x => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x 0),
      (Homeomorph.continuous _).comp (continuous_apply 0)⟩
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let R : C(OrientedFrameBundle (FlatTorus.orientation 2), ↥(Matrix.DetPos (Fin 3))) :=
    ((Matrix.rotationLoop (1 : Fin 3) 2 h12).comp c).comp OrientedFrameBundle.proj
  let q : RigidSpinStructure (FlatTorus.orientation 2) :=
    .ofTransport (τ.comap frameMatrix) fun p i j h =>
      (τ.toFun_congr _ _ fun t => frameMatrix_rotationLoop p i j h _).trans
        (hτr (frameMatrix p) (blockIndex i).succ (blockIndex j).succ
          fun e => h (blockIndex.injective (Fin.succ_injective _ e)))
  let q' : RigidSpinStructure (FlatTorus.orientation 2) :=
    .ofTransport (τ.comap (R * frameMatrix)) fun p i j h =>
      (τ.toFun_congr _ _ fun t => by
        show R _ * frameMatrix (OrientedFrameBundle.rotationLoop p i j h _) = _
        rw [frameMatrix_rotationLoop, ← mul_assoc]
        rfl).trans (hτr (R p * frameMatrix p) (blockIndex i).succ (blockIndex j).succ
          fun e => h (blockIndex.injective (Fin.succ_injective _ e)))
  have hP : ∀ z, frameMatrix (coordinateCircle z) = 1 := fun z => Subtype.ext <| by
    show Matrix.succBlock ((vectorsMatrix (frameAt (Function.update (0 : FlatTorus 2) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z), 1))).submatrix
        blockIndex.symm blockIndex.symm) = 1
    erw [vectorsMatrix_frameAt]
    show Matrix.succBlock ((1 : Matrix _ _ ℝ).submatrix blockIndex.symm blockIndex.symm) = 1
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
      simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero]
  have hR : ∀ z, R (coordinateCircle z) = Matrix.rotationLoop (1 : Fin 3) 2 h12 z := fun z => by
    show Matrix.rotationLoop (1 : Fin 3) 2 h12 (AddCircle.homeomorphCircle (T := (1 : ℝ))
      one_ne_zero (Function.update (0 : FlatTorus 2) 0
        ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) 0)) = _
    exact congrArg _ ((congrArg _ (Function.update_self (β := fun _ : Fin 2 => AddCircle (1 : ℝ))
      _ _ _)).trans (Homeomorph.apply_symm_apply _ _))
  refine ⟨q, q', (τ.toFun_congr _ (Path.refl 1) fun t => hP _).trans (τ.map_refl 1), ?_⟩
  exact (τ.toFun_congr _ _ fun t => by
    show R (coordinateCircle _) * frameMatrix (coordinateCircle _) = _
    rw [hR, hP]
    rfl).trans (hτl 1 1 2 h12)

end Manifold.FlatTorus

end
