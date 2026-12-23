/-
The sign of a curve of frames of three-space.
-/
import Canon.Lemmas.FundamentalGroup.SegValue
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.Matrix.DetPosMul
import Canon.Lemmas.Matrix.DetPosBlock

/-!
# The sign of a curve of frames of three-space

The space `Skein.FrameSign.Frame` of the real `3 × 3` matrices of positive determinant, the
positively oriented frames of `ℝ³` written in columns, is path connected, and its fundamental
group at the identity matrix has a homomorphism `Skein.FrameSign.spin` to `{1, -1}` that takes
the value `-1` on every loop that turns a frame once around in the plane of two of its vectors.

After a choice of paths from the identity matrix to every frame, this homomorphism gives a sign
`Skein.FrameSign.seg F a b` to every segment of a curve of frames `F : ℝ → Frame`
(`FundamentalGroup.segValue`).  The signs of segments satisfy the rule of Chasles, and the sign
of a segment along which the curve closes up does not depend on the choice of paths.

## Main definitions and results

* `Skein.FrameSign.Frame`: the frames of `ℝ³`.
* `Skein.FrameSign.spin`: the homomorphism from the fundamental group of the frames to
  `{1, -1}`.
* `Skein.FrameSign.seg F a b`: the sign of the segment from `a` to `b` of a curve of frames.
* `Skein.FrameSign.seg_rot`: a frame turned once around in the plane of two of its
  vectors has sign `-1`.
* `Skein.FrameSign.seg_mul_right_of_eq`: the sign of a closed curve of frames does not change
  under multiplication on the right by a fixed frame.
* `Skein.FrameSign.seg_rot_right`: the sign of a curve of frames turned by a fixed angle.
-/

open Set unitInterval FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

/-- The positively oriented frames of `ℝ³`: the real `3 × 3` matrices of positive determinant,
whose columns are the three vectors of the frame. -/
abbrev Frame : Type := ↥(Matrix.DetPos (Fin 3))

instance : PathConnectedSpace Frame :=
  isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos

/-- The four vectors of `ℝ⁴` made from a frame of `ℝ³`: the first coordinate vector, followed by
the three vectors of the frame, placed in the last three coordinates. -/
def toFour : C(Frame, Manifold.ClosedBall.PositiveFrames 4) where
  toFun F := ⟨fun k => WithLp.toLp 2 fun l => Matrix.succBlock F.1 l k, by
    change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det _
    rw [Module.Basis.det_apply]
    have h : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
        (fun k => WithLp.toLp 2 fun l => Matrix.succBlock F.1 l k) = Matrix.succBlock F.1 := by
      ext l k
      simp [Module.Basis.toMatrix_apply]
    rw [h, Matrix.det_succBlock]
    exact F.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    exact (continuous_apply k).comp ((continuous_apply l).comp
      (Matrix.continuous_succBlock.comp continuous_subtype_val))

/-- The closed curve of frames that turns the frame `F` once around in the plane of its `i`-th
and `j`-th vectors, from the `i`-th towards the `j`-th. -/
def turn (F : Frame) (i j : Fin 3) (h : i ≠ j) : C(Circle, Frame) :=
  ⟨fun z => F * Matrix.rotationLoop i j h z, by fun_prop⟩

/-- The frames of a turning frame. -/
theorem coe_turn (F : Frame) (i j : Fin 3) (h : i ≠ j) (z : Circle) :
    (turn F i j h z : Matrix (Fin 3) (Fin 3) ℝ) = F.1 * Matrix.planeRotation i j (z : ℂ) :=
  rfl

/-- The map to the positive frames of `ℝ⁴` carries a turning frame to a rotation loop. -/
theorem toFour_comp_turn (F : Frame) (i j : Fin 3) (h : i ≠ j) :
    toFour.comp (turn F i j h) =
      Manifold.ClosedBall.PositiveFrames.rotationLoop (toFour F) i.succ j.succ
        (fun h' => h (Fin.succ_injective _ h')) := by
  ext1 z
  apply Subtype.ext
  funext k
  change (WithLp.toLp 2 fun l => Matrix.succBlock (turn F i j h z).1 l k) =
    Manifold.ClosedBall.PositiveFrames.rotate (toFour F).1 i.succ j.succ z k
  ext l
  unfold Manifold.ClosedBall.PositiveFrames.rotate
  rw [coe_turn]
  refine Fin.cases ?_ (fun k' => ?_) k <;> refine Fin.cases ?_ (fun l' => ?_) l
  · simp [(Fin.succ_ne_zero _).symm, toFour]
  · simp [(Fin.succ_ne_zero _).symm, toFour]
  · simp only [Matrix.succBlock_zero_succ, Fin.succ_inj, toFour]
    split_ifs <;> simp
  · have e1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have e2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have e3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    simp only [Matrix.succBlock_succ_succ, Fin.succ_inj, toFour, ContinuousMap.coe_mk,
      Matrix.mul_apply, Matrix.planeRotation_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k' <;> simp at h ⊢ <;>
      simp only [e1, e2, e3, Matrix.succBlock_succ_succ] <;> ring

/-- The homomorphism from the fundamental group of the frames of `ℝ³` at the identity matrix to
`{1, -1}` whose value is `-1` on every turning frame. -/
def spin : FundamentalGroup Frame 1 →* ℤˣ :=
  (Manifold.ClosedBall.PositiveFrames.exists_monoidHom_four (toFour 1)).choose.comp
    (FundamentalGroup.map toFour 1)

/-- The homomorphism `spin` takes the value `-1` on every element of the fundamental group that
represents a turning frame. -/
theorem spin_eq_neg_one {F : Frame} {i j : Fin 3} {h : i ≠ j} {g : FundamentalGroup Frame 1}
    (hg : RepresentsLoop g (turn F i j h)) : spin g = -1 := by
  have h1 := hg.map toFour
  rw [toFour_comp_turn] at h1
  exact (Manifold.ClosedBall.PositiveFrames.exists_monoidHom_four (toFour 1)).choose_spec
    _ _ _ _ _ h1

/-- A chosen path from the identity matrix to every frame. -/
def spider (F : Frame) : Path (1 : Frame) F :=
  PathConnectedSpace.somePath 1 F

/-- The sign of the segment from `a` to `b` of a curve `F` of frames of `ℝ³`: the value of the
homomorphism `spin` on the loop that runs from the identity matrix to `F a` along a chosen path,
along `F` to `F b`, and back along a chosen path; `1` if `F` is not continuous on the segment
between `a` and `b`. -/
abbrev seg (F : ℝ → Frame) (a b : ℝ) : ℤˣ :=
  segValue spin spider F a b

/-- The sign of a segment run backwards is the sign of the segment. -/
theorem seg_symm (F : ℝ → Frame) (a b : ℝ) : seg F b a = seg F a b := by
  rw [seg, segValue_symm, Int.units_inv_eq_self]

/-- The sign of a frame turning once around in the plane of two of its vectors is `-1`. -/
theorem seg_turn (F : Frame) (i j : Fin 3) (h : i ≠ j) :
    seg (fun t : ℝ => turn F i j h (Circle.exp (2 * Real.pi * t))) 0 1 = -1 := by
  obtain ⟨g, hg⟩ := exists_representsLoop (x₀ := (1 : Frame)) (turn F i j h)
  rw [seg, segValue_circle _ hg]
  exact spin_eq_neg_one hg

/-- The frame `F` turned by the angle `θ` in the plane of its `i`-th and `j`-th vectors, from
the `i`-th towards the `j`-th. -/
def rot (F : Frame) (i j : Fin 3) (h : i ≠ j) (θ : ℝ) : Frame :=
  turn F i j h (Circle.exp θ)

/-- The underlying matrix of a turned frame. -/
theorem coe_rot (F : Frame) (i j : Fin 3) (h : i ≠ j) (θ : ℝ) :
    (rot F i j h θ : Matrix (Fin 3) (Fin 3) ℝ) =
      F.1 * Matrix.planeRotation i j (Circle.exp θ : ℂ) :=
  rfl

/-- A turned frame depends continuously on the angle. -/
theorem continuous_rot (F : Frame) (i j : Fin 3) (h : i ≠ j) : Continuous (rot F i j h) := by
  unfold rot
  fun_prop

/-- Turning by the angle `0` does nothing. -/
@[simp]
theorem rot_zero (F : Frame) (i j : Fin 3) (h : i ≠ j) : rot F i j h 0 = F := by
  apply Subtype.ext
  rw [coe_rot, Circle.exp_zero, Circle.coe_one, Matrix.planeRotation_one, mul_one]

/-- Turning by `θ` and then by `θ'` is turning by `θ + θ'`. -/
theorem rot_rot (F : Frame) (i j : Fin 3) (h : i ≠ j) (θ θ' : ℝ) :
    rot (rot F i j h θ) i j h θ' = rot F i j h (θ + θ') := by
  apply Subtype.ext
  rw [coe_rot, coe_rot, coe_rot, mul_assoc, Matrix.planeRotation_mul h, Circle.exp_add,
    Circle.coe_mul]

/-- The sign of a frame turning by a full turn, from any angle, is `-1`. -/
theorem seg_rot (F : Frame) (i j : Fin 3) (h : i ≠ j) (θ : ℝ) :
    seg (rot F i j h) θ (θ + 2 * Real.pi) = -1 := by
  have h1 := seg_turn (rot F i j h θ) i j h
  have h2 : (fun t : ℝ => turn (rot F i j h θ) i j h (Circle.exp (2 * Real.pi * t))) =
      rot F i j h ∘ fun t : ℝ => θ + 2 * Real.pi * t := by
    funext t
    exact rot_rot F i j h θ (2 * Real.pi * t)
  rw [h2, seg, segValue_comp (s := univ) ordConnected_univ (continuous_rot F i j h).continuousOn
    (by fun_prop) (mapsTo_univ _ _)] at h1
  simpa using h1

/-- The sign of a closed curve of frames does not change when its frames are multiplied on the
right by a fixed frame. -/
theorem seg_mul_right_of_eq {F : ℝ → Frame} {a b : ℝ} (hF : ContinuousOn F (uIcc a b))
    (hab : F a = F b) (C : Frame) : seg (fun t => F t * C) a b = seg F a b := by
  let G : ℝ × ℝ → Frame := fun p => F p.1 * (spider C).extend p.2
  have hG : ContinuousOn G (uIcc a b ×ˢ uIcc (0 : ℝ) 1) :=
    (hF.comp continuousOn_fst fun p hp => hp.1).mul
      ((spider C).continuous_extend.comp continuous_snd).continuousOn
  have h := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) hG
    (fun u _ => by simp only [G, hab])
  have h0 : (fun t => G (t, 0)) = F := by
    funext t
    simp [G]
  have h1 : (fun t => G (t, 1)) = fun t => F t * C := by
    funext t
    simp [G]
  rw [h0, h1] at h
  exact h.symm

/-- **Turning a curve of frames.**  The sign of the curve obtained by turning every frame of a
curve `F` by the fixed angle `α` in the plane of its `i`-th and `j`-th vectors is the sign of
`F`, times the signs of the two curves that turn the first and the last frame of `F` from the
angle `0` to the angle `α`. -/
theorem seg_rot_right {F : ℝ → Frame} {a b : ℝ} (hF : ContinuousOn F (uIcc a b)) (i j : Fin 3)
    (h : i ≠ j) (α : ℝ) :
    seg (fun t => rot (F t) i j h α) a b =
      seg F a b * seg (rot (F a) i j h) 0 α * seg (rot (F b) i j h) 0 α := by
  let G : ℝ × ℝ → Frame := fun p => rot (F p.1) i j h p.2
  have hG : ContinuousOn G (uIcc a b ×ˢ uIcc (0 : ℝ) α) := by
    have h1 : Continuous fun p : ℝ × ℝ => Matrix.rotationLoop i j h (Circle.exp p.2) := by
      fun_prop
    exact (hF.comp continuousOn_fst fun p hp => hp.1).mul h1.continuousOn
  have hsq := segValue_square (φ := spin) (η := spider) hG
  have h0 : (fun t => G (t, 0)) = F := by
    funext t
    exact rot_zero (F t) i j h
  rw [h0] at hsq
  change seg F a b * seg (rot (F b) i j h) 0 α =
    seg (rot (F a) i j h) 0 α * seg (fun t => rot (F t) i j h α) a b at hsq
  calc seg (fun t => rot (F t) i j h α) a b
      = seg (rot (F a) i j h) 0 α *
          (seg (rot (F a) i j h) 0 α * seg (fun t => rot (F t) i j h α) a b) := by
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = seg F a b * seg (rot (F a) i j h) 0 α * seg (rot (F b) i j h) 0 α := by
        rw [← hsq, mul_left_comm, mul_assoc]

end FrameSign

end Skein
