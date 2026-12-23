/-
A flat frame turned about its second field by an angle depending on the third coordinate.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelSolution
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.FrameRotation.Inverse
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets
import Canon.Lemmas.SeibergWitten.FrameRotation.SpinConnection

/-!
# A flat frame turned about its second field

Let `f` be a frame of commuting fields and `θ` a function constant along the first two.  Turning
`f` about its second field by `θ` gives a frame in which the first field of `f` has the direction
`(cos θ, 0, -sin θ)`: it is parallel and sweeps no area, and the two base gauge fields agree.  So
a configuration solves the equations of that field in the turned frame exactly when its turn back
solves them in `f`.

## Main definitions

* `SeibergWitten.Cylinder.turnMatrix`, `SeibergWitten.Cylinder.turnedFrame`: the turn.

## Main results

* `SeibergWitten.Cylinder.isParallelRegion_turnedFrame`: the field is parallel.
* `SeibergWitten.Cylinder.abs_structureFunction_turnedFrame_le`: the structure functions.
* `SeibergWitten.Cylinder.seibergWittenAt_turnedBack`: the equations in the flat frame.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Quaternion Manifold Matrix Module

noncomputable section

namespace SeibergWitten.Cylinder

/-- The rotation about the second axis by the angle `t`. -/
def turnMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

theorem turnMatrix_orthogonal (t : ℝ) :
    turnMatrix t * (turnMatrix t)ᵀ = 1 ∧ (turnMatrix t).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnMatrix, Matrix.mul_apply, Fin.sum_univ_three, ← pow_two, mul_comm]
  · simp [turnMatrix, Matrix.det_fin_three, ← pow_two]

theorem turnMatrix_mulVec_single (t : ℝ) :
    turnMatrix t *ᵥ Pi.single 0 1 = ![Real.cos t, 0, -Real.sin t] := by
  rw [Matrix.mulVec_single_one]
  funext i
  fin_cases i <;> simp [turnMatrix]

theorem contDiff_turnMatrix (i j : Fin 3) : ContDiff ℝ ∞ fun t => turnMatrix t i j := by
  fin_cases i <;> fin_cases j <;> simp [turnMatrix] <;> fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : Fin 3 → (x : M) → TangentSpace I x}

/-- The frame `f` turned about its second field by the angle `θ`. -/
def turnedFrame (f : Fin 3 → (x : M) → TangentSpace I x) (θ : M → ℝ) (i : Fin 3) (x : M) :
    TangentSpace I x :=
  ∑ k, turnMatrix (θ x) i k • f k x

variable (hf : IsLocalFrameOn I E ∞ f univ) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
include hf hθ

/-- The turned fields are a frame. -/
theorem isLocalFrameOn_turnedFrame : IsLocalFrameOn I E ∞ (turnedFrame f θ) univ where
  linearIndependent {x} hx := by
    have h := ((hf.toBasisAt hx).is_basis_iff_det (v := fun i => turnedFrame f θ i x)).2 (by
      have h1 := Basis.det_sum_smul (hf.toBasisAt hx) (turnMatrix (θ x))
      simp only [hf.toBasisAt_coe] at h1
      show IsUnit ((hf.toBasisAt hx).det fun i => ∑ k, turnMatrix (θ x) i k • f k x)
      rw [h1, (turnMatrix_orthogonal _).2]
      exact isUnit_one)
    exact h.1
  generating {x} hx := by
    have h := ((hf.toBasisAt hx).is_basis_iff_det (v := fun i => turnedFrame f θ i x)).2 (by
      have h1 := Basis.det_sum_smul (hf.toBasisAt hx) (turnMatrix (θ x))
      simp only [hf.toBasisAt_coe] at h1
      show IsUnit ((hf.toBasisAt hx).det fun i => ∑ k, turnMatrix (θ x) i k • f k x)
      rw [h1, (turnMatrix_orthogonal _).2]
      exact isUnit_one)
    exact h.2.ge
  contMDiffOn i := ContMDiffOn.sum_section fun k _ =>
    ContMDiffOn.smul_section (((contDiff_turnMatrix i k).comp_contMDiff hθ).contMDiffOn)
      (hf.contMDiffOn k)

omit hθ in
/-- Its matrix in `f`. -/
theorem frameMatrix_turnedFrame (x : M) :
    frameMatrix hf (turnedFrame f θ) x = turnMatrix (θ x) := by
  ext i j
  exact hf.coeff_sum_smul (mem_univ x) (fun k => turnMatrix (θ x) i k) j

omit hθ in
/-- It is a rotation. -/
theorem rotation_turnedFrame :
    (∀ x, frameMatrix hf (turnedFrame f θ) x * (frameMatrix hf (turnedFrame f θ) x)ᵀ = 1) ∧
      ∀ x, (frameMatrix hf (turnedFrame f θ) x).det = 1 := by
  constructor <;> intro x <;> rw [frameMatrix_turnedFrame hf]
  exacts [(turnMatrix_orthogonal _).1, (turnMatrix_orthogonal _).2]

variable {he : IsLocalFrameOn I E ∞ (turnedFrame f θ) univ}

omit hθ in
/-- The direction of the first field of `f` in the turned frame. -/
theorem direction_turnedFrame (x : M) :
    direction he (f 0) x = ![Real.cos (θ x), 0, -Real.sin (θ x)] := by
  rw [direction_eq_mulVec hf he ((rotation_turnedFrame hf).1 x), frameMatrix_turnedFrame hf,
    direction_frame_eq hf 0]
  exact turnMatrix_mulVec_single _

variable [FiniteDimensional ℝ E]
  (hd : ∀ x k, k ≠ 2 → frameDeriv f k θ x = 0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] hf in
/-- The derivative of a function of the angle along a turned field. -/
theorem frameDeriv_comp_angle {F : ℝ → ℝ} {F' : ℝ} {x : M} (hF : HasDerivAt F F' (θ x))
    (k : Fin 3) : frameDeriv f k (fun y => F (θ y)) x = F' * frameDeriv f k θ x := by
  unfold frameDeriv
  rw [show (fun y => F (θ y)) = F ∘ θ from rfl,
    mfderiv_comp x hF.differentiableAt.mdifferentiableAt (hθ.mdifferentiableAt (by simp))]
  show mfderiv 𝓘(ℝ) 𝓘(ℝ) F (θ x) (mfderiv I 𝓘(ℝ) θ x (f k x)) = _
  rw [mfderiv_eq_fderiv, hF.hasFDerivAt.fderiv]
  have key : ∀ v : ℝ, (ContinuousLinearMap.toSpanSingleton ℝ F' : ℝ →L[ℝ] ℝ) v = F' * v :=
    fun v => by simp [mul_comm]
  exact key _

omit [FiniteDimensional ℝ E] in
/-- The angular velocity of the turn. -/
theorem frameAngularVelocity_turnedFrame (k : Fin 3) (x : M) :
    frameAngularVelocity hf (turnedFrame f θ) k x = ![0, frameDeriv f k θ x, 0] := by
  have hrow : ∀ j, frameDeriv f k (fun z => frameMatrix hf (turnedFrame f θ) z j) x =
      frameDeriv f k θ x • ![![-Real.sin (θ x), 0, Real.cos (θ x)], 0,
        ![-Real.cos (θ x), 0, -Real.sin (θ x)]] j := fun j => by
    have hm : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun z => turnMatrix (θ z) j) x :=
      (contMDiff_pi_space.2 fun l =>
        (contDiff_turnMatrix j l).comp_contMDiff hθ).mdifferentiableAt (by simp)
    simp only [frameMatrix_turnedFrame hf]
    funext l
    have h1 := frameDeriv_clm_apply f k
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l) hm
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [← h1]
    have hdd : HasDerivAt (fun t => turnMatrix t j l)
        (![![-Real.sin (θ x), 0, Real.cos (θ x)], 0,
          ![-Real.cos (θ x), 0, -Real.sin (θ x)]] j l) (θ x) := by
      have hs := Real.hasDerivAt_sin (θ x)
      have hc := Real.hasDerivAt_cos (θ x)
      have hs' : HasDerivAt (fun t => -Real.sin t) (-Real.cos (θ x)) (θ x) := hs.neg
      fin_cases j <;> fin_cases l <;> simp [turnMatrix, hasDerivAt_const, hc, hs, hs']
    rw [frameDeriv_comp_angle hθ hdd, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hcs := Real.sin_sq_add_cos_sq (θ x)
  simp only [frameAngularVelocity, angularVelocity, hrow]
  simp only [frameMatrix_turnedFrame hf, Fin.sum_univ_three]
  funext l
  fin_cases l <;> simp [turnMatrix, cross_apply]
  all_goals linear_combination (frameDeriv f k θ x) * hcs

variable (h0 : ∀ i j k x, structureFunction hf i j k x = 0)
include hd h0

/-- **The connection vectors of the turned frame.** -/
theorem spinVector_turnedFrame (i : Fin 3) (x : M) :
    spinVector he i x = ![0, -(frameDeriv f 2 θ x * turnMatrix (θ x) i 2), 0] := by
  have hflat : ∀ m, spinCoeff hf m x = 0 := fun m => by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, h0]
  have h1 : spinCoeff he i x = imQ ![0, -(frameDeriv f 2 θ x * turnMatrix (θ x) i 2), 0] := by
    rw [spinCoeff_of_rotation hf he (rotation_turnedFrame hf).1 (rotation_turnedFrame hf).2]
    simp only [hflat, zero_sub, frameAngularVelocity_turnedFrame hf hθ,
      frameMatrix_turnedFrame hf, Fin.sum_univ_three, hd x 0 (by decide), hd x 1 (by decide)]
    have hn : ∀ v : Fin 3 → ℝ, -imQ v = imQ (-v) := fun v => (map_neg imQCLM v).symm
    simp only [hn, rotQ_imQ]
    fin_cases i <;> ext <;> simp [turnMatrix, imQ_re, imQ_imI, imQ_imJ, imQ_imK, mul_comm]
  have h2 : imQ (spinVector he i x) = _ := h1
  funext m
  fin_cases m
  exacts [congrArg QuaternionAlgebra.imI h2, congrArg QuaternionAlgebra.imJ h2,
    congrArg QuaternionAlgebra.imK h2]

omit hd h0 [FiniteDimensional ℝ E] in
/-- The derivative of the direction along a turned field. -/
theorem frameDeriv_direction_turnedFrame (hd : ∀ x k, k ≠ 2 → frameDeriv f k θ x = 0)
    (i : Fin 3) (x : M) :
    frameDeriv (turnedFrame f θ) i (direction he (f 0)) x =
      (frameDeriv f 2 θ x * turnMatrix (θ x) i 2) • ![-Real.sin (θ x), 0, -Real.cos (θ x)] := by
  have hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (f 0)) := by
    rw [show direction he (f 0) = fun y => ![Real.cos (θ y), 0, -Real.sin (θ y)] from
      funext (direction_turnedFrame hf)]
    refine contMDiff_pi_space.2 fun l => ?_
    fin_cases l
    · exact (Real.contDiff_cos.comp_contMDiff hθ)
    · exact contMDiff_const
    · exact (Real.contDiff_sin.neg.comp_contMDiff hθ)
  funext l
  have h1 := frameDeriv_clm_apply (turnedFrame f θ) i
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l)
    (hdir.mdifferentiableAt (by simp) (x := x))
  simp only [ContinuousLinearMap.proj_apply, direction_turnedFrame hf] at h1
  rw [← h1, frameDeriv_eq_sum_frameMatrix_smul hf (turnedFrame f θ) i]
  simp only [frameMatrix_turnedFrame hf, Fin.sum_univ_three]
  fin_cases l
  · simp [frameDeriv_comp_angle hθ (Real.hasDerivAt_cos (θ x)), hd x 0 (by decide),
      hd x 1 (by decide)]
    ring
  · simp [frameDeriv_fun_const]
  · have hs : HasDerivAt (fun t => -Real.sin t) (-Real.cos (θ x)) (θ x) :=
      (Real.hasDerivAt_sin (θ x)).neg
    simp [frameDeriv_comp_angle hθ hs, hd x 0 (by decide), hd x 1 (by decide)]
    ring

/-- **The first field of `f` is parallel in the turned frame.** -/
theorem isParallelRegion_turnedFrame : IsParallelRegion he (f 0) univ where
  isOpen := isOpen_univ
  contMDiffOn_direction := by
    rw [show direction he (f 0) = fun y => ![Real.cos (θ y), 0, -Real.sin (θ y)] from
      funext (direction_turnedFrame hf)]
    refine (contMDiff_pi_space.2 fun l => ?_).contMDiffOn
    fin_cases l
    · exact (Real.contDiff_cos.comp_contMDiff hθ)
    · exact contMDiff_const
    · exact (Real.contDiff_sin.neg.comp_contMDiff hθ)
  isParallelAt x _ := by
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
    · simp [direction_turnedFrame hf, dotProduct, Fin.sum_univ_three, ← pow_two]
    · rw [show direction he (f 0) = fun y => ![Real.cos (θ y), 0, -Real.sin (θ y)] from
        funext (direction_turnedFrame hf)]
      refine (contMDiff_pi_space.2 fun l => ?_).mdifferentiableAt (n := ∞) (by simp)
      fin_cases l
      · exact (Real.contDiff_cos.comp_contMDiff hθ)
      · exact contMDiff_const
      · exact (Real.contDiff_sin.neg.comp_contMDiff hθ)
    · rw [frameDeriv_direction_turnedFrame hf hθ hd, spinVector_turnedFrame hf hθ hd h0,
        direction_turnedFrame hf]
      funext l
      fin_cases l <;> simp [cross_apply] <;> ring
    · simp [direction_turnedFrame hf, spinVector_turnedFrame hf hθ hd h0, dotProduct,
        Fin.sum_univ_three]

omit h0 [FiniteDimensional ℝ E] in
/-- The direction sweeps no area. -/
theorem areaComponent_turnedFrame (i l : Fin 3) (x : M) :
    areaComponent (turnedFrame f θ) (direction he (f 0)) i l x = 0 := by
  simp [areaComponent, frameDeriv_direction_turnedFrame hf hθ hd, direction_turnedFrame hf,
    cross_apply, dotProduct, Fin.sum_univ_three]

/-- **The structure functions of the turned frame** are bounded by the speed of the turn. -/
theorem abs_structureFunction_turnedFrame_le {B : ℝ} (hB : ∀ x, |frameDeriv f 2 θ x| ≤ B)
    (x : M) (i j k : Fin 3) : |structureFunction he i j k x| ≤ 2 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hc : ∀ i j k, structureFunction he j i k x = -structureFunction he i j k x := fun i j k => by
    unfold structureFunction
    rw [VectorField.mlieBracket_swap_apply, map_neg]
  have hΓ : ∀ i j k, |frameLeviCivitaCoeff he i j k x| ≤ B := by
    intro i j k
    have hs : ∀ m, |spinVector he i x m| ≤ B := fun m => by
      rw [spinVector_turnedFrame hf hθ hd h0]
      have ht : |turnMatrix (θ x) i 2| ≤ 1 := by
        fin_cases i <;> simp [turnMatrix, Real.abs_sin_le_one, Real.abs_cos_le_one]
      fin_cases m <;> simp [hB0, abs_mul]
      exact (mul_le_mul (hB x) ht (abs_nonneg _) hB0).trans_eq (mul_one B)
    have hanti : ∀ j k, frameLeviCivitaCoeff he i j k x = -frameLeviCivitaCoeff he i k j x :=
      fun j k => by
        unfold frameLeviCivitaCoeff
        rw [hc i j k, hc i k j, hc j k i]
        ring
    have hz : ∀ j, frameLeviCivitaCoeff he i j j x = 0 := fun j => by linarith [hanti j j]
    have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    simp only [spinVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at s0 s1 s2
    fin_cases j <;> fin_cases k <;> simp [hz, hB0, s0, s1, s2] <;>
      rw [hanti, abs_neg] <;> assumption
  have hsplit : structureFunction he i j k x =
      frameLeviCivitaCoeff he i j k x - frameLeviCivitaCoeff he j i k x := by
    unfold frameLeviCivitaCoeff
    rw [hc i j k, hc k i j, hc j k i]
    ring
  rw [hsplit]
  exact (abs_sub _ _).trans (by linarith [hΓ i j k, hΓ j i k])

omit hd h0 [FiniteDimensional ℝ E] in
/-- The base gauge fields of the two frames agree. -/
theorem frameRotationForm_turnedFrame (k : Fin 3) (x : M) :
    frameRotationForm hf (turnedFrame f θ) (f 0) k x = 0 := by
  have h := frameAngularVelocity_turnedFrame hf hθ k x
  unfold frameAngularVelocity at h
  rw [frameRotationForm, h, direction_frame_eq hf 0]
  simp [dotProduct, Fin.sum_univ_three]

/-- A configuration of the turned frame read in `f`. -/
def turnedBack (θ : M → ℝ) (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  (rotQ (turnMatrix (θ x))ᵀ (w x).1, (turnMatrix (θ x))ᵀ *ᵥ (w x).2)

omit hd h0 hf hθ [FiniteDimensional ℝ E] [TopologicalSpace M] in
/-- The reading keeps the size of a spinor and of its part normal to the field. -/
theorem normalBetaSq_turnedBack (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) :
    betaSq (turnedBack θ w x).1 = normalBetaSq ![Real.cos (θ x), 0, -Real.sin (θ x)] (w x).1 ∧
      alphaSq (turnedBack θ w x).1 = ‖(w x).1‖ ^ 2 -
        normalBetaSq ![Real.cos (θ x), 0, -Real.sin (θ x)] (w x).1 := by
  have hcs := Real.sin_sq_add_cos_sq (θ x)
  rw [sq ‖(w x).1‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  constructor <;>
    simp [turnedBack, betaSq, alphaSq, normalBetaSq, rotQ, imVec, turnMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
  · linear_combination ((w x).1.imI ^ 2 + (w x).1.imK ^ 2) * hcs
  · ring

omit hd h0 in
/-- **The equations in the flat frame**: a solution of the first field of `f` in the turned frame,
read in `f`, is a solution. -/
theorem seibergWittenAt_turnedBack [BoundarylessManifold I M]
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, f 0 x⟩ : TangentBundle I M)))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) {x : M}
    (h : seibergWittenAt he (f 0) η x (w x, fun i => frameDeriv (turnedFrame f θ) i w x) = 0) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (turnedBack θ w) ∧
      seibergWittenAt hf (f 0) η x
        (turnedBack θ w x, fun i => frameDeriv f i (turnedBack θ w) x) = 0 := by
  have hu0 : ∀ y, f 0 y ≠ 0 := fun y => (hf.linearIndependent (mem_univ y)).ne_zero 0
  have hA := (rotation_turnedFrame (θ := θ) hf).1
  have hdet := (rotation_turnedFrame (θ := θ) hf).2
  have hinv : ∀ y, frameMatrix he f y = (turnMatrix (θ y))ᵀ := fun y => by
    rw [frameMatrix_eq_transpose hf he (hA y), frameMatrix_turnedFrame hf]
  have hA' : ∀ y, frameMatrix he f y * (frameMatrix he f y)ᵀ = 1 := fun y => by
    rw [hinv, Matrix.transpose_transpose, mul_eq_one_comm]
    exact (turnMatrix_orthogonal _).1
  have hdet' : ∀ y, (frameMatrix he f y).det = 1 := fun y => by
    rw [hinv, Matrix.det_transpose]
    exact (turnMatrix_orthogonal _).2
  have hrf : ∀ n y, frameRotationForm he f (f 0) n y = 0 := fun n y => by
    rw [frameRotationForm_symm hf he hA hdet]
    simp [frameRotationForm_turnedFrame hf hθ]
  set ψ : M → ℍ[ℝ] := fun y => (w y).1
  set a : M → Fin 3 → ℝ := fun y => (w y).2
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  have ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  have hrot : (fun y => rotatedConfiguration he f (f 0) ψ a y) = turnedBack θ w :=
    funext fun y => by
      simp only [rotatedConfiguration, hinv, hrf, sub_zero]
      rfl
  have hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (turnedBack θ w) := fun y => by
    refine (contMDiffAt_rotatedConfiguration he hf hu hu0 (w := w) (hw y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact (congrFun hrot z).symm
  refine ⟨hs, ?_⟩
  have hpair : ∀ {e : Fin 3 → (x : M) → TangentSpace I x}
      {g : M → ℍ[ℝ] × (Fin 3 → ℝ)}, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) g x →
      (fun i => frameDeriv e i g x) =
        fun i => (frameDeriv e i (fun y => (g y).1) x, frameDeriv e i (fun y => (g y).2) x) :=
    fun {e g} hg => funext fun i => Prod.ext
      (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hg).symm
      (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) hg).symm
  rw [hpair (hw.mdifferentiableAt (by simp))] at h
  have hsol := seibergWittenAt_rotatedConfiguration he hf hA' hdet' hu hu0 η
    (hψ.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)) h
  rw [hpair (hs.mdifferentiableAt (by simp))]
  simp only [← hrot]
  exact hsol

end SeibergWitten.Cylinder

end
