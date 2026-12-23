/-
A region which is flat up to a rotation has parallel direction.
-/
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat

/-!
# Parallel direction over a region flat up to rotation

Over a region flat up to rotation the turned frame has no spin connection, so the connection
vectors of the frame are the angular velocities of the turn: along the axis, minus the derivative
of the angle of the direction.  Hence the direction is parallel and orthogonal to them and, in the
plane, spans no area.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.spinVector_eq`: the connection vectors.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.isParallelRegion`: the direction is parallel.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.areaComponent_direction`: no area.
-/

open scoped Manifold ContDiff Topology Matrix
open Set TopologicalSpace Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder.IsRotatedFlatRegion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {x : M} (h : IsRotatedFlatRegion he u U)
include h

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The components of the direction are differentiable, and so is the direction. -/
theorem mdifferentiableAt_direction (hx : x ∈ U) :
    MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
  (h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The derivatives of the direction are horizontal and orthogonal to it. -/
theorem frameDeriv_direction_apply (hx : x ∈ U) (k : Fin 3) :
    frameDeriv e k (direction he u) x 2 = 0 ∧
      direction he u x 0 * frameDeriv e k (direction he u) x 0 +
        direction he u x 1 * frameDeriv e k (direction he u) x 1 = 0 := by
  have hd := h.mdifferentiableAt_direction hx
  set P : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun m => ContinuousLinearMap.proj m
  have hP : ∀ m, frameDeriv e k (fun y => direction he u y m) x =
      frameDeriv e k (direction he u) x m := fun m => frameDeriv_clm_apply e k (P m) hd
  have hPd : ∀ m, MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y m) x := fun m =>
    ((P m).contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp x hd
  refine ⟨?_, ?_⟩
  · rw [← hP 2]
    unfold frameDeriv
    rw [(show (fun y => direction he u y 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) from
      eventually_of_mem (h.isOpen.mem_nhds hx) h.direction_two).mfderiv_eq, mfderiv_const]
    rfl
  · have h1 : frameDeriv e k (fun y => direction he u y 0 * direction he u y 0 +
        direction he u y 1 * direction he u y 1) x = 0 := by
      unfold frameDeriv
      rw [(show (fun y => direction he u y 0 * direction he u y 0 +
          direction he u y 1 * direction he u y 1) =ᶠ[𝓝 x] fun _ => (1 : ℝ) from
        eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => by
          have := h.sum_direction_sq y hy
          simp only [Fin.sum_univ_three, h.direction_two y hy] at this
          linarith).mfderiv_eq, mfderiv_const]
      rfl
    rw [frameDeriv_fun_add e k (f := fun y => direction he u y 0 * direction he u y 0)
        (g := fun y => direction he u y 1 * direction he u y 1) ((hPd 0).mul (hPd 0))
        ((hPd 1).mul (hPd 1)),
      frameDeriv_fun_mul e k (hPd 0) (hPd 0), frameDeriv_fun_mul e k (hPd 1) (hPd 1), hP, hP] at h1
    linarith

/-- **The connection vectors** are those of the turn about the last field. -/
theorem spinVector_eq (hx : x ∈ U) (k : Fin 3) :
    spinVector he k x = ![0, 0, direction he u x 1 * frameDeriv e k (direction he u) x 0 -
      direction he u x 0 * frameDeriv e k (direction he u) x 1] := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set y : h.opens := ⟨x, hx⟩
  have : Nonempty h.opens := ⟨y⟩
  obtain ⟨j, hj, hsrc, hid⟩ := exists_identification_opensFrame (S := h.opens) e
  have hy : y ∈ j.source := hsrc ▸ mem_univ y
  have hjy : j y = x := by rw [hj]
  set he₁ := isLocalFrameOn_opensFrame he h.opens
  set e₂ := opensFlatFrame h.opens he u
  have hΓ : ∀ i, spinCoeff he₁ i y = spinCoeff he i x := fun i => by
    simp only [spinCoeff, frameLeviCivitaCoeff, hid.structureFunction_eq (he := he) hy, hjy]
    rfl
  have hflat : ∀ i, spinCoeff h.isLocalFrameOn_opensFlatFrame i y = 0 := fun i => by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, h.structureFunction_opensFlatFrame]
  have hA : ∀ z, frameMatrix he₁ e₂ z * (frameMatrix he₁ e₂ z)ᵀ = 1 :=
    h.rotation_opensFlatFrame.1
  have hdet : ∀ z, (frameMatrix he₁ e₂ z).det = 1 := h.rotation_opensFlatFrame.2
  have hq : ∀ m, spinCoeff he m x - imQ (frameAngularVelocity he₁ e₂ m y) = 0 := fun m => by
    rw [← rotQ_eq_zero_iff (hA y)]
    have hcol := sum_mul_col_of_orthogonal (hA y) m
    calc rotQ (frameMatrix he₁ e₂ y) (spinCoeff he m x - imQ (frameAngularVelocity he₁ e₂ m y))
        = ∑ l, (∑ i, frameMatrix he₁ e₂ y i m * frameMatrix he₁ e₂ y i l) •
            rotQ (frameMatrix he₁ e₂ y)
              (spinCoeff he₁ l y - imQ (frameAngularVelocity he₁ e₂ l y)) := by
          simp [hcol, Matrix.one_apply, hΓ]
      _ = ∑ i, frameMatrix he₁ e₂ y i m • spinCoeff h.isLocalFrameOn_opensFlatFrame i y := by
          simp only [spinCoeff_of_rotation he₁ h.isLocalFrameOn_opensFlatFrame hA hdet,
            Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = 0 := by simp [hflat]
  have hW : spinVector he k x = frameAngularVelocity he₁ e₂ k y := by
    have h1 : imQ (spinVector he k x) = imQ (frameAngularVelocity he₁ e₂ k y) :=
      sub_eq_zero.1 (hq k)
    exact funext fun m => by
      fin_cases m
      exacts [congrArg QuaternionAlgebra.imI h1, congrArg QuaternionAlgebra.imJ h1,
        congrArg QuaternionAlgebra.imK h1]
  have hrow : ∀ m, frameDeriv (opensFrame h.opens e) k (fun z => frameMatrix he₁ e₂ z m) y =
      ![![frameDeriv e k (direction he u) x 0, frameDeriv e k (direction he u) x 1, 0],
        ![-frameDeriv e k (direction he u) x 1, frameDeriv e k (direction he u) x 0, 0],
        ![0, 0, 0]] m := fun m => by
    set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun n => ![![n 0, n 1, 0], ![-n 1, n 0, 0], ![0, 0, 0]] m
        map_add' := fun a b => by fin_cases m <;> ext i <;> fin_cases i <;> simp [neg_add_rev, add_comm]
        map_smul' := fun a b => by fin_cases m <;> ext i <;> fin_cases i <;> simp }
    have hfun : (fun z : h.opens => frameMatrix he₁ e₂ z m) =
        (fun z => L (direction he u z) + (axisTurn (0 : Fin 3 → ℝ)) m) ∘ j := funext fun z => by
      rw [h.frameMatrix_opensFlatFrame, hj]
      fin_cases m <;> ext i <;> fin_cases i <;>
        simp [axisTurn, L, Matrix.vecHead, Matrix.vecTail]
    have hd := h.mdifferentiableAt_direction hx
    have hLd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun z => L (direction he u z)) x :=
      (L.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp x hd
    rw [hfun, hid.frameDeriv_comp hy k (by rw [hjy]; exact hLd.add mdifferentiableAt_const), hjy,
      frameDeriv_fun_add e k hLd mdifferentiableAt_const, frameDeriv_fun_const, add_zero,
      frameDeriv_clm_apply e k L hd]
    rfl
  have hM : ∀ z, frameMatrix he₁ e₂ z = axisTurn (direction he u z) := h.frameMatrix_opensFlatFrame
  rw [hW]
  simp only [frameAngularVelocity, angularVelocity, Fin.sum_univ_three]
  rw [hrow, hrow, hrow, hM]
  ext m
  fin_cases m <;> simp [axisTurn, cross_apply, y]
  ring

/-- **The direction is parallel.** -/
theorem isParallelRegion : IsParallelRegion he u U where
  isOpen := h.isOpen
  contMDiffOn_direction := h.contMDiffOn_direction
  isParallelAt x hx := by
    have hs := h.sum_direction_sq x hx
    simp only [Fin.sum_univ_three, h.direction_two x hx] at hs
    refine ⟨?_, h.mdifferentiableAt_direction hx, fun k => ?_, fun k => ?_⟩
    · simp [dotProduct, Fin.sum_univ_three, h.direction_two x hx]
      linarith
    · obtain ⟨h2, h0⟩ := h.frameDeriv_direction_apply hx k
      rw [h.spinVector_eq hx k]
      ext m
      fin_cases m <;> simp [cross_apply, h.direction_two x hx, h2]
      · linear_combination direction he u x 0 * h0 -
          frameDeriv e k (direction he u) x 0 * hs
      · linear_combination direction he u x 1 * h0 -
          frameDeriv e k (direction he u) x 1 * hs
    · simp [h.spinVector_eq hx k, dotProduct, Fin.sum_univ_three, h.direction_two x hx]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The direction spans no area. -/
theorem areaComponent_direction (hx : x ∈ U) (i l : Fin 3) :
    areaComponent e (direction he u) i l x = 0 := by
  simp [areaComponent, cross_apply, dotProduct, Fin.sum_univ_three, h.direction_two x hx,
    (h.frameDeriv_direction_apply hx i).1, (h.frameDeriv_direction_apply hx l).1]

end SeibergWitten.Cylinder.IsRotatedFlatRegion
