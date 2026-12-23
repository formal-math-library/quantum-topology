/-
The Laplacians of solutions in flat tubes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FormLaplacian
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame

/-!
# The Laplacians of solutions in flat tubes

A linear tube that turns with a constant speed has a flat metric, and the field along the tube is
parallel. So the terms of lower order in the Laplacians of a solution of the Seiberg-Witten
equations vanish there.

## Main results

* `SeibergWitten.VortexPosition.laplacianRemainder_tube`: the Laplacian of the spinor.
* `SeibergWitten.VortexPosition.partRemainder_tube`: the Laplacians of its parts.
-/

open Complex Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {T : LinearTube e} {ν : ℝ}
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius)

include hν hp

/-- The structure functions of the frame. -/
theorem structureFunction_tube (i j k : Fin 3) : structureFunction he i j k (T p) =
    ![![![0, 0, 0], ![0, 0, -ν], ![0, ν, 0]], ![![0, 0, ν], ![0, 0, 0], ![0, 0, 0]],
      ![![0, -ν, 0], ![0, 0, 0], ![0, 0, 0]]] i j k := by
  rw [LinearTube.structureFunction_apply hp, (hν _).1, (hν _).2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [flow]

/-- The frame has no divergence. -/
theorem frameDivergence_tube (i : Fin 3) : frameDivergence he i (T p) = 0 := by
  simp only [frameDivergence, structureFunction_tube hν hp, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- The spin connection of the frame. -/
theorem spinCoeff_tube (i : Fin 3) :
    spinCoeff he i (T p) = ![imQ ![-ν, 0, 0], 0, 0] i := by
  simp only [spinCoeff, frameLeviCivitaCoeff, structureFunction_tube hν hp]
  fin_cases i <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The tube is flat. -/
theorem leftCurvature_tube (k : Fin 3) :
    leftCurvature (fun i j m => structureFunction he i j m (T p)) (fun i => spinCoeff he i (T p))
      (fun i j => frameDeriv e i (spinCoeff he j) (T p)) k = 0 := by
  have h (i j : Fin 3) : frameDeriv e i (spinCoeff he j) (T p) = 0 :=
    LinearTube.frameDeriv_eq_zero ((contMDiff_spinCoeff j).mdifferentiableAt (by simp))
      (fun p hp => spinCoeff_tube hν hp j) hp i
  simp only [leftCurvature, h, structureFunction_tube hν hp, spinCoeff_tube hν hp,
    Fin.sum_univ_three]
  fin_cases k <;> simp

/-- The Laplacian of functions. -/
theorem metricLaplacian_tube (h : ℝ → Y → ℝ) (t : ℝ) :
    metricLaplacian he h t (T p) = pathLaplacian e h t (T p) := by
  simp [metricLaplacian, frameDivergence_tube hν hp]

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} (hT : T.IsAdapted he u v b)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)

include hT hv in
/-- The field along the tube is parallel. -/
theorem unitDeriv_tube (i : Option (Fin 3)) : unitDeriv he i (fun y => imQ (v y)) (T p) = 0 := by
  cases i with
  | none => rfl
  | some i =>
    have h := LinearTube.frameDeriv_eq_zero (f := fun y => imQ (v y))
      ((imQCLM.contMDiff.comp hv).mdifferentiableAt (by simp))
      (fun p hp => congrArg imQ (hT.field_eq p hp)) hp i
    rw [unitDeriv, h, leftForm, spinCoeff_tube hν hp, hT.field_eq p hp]
    fin_cases i <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

include hT in
/-- **The Laplacian of the spinor** of a solution has no terms of lower order. -/
theorem laplacianRemainder_tube (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) :
    laplacianRemainder he u b a f t (T p) = 0 := by
  have h1 (k j : Fin 3) : unitDeriv he (some k) (fun _ => imQ (Pi.single j 1)) (T p) =
      (1 / 2 : ℝ) • (![imQ ![-ν, 0, 0], 0, 0] k * imQ (Pi.single j 1) -
        imQ (Pi.single j 1) * ![imQ ![-ν, 0, 0], 0, 0] k) := by
    rw [unitDeriv, frameDeriv_fun_const, leftForm, spinCoeff_tube hν hp, zero_add, smul_sub,
      smul_mul_assoc, mul_smul_comm]
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [laplacianRemainder, hT.perturbation_eq p hp]
  simp only [leftCurvature_tube hν hp]
  simp only [h1, structureFunction_tube hν hp]
  generalize (fun j => covariantPath he u a (some j) f t (T p)) = W
  simp only [Fin.sum_univ_three, e11, e12, e21, e22, zero_add]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

include hT hv in
/-- **The Laplacians of the parts of the spinor** of a solution have no terms of lower order. -/
theorem partRemainder_tube (s : ℝ) (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) :
    partRemainder he u v b s a f t (T p) = 0 := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have h1 (i : Option (Fin 3)) :
      unitDeriv he i (unitDeriv he i fun y => imQ (v y)) (T p) = 0 := by
    cases i with
    | none => rfl
    | some i =>
      have h := LinearTube.frameDeriv_eq_zero
        ((contMDiff_unitDeriv (he := he) (some i) hV).mdifferentiableAt (by simp))
        (fun p hp => unitDeriv_tube hν hp hT hv (some i)) hp i
      rw [unitDeriv, h, unitDeriv_tube hν hp hT hv, mul_zero, zero_mul, sub_zero, add_zero]
  simp [partRemainder, laplacianRemainder_tube hν hp hT, h1, unitDeriv_tube hν hp hT hv]

end SeibergWitten.VortexPosition
