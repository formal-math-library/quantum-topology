/-
The numbers of solutions modulo two on a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylinderData
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Level

/-!
# The numbers of solutions modulo two on a cylinder

On the cylinder over a closed three-orbifold there is the equation which is the same at all times.
Its solutions are constant, so their numbers modulo two are the unit matrix.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.parity_family`: **the numbers of solutions**.
* `FurtherProofs.Orbifold.SliceDatum.family_mem_continuationData`: unique continuation.
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (headForm timeSlice)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]

open Classical in
/-- **The numbers of solutions modulo two** of the equation which is the same at all times are the
unit matrix. -/
theorem parity_family {N : SliceDatum J} [Subsingleton Λ] [Subsingleton Φ]
    {C : Λ → (ℝ × N.Slice → FormSpace) → Φ} (hN : N.term.IsRegular) (s t : N.CriticalClass) :
    ((N.family Λ).problem C).parity {z | z.2 ∈ N.cylinder.withLimits (limits s t)} =
      (1 : Matrix N.CriticalClass N.CriticalClass (ZMod 2)) s t := by
  rcases eq_or_ne s t with rfl | h
  · obtain ⟨b, rfl⟩ := Quotient.mk_surjective s
    rw [Matrix.one_apply_eq]
    exact (congrArg Int.cast (count_eq b (fun v => hN b.1 b.2 v) 0 fun _ _ _ _ _ _ => rfl)).trans
      Int.cast_one
  · rw [Matrix.one_apply_ne h]
    exact (congrArg Int.cast (count_eq_zero h _)).trans Int.cast_zero

/-- The equation which is the same at all times has unique continuation from the ends. -/
theorem family_mem_continuationData (N : SliceDatum J) (l : Λ) :
    ((N.family Λ).metric l, (N.family Λ).term l) ∈ N.cylinder.continuationData 1 := by
  have h1 (A : ℝ × N.Slice → FormSpace) (x : ℝ × N.Slice) :
      (N.family Λ).term l A x = headForm 3 ℍ[ℝ] (N.term.toFun (timeSlice A x.1) x.2) :=
    (congrFun (congrFun (N.perturbation.family_term l) A) x).trans (one_smul ℝ _)
  refine QuaternionBundle.Ends.mem_continuationData_of_dependsOn (.inr 0) (fun k => ?_) le_rfl
    one_pos (fun _ _ => rfl) fun A B x _ _ hAB => ?_
  · rcases k with k | k
    exacts [⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩,
      ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩]
  · have h2 : timeSlice A x.1 = timeSlice B x.1 :=
      funext fun y => congrArg (fun v : FormSpace => WithLp.toLp 2 fun i => v (Fin.succ i))
        (hAB (x.1, y) rfl)
    rw [h1, h1, h2]

end FurtherProofs.Orbifold.SliceDatum
