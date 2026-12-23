/-
The image germ of an angular form at radius zero, as a flat kernel of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatShear
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.FlatKernel

/-!
# The germ of the image charge at radius zero

The mean of the angular pull-back with its transpose is at radius zero the universal edge of the
immersion in both directions, and the image charge subtracts its reflection in the seam.  The
result is a homogeneous form blind to radial velocities, and on motions equal to zero it is even
under the reflection of the directions along the seam.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.symmetricPolar`: the mean at radius zero.
* `QuantisationTheory.BVBFV.CrossPropagator.germFlat`: the image germ at radius zero.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.isFlatKernel_germFlat`
* `QuantisationTheory.BVBFV.CrossPropagator.germFlat_neg_mirror`

This file contains lemmas and auxiliary definitions only.
-/

open Function AngularForm
open scoped ContDiff
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- The universal edge of `A`, on motions and velocities of the source. -/
def universalPolar (g : Coord N → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N) (θ : Coord (n + 1)) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  (universalEdge g A (A θ)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ (Coord N →L[ℝ] Coord (n + 1))).prodMap A)

/-- The edge read in both directions, the first direction with the sign `s`. -/
def symmetricPolar (g : Coord N → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N) (s : ℝ)
    (θ : Coord (n + 1)) : ((Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  (universalPolar g A (-θ)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ (Coord N →L[ℝ] Coord (n + 1))).prodMap
        (-ContinuousLinearMap.id ℝ (Coord (n + 1)))) +
    s • universalPolar g A θ

/-- **The germ of the image charge at radius zero.** -/
def germFlat (g : Coord N → ℝ) (A : Coord (n + 1) →L[ℝ] Coord N) (s : ℝ) (θ : Coord (n + 1)) :
    ((Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  symmetricPolar g A s θ - (symmetricPolar g A s (mirror θ)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ (Coord N →L[ℝ] Coord (n + 1))).prodMap mirror)

variable {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N} {s : ℝ}

/-- The value of the edge read in both directions. -/
theorem symmetricPolar_apply (θ : Coord (n + 1))
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    symmetricPolar g A s θ ξ = universalEdge g A (-A θ) (fun i => ((ξ i).1, -A (ξ i).2)) +
      s * universalEdge g A (A θ) (fun i => ((ξ i).1, A (ξ i).2)) := by
  simp only [symmetricPolar, universalPolar, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    map_neg, smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg _ (funext fun i => ?_)) rfl
  exact Prod.ext rfl (map_neg A _)

/-- The value of the germ. -/
theorem germFlat_apply (θ : Coord (n + 1))
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    germFlat g A s θ ξ = symmetricPolar g A s θ ξ -
      symmetricPolar g A s (mirror θ) (fun i => ((ξ i).1, mirror (ξ i).2)) :=
  rfl

/-- The mirror is an involution. -/
theorem mirror_mirror (v : Coord (n + 1)) : mirror (mirror v) = v := by
  ext i
  induction i using Fin.cases <;> simp

section Homogeneous

variable (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) (hA : A ∈ immersive)
include hg hε hA

omit hg hε in
/-- A nonzero tangent vector is not normal. -/
theorem rangeProj_map_ne_zero {θ : Coord (n + 1)} (hθ : θ ≠ 0) : rangeProj A (A θ) ≠ 0 := by
  rw [rangeProj_apply_self hA]
  exact (map_ne_zero_iff A (injective_of_mem_immersive hA)).2 hθ

/-- The universal form is blind to radial velocities. -/
theorem universalEdge_radial {u : Coord N} (hu : rangeProj A u ≠ 0)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord N) (c : Fin n → ℝ) :
    universalEdge g A u (fun i => ((ξ i).1, (ξ i).2 + c i • u)) = universalEdge g A u ξ := by
  rw [universalEdge_apply hg hε hA hu, universalEdge_apply hg hε hA hu]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
  set T := universalThom g A (ρ • u)
  set x : (Coord N →L[ℝ] Coord (n + 1)) × Coord N := (0, u)
  set y := fun i => ((ξ i).1, ρ • (ξ i).2)
  have h : (fun i => ((ξ i).1, ρ • ((ξ i).2 + c i • u))) = fun i => y i + (ρ * c i) • x :=
    funext fun i => by simp [x, y, smul_add, smul_smul]
  show T (Fin.cons x fun i => ((ξ i).1, ρ • ((ξ i).2 + c i • u))) = T (Fin.cons x y)
  rw [h]
  show T.curryLeft x (fun i => y i + (ρ * c i) • x) = T.curryLeft x y
  rw [map_add_smul_const, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  exact T.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := i.succ)
    (by simp [update_self]) (Fin.succ_ne_zero i).symm

/-- The edge read in both directions is homogeneous and blind to radial velocities. -/
theorem symmetricPolar_smul_radial {θ : Coord (n + 1)} (hθ : θ ≠ 0)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) :
    (∀ c : ℝ, 0 < c → symmetricPolar g A s (c • θ) (fun i => ((ξ i).1, c • (ξ i).2)) =
        symmetricPolar g A s θ ξ) ∧
      ∀ c : Fin n → ℝ, symmetricPolar g A s θ (fun i => ((ξ i).1, (ξ i).2 + c i • θ)) =
        symmetricPolar g A s θ ξ := by
  have hu := rangeProj_map_ne_zero hA hθ
  have hu' : rangeProj A (-A θ) ≠ 0 := by simpa using hu
  refine ⟨fun c hc => ?_, fun c => ?_⟩ <;> rw [symmetricPolar_apply, symmetricPolar_apply]
  · simp only [map_smul, ← smul_neg]
    rw [universalEdge_smul hg hε hA hu' hc fun i => ((ξ i).1, -A (ξ i).2),
      universalEdge_smul hg hε hA hu hc fun i => ((ξ i).1, A (ξ i).2)]
  · simp only [map_add, map_smul, neg_add, ← smul_neg]
    rw [universalEdge_radial hg hε hA hu' (fun i => ((ξ i).1, -A (ξ i).2)) c,
      universalEdge_radial hg hε hA hu (fun i => ((ξ i).1, A (ξ i).2)) c]

/-- **The germ is a flat kernel.** -/
theorem isFlatKernel_germFlat : IsFlatKernel (germFlat g A s) := by
  have hne : ∀ θ : Coord (n + 1), 0 < θ 0 → θ ≠ 0 ∧ mirror θ ≠ 0 := fun θ hθ =>
    ⟨fun h => by simp [h] at hθ, fun h => by
      have := congrArg (fun x : Coord (n + 1) => x 0) h
      simp at this
      linarith⟩
  refine ⟨fun c θ hc hθ ξ => ?_, fun θ hθ ξ c => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := hne θ hθ <;>
    simp only [germFlat_apply, map_smul, map_add]
  · rw [(symmetricPolar_smul_radial hg hε hA h1 ξ).1 c hc,
      (symmetricPolar_smul_radial hg hε hA h2 fun i => ((ξ i).1, mirror (ξ i).2)).1 c hc]
  · rw [(symmetricPolar_smul_radial hg hε hA h1 ξ).2 c,
      (symmetricPolar_smul_radial hg hε hA h2 fun i => ((ξ i).1, mirror (ξ i).2)).2 c]

end Homogeneous

/-- **On motions equal to zero the germ is even** under the reflection of the seam directions,
for the sign `(-1) ^ (n + 1)`. -/
theorem germFlat_neg_mirror (θ : Coord (n + 1)) (w : Fin n → Coord (n + 1)) :
    germFlat g A ((-1) ^ (n + 1)) (-mirror θ) (fun i => (0, mirror (w i))) =
      germFlat g A ((-1) ^ (n + 1)) θ fun i => (0, w i) := by
  -- one direction read backwards is the other with the sign of the degree
  have hflip : ∀ (u : Coord N) (η : Fin n → Coord N),
      universalEdge g A u (fun i => (0, -η i)) =
        (-1) ^ n * universalEdge g A u fun i => (0, η i) := fun u η => by
    have h := (universalEdge g A u).toMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ))
      fun i => ((0 : Coord N →L[ℝ] Coord (n + 1)), η i)
    simpa using h
  have hodd : ∀ (v : Coord (n + 1)) (η : Fin n → Coord (n + 1)),
      symmetricPolar g A ((-1) ^ (n + 1)) (-v) (fun i => (0, η i)) =
        -symmetricPolar g A ((-1) ^ (n + 1)) v fun i => (0, η i) := fun v η => by
    rw [symmetricPolar_apply, symmetricPolar_apply, map_neg, neg_neg,
      hflip (A v) fun i => A (η i), hflip (-A v) fun i => A (η i), pow_succ]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> ring
  rw [germFlat_apply, germFlat_apply]
  simp only [map_neg, mirror_mirror]
  rw [hodd (mirror θ) fun i => mirror (w i), hodd θ w]
  ring

end QuantisationTheory.BVBFV.CrossPropagator

end
