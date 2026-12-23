/-
The bounds of a datum on which the estimates of its monopoles depend.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.SliceOscillation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.EndCoordinates
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Level
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.EndBounds

/-!
# Controlled data

The estimates of the monopoles of a datum of given strength depend on the datum only through
slice nets of the periods of its ends and through one bound of the following: the injectivity
and the determinants of the coordinates of the ends, the derivatives of the direction of the field
of the ends, and on the compact part the remainder of the Weitzenböck formula, the form of the
class, the perturbation and the volume.  Every datum is controlled by some bound, and a family of
data with one bound has one set of estimates.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.PreData.IsControlled`: the bounds.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_isControlled`: every datum has them.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- The bounds of a datum of strength `r` on which the estimates of its monopoles depend. -/
structure IsControlled (d : P.PreData b) (r : ℝ)
    (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (B : ℝ) : Prop where
  /-- The strength. -/
  strength_eq : d.strength = r
  /-- The periods of each end belong to its family. -/
  endPeriods_mem : ∀ i, d.endPeriods i ∈ 𝓛 i
  /-- Two points of the coordinates of an end with one image are equal or at least `1 / B`
  apart. -/
  eq_of_endChart_eq : ∀ i (y z : Fin 3 → ℝ), d.endChart i y = d.endChart i z →
    |(z - y) 0| * B ≤ 1 → |(z - y) 1| * B ≤ 1 → z = y
  /-- The coordinates of the ends do not stretch volumes more. -/
  abs_det_le : ∀ i,
    |((d.endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det| ≤ B
  /-- The derivatives of the direction of the field of the ends. -/
  norm_frameDeriv_direction_le : ∀ x k,
    ‖frameDeriv d.frame k (direction d.isFrame d.endField) x‖ ≤ B
  /-- The remainder of the Weitzenböck formula on the compact part. -/
  norm_spinorRemainder_le : ∀ x, d.exhaustion x ≤ 0 → ∀ k,
    ‖spinorRemainder d.isFrame d.endField k x‖ ≤ B
  /-- The form of the class on the compact part. -/
  abs_classForm_le : ∀ x, d.exhaustion x ≤ 0 → ∀ k, |d.classForm x k| ≤ B
  /-- The perturbation on the compact part. -/
  abs_form_le : ∀ x, d.exhaustion x ≤ 0 → ∀ k : Fin 3,
    |d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ B
  /-- The volume up to the exhaustion one. -/
  volume_le : (frameVolume d.frame).real {x | d.exhaustion x ≤ 1} ≤ B

variable {d : P.PreData b} {r B : ℝ} {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))}

theorem IsControlled.nonneg (h : d.IsControlled r 𝓛 B) : 0 ≤ B :=
  measureReal_nonneg.trans h.volume_le

theorem IsControlled.strength_pos (h : d.IsControlled r 𝓛 B) : 0 < r :=
  h.strength_eq ▸ d.strength_pos

/-- The injectivity on an end, in terms of a natural number. -/
theorem IsControlled.eq_of_endChart_eq_nat (h : d.IsControlled r 𝓛 B) (i : Fin P.numEnds)
    {y z : Fin 3 → ℝ} (hyz : d.endChart i y = d.endChart i z)
    (h0 : |(z - y) 0| * (⌈B⌉₊ : ℕ) ≤ 1) (h1 : |(z - y) 1| * (⌈B⌉₊ : ℕ) ≤ 1) : z = y :=
  h.eq_of_endChart_eq i y z hyz
    ((mul_le_mul_of_nonneg_left (Nat.le_ceil B) (abs_nonneg _)).trans h0)
    ((mul_le_mul_of_nonneg_left (Nat.le_ceil B) (abs_nonneg _)).trans h1)

variable (d)

/-- A continuous function is bounded on the compact part. -/
theorem exists_abs_le_of_continuous {g : P.carrier → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, d.exhaustion x ≤ 0 → |g x| ≤ B := by
  obtain ⟨B, hB⟩ := ((d.isCompact_le 0).image hg.abs).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-- **Every datum is controlled.** -/
theorem exists_isControlled : ∃ (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (B : ℝ),
    (∀ i, HasSliceNets (𝓛 i)) ∧ d.IsControlled d.strength 𝓛 B := by
  have hdir := contMDiff_direction d.isFrame d.endField d.isEndField.contMDiff d.isEndField.ne_zero
  choose N hN using d.exists_nat_endChart
  obtain ⟨D, hD⟩ := d.exists_bound_direction_frameDeriv
  choose K hK0 hK using fun k => d.exists_abs_le_of_continuous
    (Continuous.norm (f := spinorRemainder d.isFrame d.endField k)
      (continuous_spinorRemainder hdir k :))
  choose T hT0 hT using fun k => d.exists_abs_le_of_continuous
    ((continuous_apply k).comp d.contMDiff_classForm.continuous)
  choose F hF0 hF using fun k => d.exists_abs_le_of_continuous
    (IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form d.endField)
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (k + 1))
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (k + 2))).continuous
  set δ : Fin P.numEnds → ℝ := fun i =>
    |((d.endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det|
  set V := (frameVolume d.frame).real {x | d.exhaustion x ≤ 1}
  have hle : ∀ {ι : Type} [Fintype ι] (g : ι → ℝ), (∀ i, 0 ≤ g i) → ∀ i, g i ≤ ∑ i, g i :=
    fun g hg i => Finset.single_le_sum (fun m _ => hg m) (Finset.mem_univ i)
  have h1 : 0 ≤ ∑ i, (N i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ i, δ i := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h3 : 0 ≤ |D| := abs_nonneg D
  have h4 : 0 ≤ ∑ k, K k := Finset.sum_nonneg fun k _ => hK0 k
  have h5 : 0 ≤ ∑ k, T k := Finset.sum_nonneg fun k _ => hT0 k
  have h6 : 0 ≤ ∑ k, F k := Finset.sum_nonneg fun k _ => hF0 k
  have h7 : 0 ≤ V := measureReal_nonneg
  refine ⟨fun i => {d.endPeriods i},
    (∑ i, (N i : ℝ)) + (∑ i, δ i) + |D| + (∑ k, K k) + (∑ k, T k) + (∑ k, F k) + V, fun i => ?_,
    rfl, fun i => rfl, fun i y z hyz hy0 hy1 => ?_, fun i => ?_, fun x k => ?_, fun x hx k => ?_,
    fun x hx k => ?_, fun x hx k => ?_, by linarith⟩
  · obtain ⟨R, hR⟩ := d.exists_box_endPeriods i
    exact .singleton (fun l => d.endPeriods_two i) hR (d.dense_endPeriods i)
  · have := hle (fun i => (N i : ℝ)) (fun i => Nat.cast_nonneg _) i
    exact hN i y z hyz ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hy0)
      ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans hy1)
  · have := hle δ (fun i => abs_nonneg _) i
    linarith
  · linarith [hD x k, le_abs_self D]
  · have := hle K hK0 k
    linarith [(le_abs_self _).trans (hK k x hx)]
  · have := hle T hT0 k
    linarith [show |d.classForm x k| ≤ T k from hT k x hx]
  · have := hle F hF0 k
    linarith [hF k x hx]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
