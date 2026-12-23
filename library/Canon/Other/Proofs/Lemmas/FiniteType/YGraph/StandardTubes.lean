import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes

/-!
# The standard tubes of the Y-graph link

The tubes about affine images of the unit circle are standard tubes. With the discs of the three
ellipses they fill a compact part of the handlebody.

## Main definitions

* `Canon.YGraphModel.tubeRegion`: a thick disc about each ellipse, a thick annulus about each leaf.

## Main results

* `Canon.YGraphModel.isStandardYGraphTubes_standardTubes`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.YGraphModel

open Canon.UnknotTube (V knot)
open BorromeanTubes

/-- A compact part of space about one of the six curves: a thick disc for an ellipse, a thick
annulus for a leaf. -/
def tubeRegion (c : Bool × Fin 3) : Set V :=
  {p | (componentMap c).symm (p - componentCentre c) ∈
    {q : V | q 0 ^ 2 + q 1 ^ 2 ≤ 11 / 10 ∧ |q 2| ≤ 1 / 20 ∧
      (c.1 = true → 9 / 10 ≤ q 0 ^ 2 + q 1 ^ 2)}}

/-- The region is compact. -/
theorem isCompact_tubeRegion (c : Bool × Fin 3) : IsCompact (tubeRegion c) := by
  set D : Set V := {q : V | q 0 ^ 2 + q 1 ^ 2 ≤ 11 / 10 ∧ |q 2| ≤ 1 / 20 ∧
    (c.1 = true → 9 / 10 ≤ q 0 ^ 2 + q 1 ^ 2)}
  have hc : ∀ i, Continuous fun q : V => q i := fun i => (UnknotTube.contDiff_coord i).continuous
  have hD : IsClosed D := by
    refine (isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      ((isClosed_le (hc 2).abs continuous_const).inter ?_)
    show IsClosed {q : V | c.1 = true → 9 / 10 ≤ q 0 ^ 2 + q 1 ^ 2}
    cases c.1
    · simp
    · simpa using isClosed_le (continuous_const (y := (9 / 10 : ℝ)))
        (((hc 0).pow 2).add ((hc 1).pow 2))
  have hb : D ⊆ Metric.closedBall 0 2 := fun q ⟨h₁, h₂, _⟩ => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (q 2), abs_nonneg (q 2)]
  rw [show tubeRegion c = (fun q => componentCentre c + componentMap c q) '' D from
    Set.ext fun p => ⟨fun hp => ⟨_, hp, by simp⟩, by
      rintro ⟨q, hq, rfl⟩
      show (componentMap c).symm _ ∈ D
      rwa [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]⟩]
  exact ((isCompact_closedBall _ _).of_isClosed_subset hD hb).image (by fun_prop)

/-- The region lies in the handlebody. -/
theorem tubeRegion_subset_domain (c : Bool × Fin 3) : tubeRegion c ⊆ yGraphDomain := by
  intro p hp
  obtain ⟨b, j⟩ := c
  rintro i ⟨h₁, h₂⟩
  obtain ⟨u₁, u₂, u₃⟩ := hp
  rw [abs_le] at u₂
  cases b <;> fin_cases j <;> fin_cases i <;>
    simp [componentMap, componentCentre, ellipseMap, leafMap] at u₁ u₂ u₃ h₁ h₂ <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

/-- The standard tube lies in its region. -/
theorem range_standardTubes_subset (c : Bool × Fin 3) :
    range (standardTubes c) ⊆ tubeRegion c := fun _ hp => by
  obtain ⟨u₁, u₂, u₃, u₄⟩ := standardTubes_mem hp
  exact ⟨u₂.le, abs_le.2 ⟨by linarith, by linarith⟩, fun _ => u₁.le⟩

/-- The tubes about the six standard curves are standard. -/
theorem isStandardYGraphTubes_standardTubes : IsStandardYGraphTubes standardTubes := by
  refine ⟨fun c => ⟨?_, (range_standardTubes_subset c).trans (tubeRegion_subset_domain c)⟩,
    standardTubes_disjoint⟩
  suffices e : yGraphComponent c = {p | (componentMap c).symm (p - componentCentre c) ∈ knot} from
    e ▸ isSeifertFramedTube_affineTube (by norm_num) _ _ (det_componentMap_pos c)
  obtain ⟨b, j⟩ := c
  ext p
  cases b <;>
    · simp [yGraphComponent, componentMap, componentCentre, ellipseMap, leafMap, mem_knot_iff']
      fin_cases j <;> simp <;> grind

end Canon.YGraphModel

end
