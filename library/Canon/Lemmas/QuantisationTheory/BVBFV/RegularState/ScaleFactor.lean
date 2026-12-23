/-
Relative scales of clusters on the compactified configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Coords
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra

/-!
# Relative scales of clusters

The quotient of the scale of a cluster by that of a larger one, or by the unit, is a smooth function
on the space of the compactified configurations.  It does not change when other points are
forgotten.

## Main definitions

* `QuantisationTheory.BVBFV.scaleRatio`: the relative scale.
* `QuantisationTheory.BVBFV.ratioAt`: its values on configurations.
* `QuantisationTheory.BVBFV.ratioDeriv`: its differential on configurations.

## Main results

* `QuantisationTheory.BVBFV.scaleRatio_blowupMap`: the quotient of the scales.
* `QuantisationTheory.BVBFV.scaleRatio_forgetPoints`: forgetting points.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m l D : ℕ}

/-- The scale of the cluster `S` relative to that of `o`, or to the unit if there is no `o`, on the
space of the compactified configurations. -/
def scaleRatio (o : Option (Finset (Fin m))) (S : Finset (Fin m)) (z : BlowupSpace D m) : ℝ :=
  clusterPairing (o.elim z.1 z.2) (z.2 S) S

/-- The scale of `o`, or the unit. -/
def unitScale (o : Option (Finset (Fin m))) (x : Fin m → EuclideanSpace ℝ (Fin D)) : ℝ :=
  o.elim 1 (clusterScale x)

/-- Relative scales are smooth. -/
theorem contDiff_scaleRatio (o : Option (Finset (Fin m))) (S : Finset (Fin m)) :
    ContDiff ℝ ∞ (scaleRatio (D := D) o S) := by
  rcases o with _ | T
  · exact contDiff_clusterPairing contDiff_fst (by fun_prop) S
  · exact contDiff_clusterPairing (show ContDiff ℝ ∞ fun z : BlowupSpace D m => z.2 T by fun_prop)
      (by fun_prop) S

theorem unitScale_pos {o : Option (Finset (Fin m))} (ho : ∀ T ∈ o, 1 < T.card)
    {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) : 0 < unitScale o x := by
  rcases o with _ | T
  · exact one_pos
  · exact clusterScale_pos (ho T rfl) hx

/-- **On configurations it is the quotient of the scales.** -/
theorem scaleRatio_blowupMap {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hS : 1 < S.card)
    (ho : ∀ T ∈ o, S ⊆ T) {x : Fin m → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    scaleRatio o S (blowupMap x) = clusterScale x S / unitScale o x := by
  rcases o with _ | T
  · exact (clusterPairing_blowupMap hx hS).trans (div_one _).symm
  · have hne := (clusterScale_pos hS hx).ne'
    have hST : S ⊆ T := ho T rfl
    have hcent : ∀ i, centredPositions ((blowupMap x).2 T) S i =
        (clusterScale x T)⁻¹ • centredPositions x S i := fun i =>
      centredPositions_smul_of_subset _ _ (Finset.card_pos.1 (by omega)) hST i
    have hsq : ∑ i, ‖centredPositions x S i‖ ^ 2 = clusterScale x S ^ 2 := by
      simp [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    show clusterPairing ((blowupMap x).2 T) ((blowupMap x).2 S) S =
      clusterScale x S / clusterScale x T
    simp only [clusterPairing, hcent]
    simp only [blowupMap, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      ← Finset.mul_sum, real_inner_self_eq_norm_sq, hsq]
    field_simp

/-- Pairings of clusters do not see the other points. -/
theorem clusterPairing_comp {φ : Fin m → Fin l} (hφ : Injective φ)
    (x v : Fin l → EuclideanSpace ℝ (Fin D)) (S : Finset (Fin m)) :
    clusterPairing (x ∘ φ) (v ∘ φ) S = clusterPairing x v (S.image φ) := by
  rw [clusterPairing, clusterPairing]
  have h : S.map ⟨φ, hφ⟩ = S.image φ := Finset.map_eq_image _ _
  refine Finset.sum_bij_ne_zero (fun i _ _ => φ i) (fun i _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ hab => hφ hab) (fun j _ hj => ?_) fun i _ _ => ?_
  · by_cases hm : j ∈ S.image φ
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      refine ⟨i, Finset.mem_univ _, ?_, rfl⟩
      rwa [centredPositions_comp hφ, h]
    · exact absurd (by simp [centredPositions, hm]) hj
  · rw [centredPositions_comp hφ, h]
    rfl

/-- **Forgetting points keeps relative scales.** -/
theorem scaleRatio_forgetPoints {φ : Fin m → Fin l} (hφ : Injective φ)
    (o : Option (Finset (Fin m))) (S : Finset (Fin m)) (z : BlowupSpace D l) :
    scaleRatio o S (forgetPoints φ z) =
      scaleRatio (o.map (Finset.image φ)) (S.image φ) z := by
  rcases o with _ | T
  · exact clusterPairing_comp hφ z.1 (z.2 (S.image φ)) S
  · exact clusterPairing_comp hφ (z.2 (T.image φ)) (z.2 (S.image φ)) S

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The relative scale of a configuration in the embedding `ε`. -/
def ratioAt (ε : N → EuclideanSpace ℝ (Fin D)) (o : Option (Finset (Fin m))) (S : Finset (Fin m))
    (y : Fin m → N) : ℝ :=
  scaleRatio o S (blowupMap (ε ∘ y))

/-- The differential of the relative scale on configurations. -/
def ratioDeriv (ε : N → EuclideanSpace ℝ (Fin D)) (o : Option (Finset (Fin m)))
    (S : Finset (Fin m)) (y : Fin m → N) : (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  (fderiv ℝ (scaleRatio o S) (blowupMap (ε ∘ y))).comp (blowupTangent ε y)

end QuantisationTheory.BVBFV

end
