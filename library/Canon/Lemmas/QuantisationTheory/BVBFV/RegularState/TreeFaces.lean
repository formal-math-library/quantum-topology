/-
Faces in the coordinates adapted to a tree of clusters.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.FillFree
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Orthant

/-!
# Faces in tree coordinates

The face of a node is where its relative scale vanishes.  Projected there, the points of the node
move to its leader and the others keep their positions.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterTree.collapse`: the point at which a point sits on the face.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.position_toFace`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Function
open scoped ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterTree

variable {n m : ℕ} (T : ClusterTree n m)

/-- The relative scale of a node as a functional of the coordinates. -/
def scaleFunctional (S : T.Node) : PowerVector n m →L[ℝ] ℝ :=
  (EuclideanSpace.proj (T.axisComp S)).comp (ContinuousLinearMap.proj (T.axisPoint S))

/-- The coordinate vector of the relative scale of a node. -/
def axisVector (S : T.Node) : PowerVector n m :=
  Pi.single (T.axisPoint S) (EuclideanSpace.single (T.axisComp S) 1)

/-- The projection to the face of a node. -/
def toFace (S : T.Node) : PowerVector n m →L[ℝ] PowerVector n m :=
  faceProjection (T.scaleFunctional S) (T.axisVector S)

theorem toFace_apply (S : T.Node) (q : PowerVector n m) (i : Fin m) :
    T.toFace S q i = if i = T.axisPoint S then
      q i - T.relScale q S • EuclideanSpace.single (T.axisComp S) 1 else q i := by
  have h : T.toFace S q = q - T.relScale q S • T.axisVector S := rfl
  rw [h]
  by_cases hi : i = T.axisPoint S
  · subst hi
    simp [axisVector]
  · simp [axisVector, hi]

/-- On the face the relative scale of the node vanishes and the others are kept. -/
theorem relScale_toFace (S U : T.Node) (q : PowerVector n m) :
    T.relScale (T.toFace S q) U = if U = S then 0 else T.relScale q U := by
  rw [relScale, T.toFace_apply]
  by_cases h : U = S
  · subst h
    simp [relScale]
  · rw [if_neg fun h' => h (axisPoint_injective h'), if_neg h]
    rfl

/-- Directions are those before the projection. -/
theorem direction_toFace (S P : T.Node) {i : Fin m} (hi : T.parent i = some P)
    (q : PowerVector n m) : T.direction (T.toFace S q) P i = T.direction q P i := by
  have hax : i = T.axisPoint S → P = S := fun h => by
    subst h
    exact Option.some.inj (hi.symm.trans (parent_axisPoint S))
  simp only [direction, T.toFace_apply]
  by_cases h : i = T.axisPoint S
  · obtain rfl := hax h
    subst h
    simp only [if_true]
    ext a
    by_cases ha : a = T.axisComp P <;> simp [relScale, ha]
  · simp [h]

/-- The point at which a point sits on the face of a node: its leader for the points of the node. -/
def collapse (S : T.Node) (i : Fin m) : Fin m :=
  if i ∈ S.1 then T.lead S else i

/-- **The positions on the face of a node.** -/
theorem position_toFace (S : T.Node) (q : PowerVector n m) (i : Fin m) :
    T.position (T.toFace S q) i = T.position q (T.collapse S i) := by
  have hscale : ∀ P : T.Node, T.scale (T.toFace S q) P = if P.1 ⊆ S.1 then 0 else T.scale q P := by
    intro P
    by_cases h : P.1 ⊆ S.1
    · rw [if_pos h]
      exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ S, h⟩)
        (by rw [T.relScale_toFace, if_pos rfl])
    · rw [if_neg h]
      refine Finset.prod_congr rfl fun U hU => ?_
      rw [T.relScale_toFace, if_neg]
      rintro rfl
      exact h (Finset.mem_filter.1 hU).2
  have key : ∀ i, i ∉ S.1 ∨ i = T.lead S → T.position (T.toFace S q) i = T.position q i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      rcases hp : T.parent i with _ | P
      · rw [T.position_of_none hp, T.position_of_none hp, T.toFace_apply, if_neg]
        rintro rfl
        simp [parent_axisPoint S] at hp
      · have hc := parent_eq_some.1 hp
        have hPS : ¬P.1 ⊆ S.1 := fun h => hi.elim (fun h' => h' (h hc.1)) fun h' =>
          hc.2.1 (le_antisymm (h' ▸ T.lead_le S (h (T.lead_mem P))) (T.lead_le P hc.1))
        rw [T.position_of_some hp, T.position_of_some hp, hscale, if_neg hPS,
          T.direction_toFace S P hp, ih _ (lead_lt hp)]
        by_cases hl : T.lead P ∈ S.1
        · refine Or.inr ?_
          rcases T.laminar P.1 P.2 S.1 S.2 with h | h | h
          · exact absurd h hPS
          · exact le_antisymm (T.lead_le P (h (T.lead_mem S))) (T.lead_le S hl)
          · exact absurd hl (Finset.disjoint_left.1 h (T.lead_mem P))
        · exact Or.inl hl
  rw [collapse]
  split_ifs with hi
  · rw [T.position_eq_add_offset _ S hi, hscale, if_pos (Finset.Subset.refl _), zero_smul, add_zero,
      key _ (Or.inr rfl)]
  · exact key i (Or.inl hi)

/-- The relative scales are some of the coordinates. -/
theorem exists_axisIndex : ∃ J : T.Node → Fin (0 * (n + 1) + m * n), Injective J ∧
    (∀ S, seamBasis n m (J S) = T.axisVector S) ∧
      ∀ S j, T.scaleFunctional S (seamBasis n m j) = if j = J S then 1 else 0 := by
  set I : Fin (0 * (n + 1) + m * n) ≃ Σ _ : Fin m, Fin n :=
    ((coordinateIndex n 0 m).trans (Equiv.emptySum _ _)).trans (Equiv.sigmaEquivProd _ _).symm
  have hb : ∀ j, seamBasis n m j = Pi.single (I j).1 (EuclideanSpace.single (I j).2 1) :=
    fun j => by
    rw [← blockBasis_apply, seamBasis, Basis.reindex_apply]
    rfl
  refine ⟨fun S => I.symm ⟨T.axisPoint S, T.axisComp S⟩, fun S S' h => axisPoint_injective
    (congrArg Sigma.fst (I.symm.injective h)), fun S => ?_, fun S j => ?_⟩
  · rw [hb, I.apply_symm_apply]
    rfl
  · rw [hb]
    rcases h : I j with ⟨r, a⟩
    have hj : j = I.symm ⟨T.axisPoint S, T.axisComp S⟩ ↔ r = T.axisPoint S ∧ a = T.axisComp S := by
      rw [Equiv.eq_symm_apply, h]
      simp
    simp only [hj, scaleFunctional, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    by_cases hr : r = T.axisPoint S
    · subst hr
      by_cases ha : a = T.axisComp S
      · simp [ha]
      · simp [ha, Ne.symm ha]
    · simp [hr, Ne.symm hr]

end QuantisationTheory.BVBFV.ClusterTree

end
