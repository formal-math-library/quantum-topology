/-
The sign of ordering vertices by parts and the sign of split frames.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitTotal
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitVector

/-!
# Ordering the vertices and ordering the coordinates

The sign of listing the vertices of two groups one after the other, each of them a factor of the
dimension of its point, is the sign of the frames of the two sets of points one after the other.

## Main results

* `QuantisationTheory.BVBFV.Union.splitSign_eq_sortingSign`: the sign of split frames.
* `QuantisationTheory.BVBFV.Union.splitSign_eq_unitsSign`: **it is that of the vertices.**
-/

open scoped Manifold ContDiff
open Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ}

/-- The frame of both parts as a list of coordinate vectors. -/
theorem ofFn_splitVector_pairedFrame {K₁ K₂ K m₁ m₂ m : ℕ} (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K)
    (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    List.ofFn (splitVector n σ ρ ∘ pairedFrame n σ ρ (configurationBasis n K₁ m₁)
        (configurationBasis n K₂ m₂)) =
      ((((List.finRange K₁).map fun v => Sum.inl (σ (Sum.inl v))) ++
          ((List.finRange m₁).map fun b => Sum.inr (ρ (Sum.inl b))) ++
          (((List.finRange K₂).map fun v => Sum.inl (σ (Sum.inr v))) ++
            (List.finRange m₂).map fun b => Sum.inr (ρ (Sum.inr b))) :
        List (Fin K ⊕ Fin m)).flatMap (pointCoordinates n)).map coordinateVector := by
  have h₁ : ∀ v : Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁,
      List.ofFn (fun i => splitVector n σ ρ (v i, 0)) =
        (List.ofFn v).map fun z => splitVector n σ ρ (z, 0) := fun v => by
    rw [List.map_ofFn]
    rfl
  have h₂ : ∀ v : Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂,
      List.ofFn (fun i => splitVector n σ ρ (0, v i)) =
        (List.ofFn v).map fun z => splitVector n σ ρ (0, z) := fun v => by
    rw [List.map_ofFn]
    rfl
  have hsplit : List.ofFn (splitVector n σ ρ ∘ pairedFrame n σ ρ (configurationBasis n K₁ m₁)
      (configurationBasis n K₂ m₂)) =
      List.ofFn (fun i => splitVector n σ ρ (configurationBasis n K₁ m₁ i, 0)) ++
        List.ofFn fun i => splitVector n σ ρ (0, configurationBasis n K₂ m₂ i) := by
    rw [← List.ofFn_fin_append, List.ofFn_congr (splitVector_dimension n σ ρ)]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pairedFrame]
  rw [hsplit, h₁, h₂, ofFn_configurationBasis, ofFn_configurationBasis]
  simp only [List.flatMap_append, List.flatMap_map, List.map_append, List.map_flatMap]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) (congrArg₂ (· ++ ·) ?_ ?_) <;>
  · refine List.flatMap_congr fun v _ => ?_
    simp only [pointCoordinates, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [comp_apply, coordinateVector_eq]
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · obtain ⟨w | w, rfl⟩ := σ.surjective w <;>
        simp [splitVector_apply, splitFamily, Pi.single_apply]
    · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;>
        simp [splitVector_apply, splitFamily, Pi.single_apply]

/-- **The sign of split frames** sorts the points of the parts with their dimensions. -/
theorem splitSign_eq_sortingSign {K₁ K₂ K m₁ m₂ m : ℕ} (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K)
    (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    splitSign n σ ρ = signValue (sortingSign (keyed (pointDimension n) pointKey
      (((List.finRange K₁).map fun v => Sum.inl (σ (Sum.inl v))) ++
          ((List.finRange m₁).map fun b => Sum.inr (ρ (Sum.inl b))) ++
          (((List.finRange K₂).map fun v => Sum.inl (σ (Sum.inr v))) ++
            (List.finRange m₂).map fun b => Sum.inr (ρ (Sum.inr b))) :
        List (Fin K ⊕ Fin m)))) := by
  have hnd : (((List.finRange K₁).map fun v => Sum.inl (σ (Sum.inl v))) ++
          ((List.finRange m₁).map fun b => Sum.inr (ρ (Sum.inl b))) ++
          (((List.finRange K₂).map fun v => Sum.inl (σ (Sum.inr v))) ++
            (List.finRange m₂).map fun b => Sum.inr (ρ (Sum.inr b))) :
        List (Fin K ⊕ Fin m)).Nodup := by
    simp only [List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨(List.nodup_finRange _).map (Sum.inl_injective.comp
      (σ.injective.comp Sum.inl_injective)), (List.nodup_finRange _).map (Sum.inr_injective.comp
      (ρ.injective.comp Sum.inl_injective)), ?_⟩, ⟨(List.nodup_finRange _).map
      (Sum.inl_injective.comp (σ.injective.comp Sum.inr_injective)),
      (List.nodup_finRange _).map (Sum.inr_injective.comp
      (ρ.injective.comp Sum.inr_injective)), ?_⟩, ?_⟩
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      simp
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      simp
    · rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) _ (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) <;> simp
  rw [splitSign, det_configurationBasis_of_list (nodup_flatMap_pointCoordinates hnd)
    (ofFn_splitVector_pairedFrame σ ρ), sortingSign_pointCoordinates _ hnd]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {S R l : List (G.variables ι).Point} (L : ListSplit S R l)
  {a o K : ℕ} (e : Fin a ⊕ Fin o ≃ Fin K)

/-- **The sign of ordering the vertices by parts is that of the split frames.** -/
theorem splitSign_eq_unitsSign :
    splitSign n ((Equiv.sumComm _ _).trans e) ((Equiv.sumComm _ _).trans L.vertexEquiv) =
      signValue (L.unitsSign e) := by
  classical
  rw [splitSign_eq_sortingSign]
  refine congrArg signValue ?_
  let orig : Fin K ⊕ Fin (boundaryCount G l) → ℕ := fun u => u.elim Fin.val fun b => K + b.1
  have hact : (actionUnits G K l).Pairwise fun u u' => orig u < orig u' := by
    simp only [actionUnits, List.pairwise_append, List.pairwise_map, List.mem_map]
    refine ⟨(List.pairwise_lt_finRange K).imp fun h => h,
      (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h K, ?_⟩
    rintro _ ⟨v, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp [orig]
    omega
  have hperm := L.actionUnits_perm e
  have hnd := List.pairwise_map.2 ((L.pairwise_unitKey e).imp ne_of_lt)
  have h2 := sortingSign_perm unitDegree (f := orig) (g := L.unitKey e) hperm
    (List.pairwise_map.2 (hact.imp ne_of_lt)) ((hperm.map _).nodup_iff.2 hnd)
    ((L.pairwise_unitKey e).imp fun h => h.le)
  rw [sortingSign_eq_one (l := keyed unitDegree orig (actionUnits G K l))
    (List.pairwise_map.2 (hact.imp fun h => h.le))] at h2
  have hU : L.unitsSign e =
      sortingSign (keyed unitDegree orig (L.outerUnits e ++ L.clusterUnits e)) := by
    rw [ListSplit.unitsSign]
    exact mul_left_cancel (a := sortingSign (keyed unitDegree (L.unitKey e) (actionUnits G K l)))
      ((Int.units_mul_self _).trans h2)
  rw [hU]
  refine congrArg sortingSign ?_
  simp only [keyed, ListSplit.outerUnits, ListSplit.clusterUnits, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) (congrArg₂ (· ++ ·) ?_ ?_) <;>
  · refine List.map_congr_left fun i _ => Prod.ext ?_ rfl
    first
      | rfl
      | simp [pointDimension, unitDegree_inr]

end QuantisationTheory.BVBFV.Union
