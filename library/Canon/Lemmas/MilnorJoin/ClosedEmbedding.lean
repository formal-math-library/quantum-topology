/-
Closed embeddings of infinite joins.
-/
import Canon.Topology.MilnorJoin
import Mathlib.Topology.Separation.Hausdorff

/-!
# Separation and closed embeddings of infinite joins

The infinite join of a Hausdorff group is Hausdorff, and an injective homomorphism that is a
closed embedding induces a closed embedding of infinite joins.
-/

open Set Topology

namespace MilnorJoin

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

omit [Group G] in
/-- The infinite join of a Hausdorff group is Hausdorff. -/
theorem t2Space_point [One G] [T2Space G] : T2Space (Point G) := by
  refine ⟨fun x y h => ?_⟩
  by_cases hw : x.weight = y.weight
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun hc => h (Point.ext hw hc)
    have hx : x.weight i ≠ 0 := fun h0 =>
      hi ((x.coord_eq_one i h0).trans (y.coord_eq_one i (congrFun hw i ▸ h0)).symm)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hi
    exact ⟨_, _, isOpen_coord_mem i hU, isOpen_coord_mem i hV, ⟨hx, hxU⟩,
      ⟨congrFun hw i ▸ hx, hyV⟩, disjoint_left.2 fun z hz hz' => disjoint_left.1 hUV hz.2 hz'.2⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact separated_by_continuous (continuous_weight i) hi

/-- The map of infinite joins induced by a closed embedding of groups is a closed embedding. -/
theorem isClosedEmbedding_mapFun {φ : G →* H} (hφ : IsClosedEmbedding φ) :
    IsClosedEmbedding (mapFun φ) := by
  have hS : IsClosed {y : Point H | ∀ i, y.weight i = 0 ∨ y.coord i ∈ range φ} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [← isOpen_compl_iff]
    convert isOpen_coord_mem i hφ.isClosed_range.isOpen_compl using 1
    ext y
    simp [not_or]
  have hval : ∀ y : {y : Point H // ∀ i, y.weight i = 0 ∨ y.coord i ∈ range φ}, ∀ i,
      ∃ g, φ g = y.1.coord i := fun y i =>
    (y.2 i).elim (fun h => ⟨1, (map_one φ).trans (y.1.coord_eq_one i h).symm⟩) id
  choose g hg using hval
  let e : Point G ≃ₜ {y : Point H // ∀ i, y.weight i = 0 ∨ y.coord i ∈ range φ} :=
    { toFun := fun x => ⟨mapFun φ x, fun i => Or.inr ⟨_, rfl⟩⟩
      invFun := fun y => Point.mk y.1.weight (g y) y.1.weight_nonneg y.1.finite_support
        y.1.sum_weight fun i h => hφ.injective
          ((hg y i).trans ((y.1.coord_eq_one i h).trans (map_one φ).symm))
      left_inv := fun x => Point.ext rfl (funext fun i => hφ.injective (hg _ i))
      right_inv := fun y => Subtype.ext (Point.ext rfl (funext fun i => hg y i))
      continuous_toFun := (continuous_mapFun hφ.continuous).subtype_mk _
      continuous_invFun := continuous_iff.2 fun i =>
        ⟨((continuous_weight i).comp continuous_subtype_val :
          Continuous fun y : {y : Point H // ∀ i, y.weight i = 0 ∨ y.coord i ∈ range φ} =>
            y.1.weight i), hφ.isInducing.continuousOn_iff.2
          (((continuousOn_coord i).comp continuous_subtype_val.continuousOn fun y hy => hy).congr
            fun y _ => hg y i)⟩ }
  exact hS.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

end MilnorJoin
