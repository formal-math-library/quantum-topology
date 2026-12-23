/-
The Euler bound of a surface and its complexity.
-/
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents
import Canon.Surface.ChiMinus

/-!
# The Euler bound and the complexity

A compact surface has Euler bound `c` when its complexity is `c`, and its complexity is at most
each of its Euler bounds: the pieces of negative Euler characteristic form a closed and open part.

## Main results

* `Manifold3.DoubleSum.EulerBound.of_hasChiMinus`
* `Manifold3.DoubleSum.EulerBound.le_of_hasChiMinus`
-/

noncomputable section

open Set Topology

namespace Manifold3.DoubleSum

open Canon

variable {N : Type} [TopologicalSpace N] {X : Set N}

/-- A surface of complexity `c` has Euler bound `c`. -/
theorem EulerBound.of_hasChiMinus {c : ℕ} (hc : Surface.HasChiMinus ↥X c) : EulerBound X c := by
  classical
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := hc
  rintro Z hZ ⟨W, hW, rfl⟩
  set P : Set X := Subtype.val ⁻¹' (X ∩ W)
  have hP : IsClopen P := ⟨hZ.preimage continuous_subtype_val, by
    rw [show P = Subtype.val ⁻¹' W from Set.ext fun x => and_iff_right x.2]
    exact hW.preimage continuous_subtype_val⟩
  set J := Finset.univ.filter fun j => (C j ∩ P).Nonempty
  have hJ : (⋃ j ∈ J, C j) = P := by
    refine Subset.antisymm (iUnion₂_subset fun j hj => ?_) fun x hx => ?_
    · have := (htype j).connectedSpace
      exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_isClopen hP
        (Finset.mem_filter.1 hj).2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ x))
      exact mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, x, hj, hx⟩, hj⟩
  have hχ := HasEulerChar.iUnion_sum C hopen J (hdisj.set_pairwise _) _
    fun j _ => (htype j).hasEulerChar
  rw [hJ] at hχ
  refine ⟨_, hχ.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage P).trans
    (Homeomorph.setCongr ?_)), ?_⟩
  · exact (Subtype.image_preimage_coe X (X ∩ W)).trans (inter_eq_right.2 inter_subset_left)
  · rw [← Finset.sum_neg_distrib, Nat.cast_sum]
    calc ∑ j ∈ J, -(2 - 2 * (g j : ℤ) - n j)
        ≤ ∑ j ∈ J, (Surface.chiMinusOfType (g j) (n j) : ℤ) :=
          Finset.sum_le_sum fun j _ => by unfold Surface.chiMinusOfType; omega
      _ ≤ ∑ j, (Surface.chiMinusOfType (g j) (n j) : ℤ) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => Int.natCast_nonneg _

/-- The complexity of a compact surface is at most each Euler bound. -/
theorem EulerBound.le_of_hasChiMinus [T2Space N] {m c : ℕ} (h : EulerBound X m)
    (hX : IsCompact X) (hc : Surface.HasChiMinus ↥X c) : c ≤ m := by
  classical
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := hc
  set J := Finset.univ.filter fun j => 2 < 2 * g j + n j
  set P : Set X := ⋃ j ∈ J, C j
  have hPo : IsOpen P := isOpen_biUnion fun j _ => hopen j
  have hcompl : Pᶜ = ⋃ j ∈ Jᶜ, C j := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx hxP => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ x))
      exact mem_iUnion₂.2 ⟨j, Finset.mem_compl.2 fun hjJ => hx (mem_iUnion₂.2 ⟨j, hjJ, hj⟩), hj⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxP
      exact Finset.mem_compl.1 hi
        ((hdisj.eq fun hd : Disjoint (C i) (C j) => hd.le_bot ⟨hxi, hxj⟩) ▸ hj)
  have hPc : IsClosed P := isOpen_compl_iff.1 (hcompl ▸ isOpen_biUnion fun j _ => hopen j)
  obtain ⟨W, hW, hWP⟩ := isOpen_induced_iff.1 hPo
  have := isCompact_iff_compactSpace.1 hX
  obtain ⟨χ, hχ, hle⟩ := h _ (hPc.isCompact.image continuous_subtype_val).isClosed
    ⟨W, hW, by rw [← hWP, Subtype.image_preimage_coe]⟩
  have hχ' := HasEulerChar.iUnion_sum C hopen J (hdisj.set_pairwise _) _
    fun j _ => (htype j).hasEulerChar
  rw [(hχ.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage P).symm).unique hχ',
    ← Finset.sum_neg_distrib] at hle
  refine Int.ofNat_le.1 (le_trans (le_of_eq ?_) hle)
  rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_filter.1 hj).2
    unfold Surface.chiMinusOfType
    omega
  · have : ¬ 2 < 2 * g j + n j := fun hlt => hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
    unfold Surface.chiMinusOfType
    omega

end Manifold3.DoubleSum

end
