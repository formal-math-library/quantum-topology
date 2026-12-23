/-
The complexity `χ₋` of clopen parts of a surface.
-/
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.TypeCompact

/-!
# Complexity of clopen parts

The pieces of a surface with a complexity are connected, so a clopen part is made of some of
them.

## Main results

* `Surface.HasChiMinus.exists_parts`: disjoint clopen parts have complexities with sum at most
  that of the surface.
-/

namespace Surface

variable {S : Type*} [TopologicalSpace S] {c : ℕ}

/-- Two disjoint clopen parts of a surface of complexity `c` have complexities with sum at most
`c`. -/
theorem HasChiMinus.exists_parts (h : HasChiMinus S c) {A B : Set S} (hA : IsClopen A)
    (hB : IsClopen B) (hAB : Disjoint A B) :
    ∃ a b : ℕ, HasChiMinus A a ∧ HasChiMinus B b ∧ a + b ≤ c := by
  classical
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  have hconn : ∀ j, IsConnected (C j) := fun j =>
    isConnected_iff_connectedSpace.2 (htype j).connectedSpace
  have key : ∀ {P : Set S}, IsClopen P → ∀ J : Finset (Fin k),
      (∀ j, j ∈ J ↔ (C j ∩ P).Nonempty) →
      HasChiMinus P (∑ j ∈ J, chiMinusOfType (g j) (n j)) := by
    intro P hP J hJ
    have hsub : ∀ j : J, C j ⊆ P := fun j =>
      (hconn j).isPreconnected.subset_isClopen hP ((hJ j).1 j.2)
    rw [← Finset.sum_coe_sort]
    refine hasChiMinus_of_fintype (fun j : J => Subtype.val ⁻¹' C j) (fun j => g j) (fun j => n j)
      (fun j => (hopen j).preimage continuous_subtype_val) (fun i j hij =>
        (hdisj (Subtype.coe_injective.ne hij)).preimage _)
      (Set.eq_univ_of_forall fun x => ?_) fun j => (htype j).of_homeomorph ?_
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm.subset (Set.mem_univ (x : S)))
      exact Set.mem_iUnion.2 ⟨⟨j, (hJ j).2 ⟨x, hj, x.2⟩⟩, hj⟩
    · exact
        { toFun := fun x => ⟨⟨x.1, hsub j x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
  refine ⟨_, _, key hA (Finset.univ.filter fun j => (C j ∩ A).Nonempty) (by simp),
    key hB (Finset.univ.filter fun j => (C j ∩ B).Nonempty) (by simp), ?_⟩
  rw [← Finset.sum_union]
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · refine Finset.disjoint_left.2 fun j hjA hjB => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    obtain ⟨x, hx, hxB⟩ := hjB
    exact Set.disjoint_left.1 hAB ((hconn j).isPreconnected.subset_isClopen hA hjA hx) hxB

end Surface
