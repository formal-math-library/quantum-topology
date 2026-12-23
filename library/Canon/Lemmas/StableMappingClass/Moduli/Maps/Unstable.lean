/-
There are no stable curves of unstable type.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct

/-!
# The components of a stable curve and the unstable types

A stable curve of type `(g, n)` has at most `2 g + n - 2` components, so the moduli space is empty
when `2 g + n ≤ 2`.

## Main results

* `card_components_le`, `isEmpty_moduli_of_le_two`.
-/

open Function Set Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- **A stable curve has at most `2 g + n - 2` components**, and at least one. -/
theorem card_components_le (C : StableNodalCurve g n) :
    0 < Nat.card (ConnectedComponents C.carrier) ∧
      Nat.card (ConnectedComponents C.carrier) + 2 ≤ 2 * g + n := by
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hne : Nonempty C.carrier :=
    let ⟨q⟩ := C.connected.toNonempty
    ⟨q.out⟩
  have hS : (range C.mark ∪ C.branchSet).Finite := (finite_range _).union (finite_branchSet _)
  have hd : Disjoint (range C.mark) C.branchSet :=
    disjoint_left.2 fun y ⟨i, hi⟩ hy => mark_notMem_branchSet C i (hi ▸ hy)
  have hcard : (range C.mark ∪ C.branchSet).ncard = n + 2 * C.nodes := by
    rw [ncard_union_eq hd (finite_range _) (finite_branchSet _), ← range_branch_eq C,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective C.injective_mark,
      Nat.card_range_of_injective C.injective_branch, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    simp [mul_comm]
  have hK : ∀ K : ConnectedComponents C.carrier,
      3 ≤ 2 * Surface.genus {x // ConnectedComponents.mk x = K} +
        (hS.toFinset.filter fun x => ConnectedComponents.mk x = K).card := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    refine (three_le_genus_add_ncard C x).trans (le_of_eq ?_)
    congr 1
    · exact congrArg (2 * ·) (genus_eq_of_homeomorph
        (Homeomorph.setCongr (Set.ext fun _ => ConnectedComponents.coe_eq_coe'.symm)))
    · rw [← ncard_coe_finset, Finset.coe_filter]
      exact congrArg ncard (Set.ext fun y => by
        simp only [Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq]
        exact and_congr_right fun _ => ConnectedComponents.coe_eq_coe'.symm)
  have hle := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hK K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise
    (f := fun x : C.carrier => ConnectedComponents.mk x)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), ← ncard_eq_toFinset_card _ hS, hcard,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have hg := C.genus_eq
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hg
  rw [Nat.card_eq_fintype_card]
  exact ⟨Fintype.card_pos, by omega⟩

/-- **The moduli space of an unstable type is empty.** -/
theorem isEmpty_moduli_of_le_two (h : 2 * g + n ≤ 2) :
    IsEmpty (StableNodalCurve.Moduli g n) :=
  ⟨fun x => by
    obtain ⟨C, -⟩ := exists_mk_eq x
    have := card_components_le C
    omega⟩

end StableMappingClass.Moduli
