/-
The Weyl groups of a reductive group and of a covering group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate

/-!
# The Weyl groups of a group and of a covering group

Let `f` be the map from the weights of a reductive group `G` to those of a covering group `G'`. The
two groups have the same roots and coroots, so their Weyl groups act in the same way.

## Main results

* `StatementNotions.GenusOne.exists_equiv_forall_root_eq`: the roots and coroots of `G'`.
* `StatementNotions.GenusOne.exists_forall_apply_eq_of_covering`,
  `StatementNotions.GenusOne.exists_covering_forall_apply_eq`: the Weyl groups of the centralisers of
  a point.
-/

open QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ M : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M}

/-- The roots and coroots of a covering group. -/
theorem exists_equiv_forall_root_eq (hC : G'.cartan = G.cartan)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) :
    ∃ e : G.cartan.roots ≃ G'.cartan.roots, ∀ β,
      (rootDatum G').root (e β) = f ((rootDatum G).root β) ∧
        ∀ x, (rootDatum G').coroot' (e β) (f x) = (rootDatum G).coroot' β x := by
  obtain ⟨C, hfin, hnorm, root, coroot, hcr⟩ := G'
  subst hC
  refine ⟨Equiv.refl _, fun β => ⟨?_, fun x => ?_⟩⟩
  · change ∑ i, (β : I → ℤ) i • root i = f (∑ i, (β : I → ℤ) i • G.root i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_zsmul]
      exact congrArg _ (hroot i).symm
  · rw [rootDatum_coroot'_apply, rootDatum_coroot'_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hcoroot i x)

/-- The Weyl group is that of the unit. -/
theorem pointWeylGroup_one (G : ReductiveDatum I Λ) :
    pointWeylGroup G 1 = Subgroup.closure (Set.range (rootDatum G).reflection) := by
  simp [pointWeylGroup]

/-- The Weyl group of a covering group acts on the weights of the group, and it moves each weight by
a weight of the group. -/
theorem exists_forall_apply_eq_of_covering (hC : G'.cartan = G.cartan)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    {c : Multiplicative M →* ℂˣ} {u' : M ≃ₗ[ℤ] M} (hu' : u' ∈ pointWeylGroup G' c) :
    (∃ u ∈ pointWeylGroup G (c.comp (AddMonoidHom.toMultiplicative f)), ∀ x, u' (f x) = f (u x)) ∧
      ∀ y, u' y - y ∈ f.range := by
  obtain ⟨e, he⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
  have h (β') (hβ' : c (.ofAdd ((rootDatum G').root β')) = 1) :
      (∃ u ∈ pointWeylGroup G (c.comp (AddMonoidHom.toMultiplicative f)),
        ∀ x, (rootDatum G').reflection β' (f x) = f (u x)) ∧
      ∀ y, (rootDatum G').reflection β' y - y ∈ f.range := by
    obtain ⟨β, rfl⟩ := e.surjective β'
    refine ⟨⟨(rootDatum G).reflection β, Subgroup.subset_closure ⟨β, ?_, rfl⟩, fun x => ?_⟩,
      fun y => ?_⟩
    · rwa [(he β).1] at hβ'
    · rw [RootPairing.reflection_apply, RootPairing.reflection_apply, (he β).2, (he β).1, map_sub,
        map_zsmul]
    · rw [RootPairing.reflection_apply, sub_sub_cancel_left, (he β).1, ← map_zsmul, ← map_neg]
      exact ⟨_, rfl⟩
  induction hu' using Subgroup.closure_induction'' with
  | mem u' hu' =>
    obtain ⟨β', hβ', rfl⟩ := hu'
    exact h β' hβ'
  | one => exact ⟨⟨1, one_mem _, fun x => rfl⟩, fun y => ⟨0, by simp⟩⟩
  | mul u' w' _ _ hu hw =>
    obtain ⟨⟨u, hu, h1⟩, h2⟩ := hu
    obtain ⟨⟨w, hw, h3⟩, h4⟩ := hw
    exact ⟨⟨u * w, mul_mem hu hw, fun x => (congrArg u' (h3 x)).trans (h1 _)⟩, fun y => by
      simpa using add_mem (h2 (w' y)) (h4 y)⟩
  | inv_mem u' hu' =>
    obtain ⟨β', hβ', rfl⟩ := hu'
    rw [RootPairing.reflection_inv]
    exact h β' hβ'

/-- **The Weyl group acts on the weights of a covering group.** -/
theorem exists_covering_forall_apply_eq (hC : G'.cartan = G.cartan)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    {c : Multiplicative M →* ℂˣ} {u : Λ ≃ₗ[ℤ] Λ}
    (hu : u ∈ pointWeylGroup G (c.comp (AddMonoidHom.toMultiplicative f))) :
    ∃ u' ∈ pointWeylGroup G' c, ∀ x, u' (f x) = f (u x) := by
  obtain ⟨e, he⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
  have h (β) (hβ : c (.ofAdd (f ((rootDatum G).root β))) = 1) : ∃ u' ∈ pointWeylGroup G' c,
      ∀ x, u' (f x) = f ((rootDatum G).reflection β x) := by
    refine ⟨(rootDatum G').reflection (e β), Subgroup.subset_closure ⟨e β, ?_, rfl⟩, fun x => ?_⟩
    · rwa [← (he β).1] at hβ
    · rw [RootPairing.reflection_apply, RootPairing.reflection_apply, (he β).2, (he β).1, map_sub,
        map_zsmul]
  induction hu using Subgroup.closure_induction'' with
  | mem u hu =>
    obtain ⟨β, hβ, rfl⟩ := hu
    exact h β hβ
  | one => exact ⟨1, one_mem _, fun x => rfl⟩
  | mul u w _ _ hu hw =>
    obtain ⟨u', hu, h1⟩ := hu
    obtain ⟨w', hw, h2⟩ := hw
    exact ⟨u' * w', mul_mem hu hw, fun x => (congrArg u' (h2 x)).trans (h1 _)⟩
  | inv_mem u hu =>
    obtain ⟨β, hβ, rfl⟩ := hu
    rw [RootPairing.reflection_inv]
    exact h β hβ

end StatementNotions.GenusOne
