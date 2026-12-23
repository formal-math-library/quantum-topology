/-
A space which is not compactly generated: the cocountable topology on an uncountable set.
-/
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Countable

/-!
# The cocountable topology is not compactly generated

On the set of all subsets of the natural numbers, an uncountable set, take the topology whose
open sets are the empty set and the sets with countable complement.  Its compact subsets are
finite, so every subset meets the image of a compact Hausdorff space in a closed set; the space
is not discrete, hence it is not compactly generated.

## Main definitions and results

* `CocountableSetNat.topology`: the cocountable topology on `Set (ULift ℕ)`.
* `CocountableSetNat.not_compactlyGeneratedSpace`: this space is not compactly generated.
-/

universe u

namespace CocountableSetNat

/-- The cocountable topology on the set of subsets of the natural numbers: a set is open when it
is empty or its complement is countable. -/
@[instance_reducible]
def topology : TopologicalSpace (Set (ULift.{u} ℕ)) where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by rw [Set.compl_univ]; exact Set.countable_empty)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU
    · exact Or.inl (Set.empty_inter V)
    rcases hV with rfl | hV
    · exact Or.inl (Set.inter_empty U)
    exact Or.inr (by rw [Set.compl_inter]; exact hU.union hV)
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hU⟩ := h
      exact Or.inr (((hS U hUS).resolve_left hU).mono
        (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hUS)))
    · exact Or.inl (Set.sUnion_eq_empty.2 fun U hU => by_contra fun hne => h ⟨U, hU, hne⟩)

attribute [local instance] topology

/-- A countable set is closed in the cocountable topology. -/
theorem isClosed_of_countable {A : Set (Set (ULift.{u} ℕ))} (hA : A.Countable) :
    IsClosed A :=
  isOpen_compl_iff.1 (Or.inr (by rw [compl_compl]; exact hA))

/-- A compact subset of the cocountable topology is finite. -/
theorem finite_of_isCompact {T : Set (Set (ULift.{u} ℕ))}
    (hT : IsCompact T) : T.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding T hinf
  let S : Set (Set (ULift.{u} ℕ)) := Set.range fun n => (e n : Set (ULift.{u} ℕ))
  have hSc : S.Countable := Set.countable_range _
  have hSi : S.Infinite := Set.infinite_range_of_injective (Subtype.val_injective.comp e.injective)
  have hST : S ⊆ T := by
    rintro _ ⟨n, rfl⟩
    exact (e n).2
  have hSk : IsCompact S := hT.of_isClosed_subset (isClosed_of_countable hSc) hST
  obtain ⟨t, ht⟩ := hSk.elim_finite_subcover (fun x : S => (S \ {x.1})ᶜ)
    (fun x => Or.inr (by rw [compl_compl]; exact hSc.mono Set.sdiff_subset))
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, fun h => h.2 rfl⟩)
  refine hSi ((t.finite_toSet.image Subtype.val).subset fun y hy => ?_)
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
  refine ⟨x, hx, ?_⟩
  by_contra hne
  exact hyx ⟨hy, fun h => hne (Eq.symm h)⟩

/-- The cocountable topology on the set of subsets of the natural numbers is not compactly
generated: every subset has closed preimage under every continuous map from a compact Hausdorff
space, while the complement of a point is not closed. -/
theorem not_compactlyGeneratedSpace :
    ¬ CompactlyGeneratedSpace (Set (ULift.{u} ℕ)) := by
  intro hk
  have hS : IsClosed ({∅}ᶜ : Set (Set (ULift.{u} ℕ))) := by
    refine CompactlyGeneratedSpace.isClosed' fun K _ _ _ f hf => ?_
    have hfin := finite_of_isCompact (isCompact_range hf)
    have e : f ⁻¹' {∅}ᶜ = f ⁻¹' ({∅}ᶜ ∩ Set.range f) := by
      ext k
      simp
    rw [e]
    exact (isClosed_of_countable
      (hfin.subset Set.inter_subset_right).countable).preimage hf
  have hopen : IsOpen ({∅} : Set (Set (ULift.{u} ℕ))) := by
    have h := hS.isOpen_compl
    rwa [compl_compl] at h
  rcases hopen with h | h
  · exact Set.singleton_ne_empty _ h
  · have hu : (Set.univ : Set (Set (ULift.{u} ℕ))).Countable := by
      rw [← Set.compl_union_self {∅}]
      exact h.union (Set.countable_singleton _)
    have := Set.countable_univ_iff.1 hu
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set (ULift.{u} ℕ))
    exact Function.cantor_surjective (g ∘ ULift.down) (hg.comp ULift.down_surjective)

end CocountableSetNat
