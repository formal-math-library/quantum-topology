import Canon.RingTheory.HopfAlgebra.Representation.GoodSubsemigroup

/-!
# The good part with the empty sum added

The good part `R_G` of a set of classes, with the class `0` put in, as a smallest additively closed
set containing the good classes of the set.
-/

namespace HopfAlgebra.RepresentationSemiring

open CategoryTheory

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- With the class `0`, the empty sum, added, the good part is the smallest set that contains `0`
and the good classes of `R` and is closed under addition. -/
theorem insert_zero_goodSubsemigroup (g : PivotalElement k U)
    (R : Set (Hopf.RepSemiring.Carrier k U)) :
    insert 0 (goodSubsemigroup g R : Set (Hopf.RepSemiring.Carrier k U)) =
      ⋂₀ {S | 0 ∈ S ∧ (∀ X : FDRep k U, X.IsGood g → FDRep.classOf X ∈ R →
        FDRep.classOf X ∈ S) ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S} := by
  have hmem (X : FDRep k U) (hX : X.IsGood g) (hR : FDRep.classOf X ∈ R) :
      FDRep.classOf X ∈ goodSubsemigroup g R :=
    AddSubsemigroup.subset_closure (⟨hR, X, hX, rfl⟩ :
      FDRep.classOf X ∈ {a | a ∈ R ∧ ∃ X : FDRep k U, X.IsGood g ∧ FDRep.classOf X = a})
  refine Set.Subset.antisymm ?_ (Set.sInter_subset_of_mem ⟨Set.mem_insert _ _, fun X hX hR =>
    Set.mem_insert_of_mem _ (hmem X hX hR), ?_⟩)
  · rintro x (rfl | hx)
    · exact Set.mem_sInter.2 fun _ hS => hS.1
    · refine Set.mem_sInter.2 fun S hS => ?_
      refine AddSubsemigroup.closure_induction (p := fun x _ => x ∈ S) ?_
        (fun a b _ _ ha hb => hS.2.2 a ha b hb) hx
      rintro a ⟨haR, X, hX, rfl⟩
      exact hS.2.1 X hX haR
  · rintro a (rfl | ha) b (rfl | hb)
    · exact Set.mem_insert_iff.2 (Or.inl (add_zero 0))
    · rw [zero_add]; exact Set.mem_insert_of_mem _ hb
    · rw [add_zero]; exact Set.mem_insert_of_mem _ ha
    · exact Set.mem_insert_of_mem _ (add_mem ha hb)

end HopfAlgebra.RepresentationSemiring
