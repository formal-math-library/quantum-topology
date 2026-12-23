import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A space with a closed subset glued to an added point

In the quotient of `D ⊔ pt` that glues the points of a subset `S` to the point, the points outside
`S` stay apart, and for a closed `S` they form an open subspace with the topology of `D`.

## Main statements

* `CollapsedSubset.mk_inl_eq_mk_inl_iff`, `CollapsedSubset.mk_inl_eq_mk_inr_iff`
* `CollapsedSubset.isOpenEmbedding_mk_inl`
-/

open Set Sum Topology

namespace CollapsedSubset

variable {D : Type*} (S : D → Prop)

/-- The relation that glues the points of `S` to the added point. -/
abbrev Rel (a b : D ⊕ Unit) : Prop := ∃ q : D, a = inl q ∧ b = inr () ∧ S q

open Classical in
/-- The point itself outside `S`, and nothing at the added point. -/
noncomputable def toOption : Quot (Rel S) → Option D :=
  Quot.lift (Sum.elim (fun x => if S x then none else some x) fun _ => none) (by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    simp [hq])

variable {S}

theorem mk_inl_eq_mk_inr_iff {x : D} :
    (Quot.mk _ (inl x) : Quot (Rel S)) = Quot.mk _ (inr ()) ↔ S x := by
  refine ⟨fun h => ?_, fun h => Quot.sound ⟨x, rfl, rfl, h⟩⟩
  by_contra hx
  simpa [toOption, hx] using congrArg (toOption S) h

theorem mk_inl_eq_mk_inl_iff {x y : D} (hx : ¬ S x) :
    (Quot.mk _ (inl x) : Quot (Rel S)) = Quot.mk _ (inl y) ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (toOption S) h
  by_cases hy : S y
  · simp [toOption, hx, hy] at h'
  · simpa [toOption, hx, hy] using h'

variable [TopologicalSpace D]

/-- The points outside a closed `S` form an open subspace of the quotient. -/
theorem isOpenEmbedding_mk_inl (hS : IsClosed {x | S x}) :
    IsOpenEmbedding fun x : {x // ¬ S x} => (Quot.mk _ (inl x.1) : Quot (Rel S)) := by
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp
    (continuous_inl.comp continuous_subtype_val))
    (fun x y h => Subtype.ext ((mk_inl_eq_mk_inl_iff x.2).1 h)) fun U hU => ?_
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  have h : Quot.mk (Rel S) ⁻¹' ((fun x : {x // ¬ S x} => Quot.mk _ (inl x.1)) '' U) =
      inl '' (Subtype.val '' U) := by
    ext a
    constructor
    · rintro ⟨x, hx, h⟩
      rcases a with a | a
      · exact ⟨a, ⟨x, hx, (mk_inl_eq_mk_inl_iff x.2).1 h⟩, rfl⟩
      · exact (x.2 (mk_inl_eq_mk_inr_iff.1 h)).elim
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [h]
  exact isOpenMap_inl _ (hS.isOpen_compl.isOpenMap_subtype_val _ hU)

end CollapsedSubset
