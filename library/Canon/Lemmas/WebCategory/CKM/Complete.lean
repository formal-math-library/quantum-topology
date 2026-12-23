import Canon.Lemmas.WebCategory.CKM.Faithful
import Canon.Lemmas.WebCategory.MoreRelations

/-!
# The relations between webs of `SL_n` are complete

Combinations of webs act on the exterior powers of `Kⁿ`.  Over a field, and for a parameter that is
not a root of unity, two of them act alike exactly when the relations of Cautis, Kamnitzer and
Morrison, with their mirror images and arrow reversals, identify them.  So no relation is missing
and none is too many.

## Main result

* `Skein.CKM.baseRelation_complete`
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ}

/-- **The relations between webs of `SL_n` are complete.**  Let `v` be a unit of a field that is not
a root of unity.  Two combinations of webs are equal modulo all families of relations that contain
`Skein.CKM.baseRelation`, its mirror images and its arrow reversals exactly when they act in the
same way on the basis vectors of the tensor products of exterior powers of `Kⁿ`. -/
theorem baseRelation_complete {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n)
    (hv : ∀ i : ℤ, v ^ i = 1 → i = 0) {x y : List (signature n).Colour}
    {m m' : (signature n).Diagram K} (hm : m ∈ webSpan K x y) (hm' : m' ∈ webSpan K x y) :
    (∀ rel : (signature n).Relations K,
      (∀ x y a, baseRelation n v x y a → a ∈ rel x y ∧ mirror K a ∈ rel x.reverse y.reverse ∧
        reverseArrows K a ∈ rel (x.map (signature n).dual) (y.map (signature n).dual) ∧
          mirror K (reverseArrows K a) ∈
            rel (x.map (signature n).dual).reverse (y.map (signature n).dual).reverse) →
        DiagEq rel x y m m') ↔
      ∀ s ∈ (model n v).states x,
        modelOp v m (Finsupp.single s 1) = modelOp v m' (Finsupp.single s 1) := by
  refine ⟨fun h s hs => ?_, fun h rel hrel => ?_⟩
  · have e := h (relations n v) fun x y a ha => ⟨.inl ha, .inr (.inl ⟨x, y, a, ha, rfl, rfl, rfl⟩),
      .inr (.inr (.inl ⟨x, y, a, ha, rfl, rfl, rfl⟩)),
      .inr (.inr (.inr ⟨x, y, a, ha, rfl, rfl, rfl⟩))⟩
    have h₀ := modelOp_eq_zero_of_mem_ideal v (isSMulRegular_qInt v hv) e.sub_mem
      (Finsupp.single_mem_supported K 1 hs)
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h₀
  · have e : DiagEq (relations n v) x y (m - m') 0 :=
      diagEq_zero_of_modelOp v hn hv (Submodule.sub_mem _ hm hm') fun s hs => by
        rw [map_sub, LinearMap.sub_apply, h s hs, sub_self]
    refine DiagEq.mono ?_ ⟨hm, hm', by simpa using e.sub_mem⟩
    rintro x y a (ha | ⟨x, y, a, ha, rfl, rfl, rfl⟩ | ⟨x, y, a, ha, rfl, rfl, rfl⟩ |
      ⟨x, y, a, ha, rfl, rfl, rfl⟩)
    exacts [(hrel _ _ _ ha).1, (hrel _ _ _ ha).2.1, (hrel _ _ _ ha).2.2.1, (hrel _ _ _ ha).2.2.2]

end Skein.CKM
