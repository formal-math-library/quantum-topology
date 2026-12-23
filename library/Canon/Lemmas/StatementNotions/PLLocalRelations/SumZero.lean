/-
The local relation that identifies all fields with the same boundary value.
-/
import Canon.Lemmas.StatementNotions.PLLocalRelations.All

/-!
# Identifying all fields with the same boundary value

The combinations of fields with the same boundary value whose coefficients add up to zero form a
local relation.

## Main definitions

* `PLBlob.LocalRelations.sumZero S K`: this local relation.
-/

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} (S : SystemOfFields (n + 1)) (K : Type w) [CommRing K]

/-- The sum of the coefficients does not change if fields are glued. -/
theorem linearCombination_one_mapDomain {α β : Type*} (f : α → β) (u : α →₀ K) :
    Finsupp.linearCombination K (fun _ => (1 : K)) (u.mapDomain f) =
      Finsupp.linearCombination K (fun _ => (1 : K)) u :=
  Finsupp.linearCombination_mapDomain ..

/-- The local relation that **identifies all fields with the same boundary value**: the combinations
of such fields whose coefficients add up to zero. -/
def LocalRelations.sumZero : LocalRelations S K where
  rel _ _ b := Finsupp.supported K K {x | S.bd x = b} ⊓
    LinearMap.ker (Finsupp.linearCombination K fun _ => (1 : K))
  bd_eq_of_mem hu _ hx := hu.1 hx
  map_rel _ _ := SystemOfFields.map_lmapDomain_eq (rel := fun _ b =>
      Finsupp.supported K K {x | S.bd x = b} ⊓
        LinearMap.ker (Finsupp.linearCombination K fun _ => (1 : K))) fun e _ _ hu =>
    ⟨mapDomain_mem_supported S K fun x hx => (S.bd_map e x).trans (congrArg _ (hu.1 hx)),
      (linearCombination_one_mapDomain K _ _).trans hu.2⟩
  sub_mem_of_extendedIsotopic _ _ _ h := ⟨sub_mem (Finsupp.single_mem_supported K _ h.1.1)
    (Finsupp.single_mem_supported K _ h.1.2), by simp [LinearMap.mem_ker]⟩
  ideal _ _ _ _ _ _ _ _ _ hu h := ⟨mapDomain_mem_supported S K fun x hx => (h x hx).2.2,
    (linearCombination_one_mapDomain K _ _).trans hu.2⟩

end PLBlob

end
