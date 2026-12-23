/-
The largest local relation of a system of fields.
-/
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.StatementNotions.PLLocalRelations

/-!
# The largest local relation

All combinations of fields with the same boundary value form a local relation.

## Main definitions

* `PLBlob.LocalRelations.all S K`: the largest local relation.
-/

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} (S : SystemOfFields (n + 1)) (K : Type w) [CommRing K]

theorem mapDomain_mem_supported {B B' : Manifold (n + 1)} {b : S.Field B'.boundary}
    {u : S.Field B →₀ K} {f : S.Field B → S.Field B'} (h : ∀ x ∈ u.support, S.bd (f x) = b) :
    u.mapDomain f ∈ Finsupp.supported K K {x | S.bd x = b} := by
  classical
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  exact h x hx

/-- The **largest local relation**: all combinations of fields with the given boundary value. -/
def LocalRelations.all : LocalRelations S K where
  rel _ _ b := Finsupp.supported K K {x | S.bd x = b}
  bd_eq_of_mem hu _ hx := hu hx
  map_rel _ _ := SystemOfFields.map_lmapDomain_eq
    (rel := fun _ b => Finsupp.supported K K {x | S.bd x = b}) fun e _ _ hu =>
      mapDomain_mem_supported S K fun x hx => (S.bd_map e x).trans (congrArg _ (hu hx))
  sub_mem_of_extendedIsotopic _ _ _ h := sub_mem (Finsupp.single_mem_supported K _ h.1.1)
    (Finsupp.single_mem_supported K _ h.1.2)
  ideal _ _ _ _ _ _ _ _ _ _ h := mapDomain_mem_supported S K fun x hx => (h x hx).2.2

end PLBlob

end
