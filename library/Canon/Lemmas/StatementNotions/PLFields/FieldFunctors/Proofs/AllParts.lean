import Canon.Lemmas.StatementNotions.PLCollar.Proofs.EveryPart
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Proofs.Category
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Strict

/-!
# Fields that restrict to all parts of boundaries

## Main results

* `PLBlob.SystemOfFields.strict_of_forall_exists_restricts`: if all fields on boundaries restrict to
  all parts, as continuous maps to a space do, the system of fields is strict.
-/

namespace PLBlob.SystemOfFields

/-- If all fields on boundaries restrict to all parts, as continuous maps to a space do, **the system
of fields is strict**: a field on a boundary restricts to a part only together with the rest. -/
theorem strict_of_forall_exists_restricts {n : ℕ} {S : SystemOfFields n}
    (hS : ∀ {k : ℕ} {X : Manifold (k + 1)} {R : Manifold k} {r : R → X.boundary}, IsPL r →
      Function.Injective r → ∀ b : S.Field X.boundary, ∃ c, S.Restricts r b c) :
    S.IsStrict := by
  intro k X Y f hf hf' b y _
  obtain ⟨p, rfl, -⟩ := BoundaryPart.existsUnique_incl_eq hf hf'
  exact ⟨p.rest, p.restIncl, p.isPL_restIncl, p.restIncl_injective, p.range_restIncl,
    hS p.isPL_restIncl p.restIncl_injective b⟩

end PLBlob.SystemOfFields
