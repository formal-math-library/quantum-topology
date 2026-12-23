import Canon.Lemmas.SharedLemmasB.Proofs.NondegenerateSpherical
import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Other.Proofs.Lemmas.StateSum.Resolution

/-!
# The trace as a linear form

Some proofs use `Canon.StateSum.traceScalar`, the trace of the endomorphisms of an object of a
finite semisimple spherical category as a linear form. It is the official form
`StateSum.sphericalTrace`, which exists on every additive spherical category.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- **The trace as a linear form.** Let `C` be a finite semisimple spherical category in the sense
of the proofs, and give it the official pivotal structure with the same isomorphisms `X ≅ Xᘁᘁ`.
Then `C` is additive spherical in the official sense, and for every object the linear form
`Canon.StateSum.traceScalar` is the official trace. -/
theorem traceScalar_eq_sphericalTrace [P : Canon.PivotalCategory C]
    [Canon.IsFiniteSemisimpleSpherical k C] :
    letI := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
    ∃ _ : CategoryTheory.IsAdditiveSpherical k C,
      ∀ X : C, Canon.StateSum.traceScalar k X = StateSum.sphericalTrace k X := by
  let _ := (SharedLemmasB.Spherical.pivotalEquiv C).symm P
  have hp (X : C) : Canon.PivotalCategory.pivotalIso X = PivotalCategoryB.pivotalIso X := rfl
  have h : CategoryTheory.IsAdditiveSpherical k C :=
    (SharedLemmasB.NondegenerateSpherical.isAdditiveSpherical_iff hp).1 inferInstance
  exact ⟨h, fun _ => LinearMap.ext fun f => StateSum.endScalar_catTrace_eq_sphericalTrace hp f⟩

end Published3.Links
