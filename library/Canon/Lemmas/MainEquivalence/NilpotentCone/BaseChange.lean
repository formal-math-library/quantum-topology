import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts

/-!
# Inverse images of local systems with a given algebra

The inverse image of a local system along a map of algebras, as a local system over the target of
the map itself.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_baseChange`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

namespace ClassicalLanglands.LocalSystemPoint

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **A local system has an inverse image over the target of each map of algebras.** -/
theorem exists_baseChange (A : LocalSystemPoint X G) {S : CommAlgCat.{u} k}
    (f : A.toBunPoint.algebra ⟶ S) :
    ∃ (P : SchemeTorsor G (X ⊗ (algSpec k).obj (op S))) (C : P.ConnectionAlongFst)
      (m : A ⟶ ⟨⟨S, P⟩, C⟩), m.toBunHom.map = f := by
  obtain ⟨⟨⟨S', P⟩, C⟩, m, hm⟩ := A.exists_lift f
  obtain rfl : S' = S := IsHomLift.codomain_eq (toAlgebra X G) f m
  exact ⟨P, C, m, ((IsHomLift.fac (toAlgebra X G) f m).trans
    ((Category.id_comp _).trans (Category.comp_id _))).symm⟩

end ClassicalLanglands.LocalSystemPoint

end
