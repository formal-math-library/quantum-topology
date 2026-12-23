import Canon.ClassicalLanglands.Bun

/-!
# Isomorphisms of families of torsors

A morphism of families of torsors is cartesian, so it is an isomorphism as soon as its map of test
schemes is one.

## Main results

* `StatementNotions.isIso_of_isIso_base`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace StatementNotions

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G]

/-- A morphism of families of torsors over an isomorphism of test schemes is an isomorphism. -/
theorem isIso_of_isIso_base {a b : Bun C G} (f : a ⟶ b) (h : IsIso f.base) : IsIso f := by
  have hf : IsIso f.map.hom := IsPullback.isIso_fst_of_isIso f.map.isPullback inferInstance
  have hw : inv f.map.hom ≫ a.torsor.proj = b.torsor.proj ≫ (C ◁ inv f.base) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, f.map.isPullback.w, Category.assoc,
      ← whiskerLeft_comp, IsIso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  refine ⟨⟨inv f.base, ⟨inv f.map.hom, IsPullback.of_horiz_isIso ⟨hw⟩, ?_⟩⟩, ?_, ?_⟩
  · rw [IsIso.comp_inv_eq, Category.assoc, f.map.act_hom, comp_lift_assoc]
    simp
  · exact Bun.Hom.ext' (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
  · exact Bun.Hom.ext' (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)

end StatementNotions
