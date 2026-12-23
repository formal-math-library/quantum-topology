import Canon.Other.Proofs.HigherCategory.Quasicategory.SectionFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# Functors of relative nerves keep the equivalences among the values of a section

A functor preserving coCartesian edges carries an edge of a section whose component is an
equivalence to one of the same kind.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

/-- If the component of a section at an edge is an equivalence, so is that of its image under a
functor of relative nerves. -/
theorem NerveSection.isEquivalenceEdge_mapFunctor_app (s : NerveSection p F)
    (Φ : (RelativeNerve.functorSpace F G) _⦋0⦌) (e : X _⦋1⦌)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((s.mapFunctor Φ).app (m := op ⦋1⦌) e)) := by
  have hx : X.map (RelativeNerve.initialSegment (Fin.last 1)).op e = e := X.map_id_apply _ e
  have h₁ : RelativeNerve.IsCocartesianEdge
      (show (relativeNerve F) _⦋1⦌ from RelativeNerve.ofSectionApp s e) := by
    have hpush : ∀ (y : X _⦋1⦌) (_ : y = e) {c : I} (a : (NerveSection.chain p y).right ⟶ c),
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map a).app _ (s.app (m := op ⦋1⦌) y))) := by
      rintro y rfl c a
      exact SSet.isEquivalenceEdge_mk'_app he (F.map a)
    exact hpush _ hx _
  have h₂ := Φ.cocartesian (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
    (RelativeNerve.ofSectionApp s e) h₁
  have hv : (SSet.stdSimplex.obj (op (⦋0⦌ : SimplexCategory)).unop).map (SimplexCategory.σ 0).op
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [hv] at h₂
  exact SSet.isEquivalenceEdge_mk'_app h₂ (G.map (eqToHom _))

end Canon
