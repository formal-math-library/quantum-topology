import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CobarResolution

/-!
# Coherent weak equivalences and the values on arrows

A homotopy coherent transformation that is a weak equivalence at every object is represented by two
natural ones, through the cobar resolution.  So an arrow goes to a weak equivalence in both diagrams
or in neither.

## Main results

* `Supplements.transpose_eval`: the components, read on the transpose.
* `Supplements.isWeakEquivalence_map_of_component`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {D : Type} [SmallCategory D] {F H : D ⥤ SSet.{0}}

/-- The component of a coherent transformation is the transpose followed by evaluation at the
identity. -/
theorem transpose_eval (φ : (coherentNat F H) _⦋0⦌) (d : D) :
    (cobar.transpose φ).app d ≫ cobar.eval H d = coherentNat.component φ d := by
  ext L x
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app L) (Prod.ext ?_
    (Prod.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))))
  change (F.map (𝟙 d)).app L
      ((SSet.yonedaEquiv.symm x).app L (SSet.stdSimplex.objEquiv.symm (𝟙 L.unop))) = x
  rw [F.map_id]
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- The values of the cobar resolution on an arrow are those of the diagram, up to weak
equivalence. -/
theorem isWeakEquivalence_cobar_map {d d' : D} {f : d ⟶ d'} (hf : IsWeakEquivalence (H.map f)) :
    IsWeakEquivalence ((cobar H).map f) := by
  refine .of_comp_left (cobar.isWeakEquivalence_unit_app H d) ?_
  rw [← (cobar.unit H).naturality f]
  exact hf.comp (cobar.isWeakEquivalence_unit_app H d')

/-- If two diagrams are joined by a coherent transformation that is a weak equivalence at every
object, then an arrow that goes to a weak equivalence in the second does so in the first. -/
theorem isWeakEquivalence_map_of_component {φ : (coherentNat F H) _⦋0⦌}
    (hφ : ∀ d, IsWeakEquivalence (coherentNat.component φ d)) {d d' : D} {f : d ⟶ d'}
    (hf : IsWeakEquivalence (H.map f)) : IsWeakEquivalence (F.map f) := by
  have h (d : D) : IsWeakEquivalence ((cobar.transpose φ).app d) :=
    (cobar.isWeakEquivalence_eval H d).of_comp_right ((transpose_eval φ d).symm ▸ hφ d)
  refine (h d').of_comp_right ?_
  rw [(cobar.transpose φ).naturality f]
  exact (h d).comp (isWeakEquivalence_cobar_map hf)

end Supplements
