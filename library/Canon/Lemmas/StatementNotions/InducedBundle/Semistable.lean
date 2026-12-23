import Canon.Lemmas.StatementNotions.InducedBundle.FieldExtension
import Canon.Lemmas.StatementNotions.InducedBundle.Inverse
import Canon.StatementNotions.InducedBundle

/-!
# Semistable bundles and isomorphisms of structure groups

An isomorphism of structure groups carries reductions to parabolic subgroups to such reductions, so
a family of bundles is semistable exactly if the one induced along the isomorphism is.

## Main results

* `StatementNotions.isSemistable_inducedBundle_iff`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard

namespace StatementNotions

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {C : Over (Spec (CommRingCat.of k))}
  [IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  (φ : (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)) ⟶
    (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) [IsMonHom φ] [IsIso φ]
  {a : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))}

/-- A family of bundles is semistable if the one induced along an isomorphism is. -/
theorem isSemistable_of_inducedBundle (h : ((inducedBundle C φ).obj a).IsSemistable) :
    a.IsSemistable := by
  intro K _ _ _ _ s _ P hP
  obtain ⟨P₁, hP₁, h₁⟩ := exists_isInverseImage_isSemistable_imp φ hP (toInducedAlong φ a.torsor)
    (toInducedAlong_proj φ a.torsor) (act_toInducedAlong φ a.torsor)
  exact h₁ _ (h K s P₁ hP₁)

variable [IsAffineHom ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))).hom]

/-- **A family of bundles is semistable exactly if the one induced along an isomorphism is.** -/
theorem isSemistable_inducedBundle_iff :
    ((inducedBundle C φ).obj a).IsSemistable ↔ a.IsSemistable := by
  refine ⟨isSemistable_of_inducedBundle φ, fun h => ?_⟩
  have : IsMonHom (asIso φ).hom := ‹IsMonHom φ›
  have : IsMonHom (inv φ) := inferInstanceAs (IsMonHom (asIso φ).inv)
  refine isSemistable_of_inducedBundle (inv φ) fun K _ _ _ _ s _ P hP => ?_
  obtain ⟨e, -⟩ := exists_iso_inducedBundle_comp (C := C) (IsIso.hom_inv_id φ)
  refine h K (s ≫ (e.inv.app a).base) P ?_
  rw [MonoidalCategory.whiskerLeft_comp, Over.comp_left]
  exact hP.comp (e.inv.app a).map

end StatementNotions
