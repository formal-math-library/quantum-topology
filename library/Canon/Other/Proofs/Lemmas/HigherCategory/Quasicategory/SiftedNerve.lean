import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal

/-!
# Nerves with homotopy final diagonal are sifted

In any universe the nerve of a functor with contractible categories of structured arrows is
cofinal, so the nerve of a category is sifted when its diagonal is such a functor.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.3 and Lemma 5.5.8.4.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {C : SSet.{u}}

/-- The nerve, in any universe, of a functor with contractible categories of structured arrows,
followed by an isomorphism, is cofinal. -/
theorem isCofinal_uliftFunctor_nerveMap_comp {K L : Type} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    (e : uliftFunctor.{u, 0}.obj (nerve L) ⟶ C) [IsIso e] :
    IsCofinal (uliftFunctor.{u, 0}.map (nerveMap Φ) ≫ e) := by
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := exists_finalFactorisation Φ hΦ
  refine isCofinal_of_factorisation (q := uliftFunctor.{u, 0}.map p ≫ e)
    (t := inv e ≫ uliftFunctor.{u, 0}.map s) (rightAnodyne_uliftFunctor_map.{u} hi)
    ((rightAnodyne.cancel_left_of_respectsIso _ _).2 (rightAnodyne_uliftFunctor_map.{u} hs)) ?_ ?_
  · rw [Category.assoc, ← Functor.map_comp_assoc, hsp, CategoryTheory.Functor.map_id,
      Category.id_comp, IsIso.inv_hom_id]
  · rw [← Category.assoc, ← Functor.map_comp, hip]

/-- The nerve of a category with homotopy final diagonal is sifted. -/
theorem isSifted_uliftFunctor_nerve (J : Type) [SmallCategory J] [Nonempty J]
    (hJ : ∀ l : J × J,
      Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag J))))) :
    IsSifted_o (uliftFunctor.{u, 0}.obj (nerve J)) := by
  refine ⟨⟨⟨nerveEquiv.symm (Classical.arbitrary J)⟩⟩, ?_⟩
  have h : lift (𝟙 (uliftFunctor.{u, 0}.obj (nerve J))) (𝟙 _) =
      uliftFunctor.{u, 0}.map (nerveMap (Functor.diag J)) ≫ nerveProdHom.{u} J J := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [h]
  exact isCofinal_uliftFunctor_nerveMap_comp _ hJ _

end SSet
