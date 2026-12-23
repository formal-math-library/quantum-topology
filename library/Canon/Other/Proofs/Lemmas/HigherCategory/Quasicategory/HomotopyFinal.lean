import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation

/-!
# Homotopy final functors

A functor all whose categories of structured arrows have contractible nerves is homotopy final:
restriction along its nerve preserves and reflects colimit cocones in quasicategories.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd)

universe u

namespace SSet.coconeSpace_o

/-- A functor with contractible categories of structured arrows preserves and reflects colimit
cocones in quasicategories. -/
theorem isColimitCocone_reindex_final {K L : Type} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    {X : SSet.{u}} [Quasicategory X]
    {F : uliftFunctor.{u, 0}.obj (nerve L) ⟶ X}
    {z : X _⦋0⦌} (H : Homotopy F (const z))
    (H' : Homotopy (uliftFunctor.{u, 0}.map (nerveMap Φ) ≫ F) (const z))
    (h : H'.h = uliftFunctor.{u, 0}.map (nerveMap Φ) ▷ Δ[1] ≫ H.h) :
    IsColimitCocone_o (ofHomotopy H') ↔ IsColimitCocone_o (ofHomotopy H) := by
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := exists_finalFactorisation Φ hΦ
  let U := uliftFunctor.{u, 0}
  have hi' := rightAnodyne_uliftFunctor_map.{u} hi
  have hs' := rightAnodyne_uliftFunctor_map.{u} hs
  have : Mono (U.map i) := rightAnodyne_le_monomorphisms _ hi'
  have : Mono (U.map s) := rightAnodyne_le_monomorphisms _ hs'
  have hip' : U.map i ≫ U.map p = U.map (nerveMap Φ) := by rw [← U.map_comp, hip]
  have hsp' : U.map s ≫ U.map p = 𝟙 _ := by rw [← U.map_comp, hsp, U.map_id]
  let η := (reindex (U.map p) F).app _ (ofHomotopy H)
  have h₁ : IsColimitCocone_o ((reindex (U.map i) (U.map p ≫ F)).app _ η) ↔
      IsColimitCocone_o (ofHomotopy H') := by
    refine isColimitCocone_congr (by rw [reassoc_of% hip']) rfl ?_
    change (U.map i ▷ _) ▷ Δ[1] ≫ (U.map p ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ H.h =
      fst _ _ ▷ Δ[1] ≫ H'.h
    rw [h, ← comp_whiskerRight_assoc, ← comp_whiskerRight, hip', ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, CartesianMonoidalCategory.whiskerRight_fst]
  have h₂ : IsColimitCocone_o ((reindex (U.map s) (U.map p ≫ F)).app _ η) ↔
      IsColimitCocone_o (ofHomotopy H) := by
    refine isColimitCocone_congr (by rw [reassoc_of% hsp']) rfl ?_
    change (U.map s ▷ _) ▷ Δ[1] ≫ (U.map p ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ H.h =
      fst _ _ ▷ Δ[1] ≫ H.h
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, hsp', id_whiskerRight, id_whiskerRight,
      Category.id_comp]
  rw [← h₁, ← h₂, isColimitCocone_reindex_rightAnodyne _ hi',
    isColimitCocone_reindex_rightAnodyne _ hs']

end SSet.coconeSpace_o
