import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite

/-!
# Values of sections at isomorphisms

A section with values in quasicategories sends identities to equivalences, and so every
isomorphism: with its inverse it makes two triangles whose composites are identities.

## Main results

* `Canon.NerveSection.isEquivalenceEdge_arrowValue_of_isIso`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.NerveSection

variable {I D : Type} [SmallCategory I] [SmallCategory D] {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- A section sends an identity to an equivalence. -/
theorem isEquivalenceEdge_arrowValue_id (t : NerveSection (nerveMap G) F) (a : D) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (𝟙 a))) := by
  have h : (nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ a) =
      ComposableArrows.mk₁ (𝟙 a) :=
    ComposableArrows.ext₁ rfl rfl
      (((ComposableArrows.mk₀ a).map_id 0).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have key : ∀ {x y : ComposableArrows D 1}, x = y →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) x)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) y)) := by
    rintro x _ rfl hx
    exact hx
  exact key h (t.isEquivalenceEdge_app_degenerate (ComposableArrows.mk₀ a : (nerve D) _⦋0⦌))

/-- A section with values in quasicategories sends an isomorphism to an equivalence. -/
theorem isEquivalenceEdge_arrowValue_of_isIso (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (t : NerveSection (nerveMap G) F) {a b : D} (f : a ⟶ b) [IsIso f] :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue f)) := by
  have := hF (G.obj b)
  obtain ⟨w, h₀, h₁, -⟩ := t.exists_triangle f (inv f)
  obtain ⟨w', h₀', h₁', h₂'⟩ := t.exists_triangle (inv f) f
  rw [← h₀']
  refine isEquivalenceEdge_twoOutOfSix ((F.map (G.map f)).app _ w) w' ?_ ?_ ?_
  · rw [h₂', ← h₀]
    exact (NatTrans.naturality_apply (F.map (G.map f)) (SimplexCategory.δ 0).op w).symm
  · have h : (F.obj (G.obj b)).δ 1 ((F.map (G.map f)).app _ w) =
        (F.map (G.map f)).app _ (t.arrowValue (𝟙 a)) := by
      rw [← IsIso.hom_inv_id f, ← h₁]
      exact (NatTrans.naturality_apply (F.map (G.map f)) (SimplexCategory.δ 1).op w).symm
    rw [h]
    exact SSet.isEquivalenceEdge_mk'_app (t.isEquivalenceEdge_arrowValue_id a) _
  · rw [h₁', IsIso.inv_hom_id]
    exact t.isEquivalenceEdge_arrowValue_id b

end Canon.NerveSection
