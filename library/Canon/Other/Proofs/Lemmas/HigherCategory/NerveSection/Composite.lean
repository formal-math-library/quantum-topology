import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Sections on composable arrows

The values of a section over the nerve of a functor at two composable arrows and at their composite
form a triangle, once the first is pushed to the last object, so of those carried to equivalences
two determine the third.

## Main results

* `Canon.NerveSection.isEquivalenceEdge_comp_iff_of_left`
* `Canon.NerveSection.isEquivalenceEdge_comp_iff_of_right`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.NerveSection

variable {I D : Type} [SmallCategory I] [SmallCategory D] {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- The value of a section at an arrow. -/
abbrev arrowValue (t : NerveSection (nerveMap G) F) {a b : D} (f : a ⟶ b) :
    (F.obj (G.obj b)) _⦋1⦌ :=
  t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f)

theorem exists_triangle (t : NerveSection (nerveMap G) F) {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    ∃ w : (F.obj (G.obj c)) _⦋2⦌,
      (F.obj (G.obj c)).δ 0 w = t.arrowValue g ∧
      (F.obj (G.obj c)).δ 1 w = t.arrowValue (f ≫ g) ∧
      (F.obj (G.obj c)).δ 2 w = (F.map (G.map g)).app _ (t.arrowValue f) := by
  let x : (nerve D).obj (op ⦋2⦌) := ComposableArrows.mk₂ f g
  have face : ∀ (j : Fin 3) (y : (nerve D).obj (op ⦋1⦌)) (_ : (nerve D).δ j x = y)
      (α : (chain (nerveMap G) y).right ⟶ G.obj c)
      (_ : ∀ e, lastHom (nerveMap G) (SimplexCategory.δ j).op x = eqToHom e ≫ α),
      (F.obj (G.obj c)).δ j (t.app x) = (F.map α).app _ (t.app y) := fun j y h α hα ↦
    (t.compat (SimplexCategory.δ j).op x).symm.trans (map_app_congr t h _ α (hα _))
  refine ⟨t.app x, ?_, ?_, ?_⟩
  · refine (face 0 (ComposableArrows.mk₁ g) (ComposableArrows.ext₁ rfl rfl ?_) (𝟙 _)
      fun e ↦ ?_).trans ?_
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg (eqToHom e ≫ ·) ?_
      exact G.map_id c
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _
  · refine (face 1 (ComposableArrows.mk₁ (f ≫ g)) (ComposableArrows.ext₁ rfl rfl ?_) (𝟙 _)
      fun e ↦ ?_).trans ?_
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine congrArg (eqToHom e ≫ ·) ?_
      exact G.map_id c
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _
  · refine face 2 (ComposableArrows.mk₁ f) (ComposableArrows.ext₁ rfl rfl ?_) (G.map g)
      fun e ↦ ?_
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact congrArg (eqToHom e ≫ ·) rfl

variable (hF : ∀ i, SSet.Quasicategory (F.obj i)) (t : NerveSection (nerveMap G) F) {a b c : D}
  (f : a ⟶ b) (g : b ⟶ c)

include hF in
/-- After an arrow carried to an equivalence the composite is carried to one exactly when the
second arrow is. -/
theorem isEquivalenceEdge_comp_iff_of_left
    (hf : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue f))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue g)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (f ≫ g))) := by
  have := hF (G.obj c)
  obtain ⟨w, h₀, h₁, h₂⟩ := exists_triangle t f g
  rw [← h₀, ← h₁]
  exact isEquivalenceEdge_triangle_left w (h₂ ▸ SSet.isEquivalenceEdge_mk'_app hf _)

include hF in
/-- Before an arrow carried to an equivalence the composite is carried to one exactly when the
first arrow is after it is pushed. -/
theorem isEquivalenceEdge_comp_iff_of_right
    (hg : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue g))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (G.map g)).app _ (t.arrowValue f))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (f ≫ g))) := by
  have := hF (G.obj c)
  obtain ⟨w, h₀, h₁, h₂⟩ := exists_triangle t f g
  rw [← h₁, ← h₂]
  exact isEquivalenceEdge_triangle w (h₀ ▸ hg)

end Canon.NerveSection
