/-
The category of coloured ribbon graphs is the category of isotopy classes of coloured ribbon graphs
in the strip.
-/
import Canon.Lemmas.RibbonDiagram.GraphClasses
import Canon.Lemmas.RibbonDiagram.StripOperations

/-!
# The category of coloured ribbon graphs in `ℝ² × [0, 1]`

The morphisms of the category `RibbonDiagramB.GraphCat C` are classes of expressions in elementary
ribbon graphs under moves.  They are the isotopy classes of `C`-coloured ribbon graphs in the strip
`ℝ² × [0, 1]`, whose coupons may lie in any position, also during an isotopy.

## Main results

* `RibbonDiagramB.GraphCat.exists_homEquiv_stripClasses`: between any two rows the morphisms are the
  isotopy classes of the ribbon graphs in the strip with these ends, with stacks as composites and
  juxtapositions as tensor products.
* `RibbonGraphB.StripGraph.exists_stack`, `RibbonGraphB.StripGraph.exists_juxtaposition`: there are
  stacks and juxtapositions.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open CompactFamily (IsIsotopy)

universe v u

noncomputable section

namespace RibbonGraphB.StripGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- A figure that a motion carries to a diagram over the square is that of a graph in the strip. -/
theorem exists_figure_eq {K : Set (ℝ × ℝ × ℝ)} {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : IsIsotopy K G) (hK : K ⊆ inner) {S₁ : Diagram A B} {T : Figure C}
    (h : S₁.figure = T.map (G 1)) : ∃ S : StripGraph A B, S.figure = T := by
  have hm := IsMap.of_isIsotopy hG.inverse hK 1
  refine ⟨S₁.toStripGraph.map hm, (figure_map _ hm).trans ?_⟩
  rw [Diagram.figure_toStripGraph, h, Figure.map_map
    ((hG.contDiff_apply 1).differentiable (by simp)) hm.differentiable]
  exact (congrArg T.map (funext (Function.leftInverse_invFun (hG.bijective 1).1))).trans
    (Figure.map_id T)

/-- **Stacks.** A graph in the strip can be stacked on another one: the heights of each of the two
are halved. -/
theorem exists_stack (D : StripGraph A B) (E : StripGraph B B') : ∃ S : StripGraph A B',
    S.figure = D.figure.map (squeeze false) ⊔ E.figure.map (squeeze true) := by
  obtain ⟨D₁, hD⟩ := D.exists_isUpright
  obtain ⟨E₁, hE⟩ := E.exists_isUpright
  obtain ⟨S₁, h₁⟩ := D₁.exists_isStack E₁
  obtain ⟨K, G, hG, hK, h⟩ := exists_isIsotopy_stack hD hE h₁
  exact exists_figure_eq hG hK h

/-- **Juxtapositions.** Two graphs over the open square can be put side by side. -/
theorem exists_juxtaposition (D : StripGraph A B) (E : StripGraph A' B')
    (hD : ∀ p ∈ D.support, p ∈ inner → p ∈ openCube)
    (hE : ∀ p ∈ E.support, p ∈ inner → p ∈ openCube) :
    ∃ S : StripGraph (A.tensor A') (B.tensor B'),
      S.figure = D.figure.map (Block.tube fun _ => Block.lHalf) ⊔
        E.figure.map (Block.tube fun _ => Block.rHalf) := by
  obtain ⟨D₁, K, G, hG, hK, h⟩ := D.exists_isIsotopy_openCube hD
  obtain ⟨E₁, K', G', hG', hK', h'⟩ := E.exists_isIsotopy_openCube hE
  obtain ⟨S₁, h₁⟩ := D₁.exists_isTensor E₁
  obtain ⟨L, H, hH, hL, hS⟩ := exists_isIsotopy_tensor hD hE hG hK h hG' hK' h' h₁
  exact exists_figure_eq hH hL hS

end RibbonGraphB.StripGraph

namespace RibbonDiagramB.GraphCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The morphisms of the category of coloured ribbon graphs are the isotopy classes of coloured
ribbon graphs in `ℝ² × [0, 1]`.** For all rows `X` and `Y` of signed colours the morphisms `X ⟶ Y`
correspond one to one to the `C`-coloured ribbon graphs in the strip with the ends `X` below and `Y`
above, up to isotopy. The coupons of these graphs may lie in any position.

* The class of an expression goes to the class of every ribbon graph that it draws.
* Composites are stacks: the heights of the first graph are retracted to `[0, 1/2]` and those of the
  second one to `[1/2, 1]`.
* Tensor products are graphs side by side: two graphs over the open unit square are retracted to its
  two halves. -/
theorem exists_homEquiv_stripClasses :
    ∃ e : ∀ X Y : GraphCat C, (X ⟶ Y) ≃
        Quot fun D E : StripGraph (boundary X) (boundary Y) => D.IsIsotopic E,
      (∀ (X Y : GraphCat C) (T : RibbonDiagramB C X Y) (E : StripGraph (boundary X) (boundary Y)),
        E.figure = T.figure → e X Y (homMk T) = Quot.mk _ E) ∧
      (∀ (X Y Z : GraphCat C) (f : X ⟶ Y) (g : Y ⟶ Z) (D : StripGraph (boundary X) (boundary Y))
        (E : StripGraph (boundary Y) (boundary Z)) (S : StripGraph (boundary X) (boundary Z)),
        e X Y f = Quot.mk _ D → e Y Z g = Quot.mk _ E →
          S.figure = D.figure.map (squeeze false) ⊔ E.figure.map (squeeze true) →
          e X Z (f ≫ g) = Quot.mk _ S) ∧
      ∀ (X Y X' Y' : GraphCat C) (f : X ⟶ Y) (g : X' ⟶ Y')
        (D : StripGraph (boundary X) (boundary Y)) (E : StripGraph (boundary X') (boundary Y'))
        (S : StripGraph (boundary (X ⊗ X')) (boundary (Y ⊗ Y'))),
        e X Y f = Quot.mk _ D → e X' Y' g = Quot.mk _ E →
          (∀ p ∈ D.support ∪ E.support, p.2.2 ∈ Ioo (0 : ℝ) 1 → p ∈ openCube) →
          S.figure = D.figure.map (Block.tube fun _ => Block.lHalf) ⊔
            E.figure.map (Block.tube fun _ => Block.rHalf) →
          e (X ⊗ X') (Y ⊗ Y') (monoidalCategory.tensorHom f g) = Quot.mk _ S := by
  obtain ⟨e, h1, h2, h3⟩ := exists_homEquiv_isotopyClasses (C := C)
  have key : ∀ {X Y : GraphCat C} {f : X ⟶ Y} {D : StripGraph (boundary X) (boundary Y)}
      {D₁ : Diagram (boundary X) (boundary Y)}, D.IsUpright D₁ →
      (StripGraph.classEquiv _ _ (e X Y f) = Quot.mk _ D ↔ e X Y f = Quot.mk _ D₁) :=
    fun h => by rw [← h.classEquiv_mk, EmbeddingLike.apply_eq_iff_eq]
  refine ⟨fun X Y => (e X Y).trans (StripGraph.classEquiv _ _), fun X Y T E hE => ?_,
    fun X Y Z f g D E S hD hE hS => ?_, fun X Y X' Y' f g D E S hD hE hc hS => ?_⟩
  · obtain ⟨D, hD⟩ := isDrawn T
    refine (congrArg _ (h1 X Y T D hD)).trans (Quot.sound (.rel _ _ (.inl ?_)))
    exact hD.trans hE.symm
  · obtain ⟨D₁, hD₁⟩ := D.exists_isUpright
    obtain ⟨E₁, hE₁⟩ := E.exists_isUpright
    obtain ⟨S₁, h₁⟩ := D₁.exists_isStack E₁
    obtain ⟨K, G, hG, hK, h⟩ := StripGraph.exists_isIsotopy_stack hD₁ hE₁ h₁
    exact (key ⟨K, G, hG, hK, hS ▸ h⟩).2
      (h2 X Y Z f g D₁ E₁ S₁ ((key hD₁).1 hD) ((key hE₁).1 hE) h₁)
  · obtain ⟨D₁, K, G, hG, hK, hD₁⟩ := D.exists_isIsotopy_openCube fun p hp => hc p (.inl hp)
    obtain ⟨E₁, K', G', hG', hK', hE₁⟩ := E.exists_isIsotopy_openCube fun p hp => hc p (.inr hp)
    obtain ⟨S₁, h₁⟩ := D₁.exists_isTensor E₁
    obtain ⟨L, H, hH, hL, h⟩ := StripGraph.exists_isIsotopy_tensor (fun p hp => hc p (.inl hp))
      (fun p hp => hc p (.inr hp)) hG hK hD₁ hG' hK' hE₁ h₁
    exact (key ⟨L, H, hH, hL, hS ▸ h⟩).2 (h3 X Y X' Y' f g D₁ E₁ S₁
      ((key ⟨K, G, hG, fun p hp => (hK hp).2, hD₁⟩).1 hD)
      ((key ⟨K', G', hG', fun p hp => (hK' hp).2, hE₁⟩).1 hE) h₁)

end RibbonDiagramB.GraphCat

end
