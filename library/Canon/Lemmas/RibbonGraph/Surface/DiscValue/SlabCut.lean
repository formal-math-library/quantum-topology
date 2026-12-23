/-
Cutting diagrams over the square at two heights below and above the part in which they differ,
after Cooke, Excision of skein categories and factorisation homology, Definition 1.8.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Pieces
import Canon.Lemmas.RibbonGraph.Surface.SquareHom

/-!
# Cutting a slab out of diagrams over the square

Let diagrams over the square be isomorphic, over the open square of the plane, to diagrams with
common cuts at two heights, common sections there and the same slabs below the lower and above
the upper height. Then their morphisms are composites of one morphism below, the morphisms of
the slabs between the two heights, and one morphism above.

* `RibbonGraphB.Diagram.exists_stackHom_of_slab`: the statement above.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Cutting out a slab.** The morphisms of diagrams over the square that are isomorphic over the
open square to diagrams with the same slabs below `a` and above `b` are the composites of the
morphisms of their slabs between `a` and `b` with one morphism below and one above. -/
theorem Diagram.exists_stackHom_of_slab (k : Type w) [CommRing k] {A B : Boundary C} {n : ℕ}
    (T : Fin n → Diagram A B) (T' : Fin n → SurfaceDiagram openSquareOpens A.toSurface B.toSurface)
    (hiso : ∀ i, (T i).toSurface.Isomorphic (T' i)) (i₀ : Fin n) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) {X' Y' : Boundary C}
    (hcuta : ∀ i, (T' i).IsCut a) (hcutb : ∀ i, (T' i).IsCut b)
    (hX : ∀ i, X'.toSurface.IsSection (T' i).figure a)
    (hY : ∀ i, Y'.toSurface.IsSection (T' i).figure b)
    (hlow : ∀ i j, (T' i).figure.slabPart 0 a = (T' j).figure.slabPart 0 a)
    (hhigh : ∀ i j, (T' i).figure.slabPart b 1 = (T' j).figure.slabPart b 1) :
    ∃ (p : RibbonCat.Hom k A X') (q : RibbonCat.Hom k Y' B) (S : Fin n → Diagram X' Y'),
      (∀ i, (S i).figure.toSurface = (T' i).figure.slabPart a b) ∧
      ∀ i, (T i).toHom k =
        RibbonCat.stackHom k p (RibbonCat.stackHom k ((S i).toHom k) q) := by
  have hW : ∀ i, ∀ {I : Set ℝ}, ∀ x ∈ (T' i).support, x.2 ∈ I → x.1 ∈ openSquareOpens :=
    fun i _ x hx _ => (T' i).fst_mem_of_mem_support hx
  obtain ⟨P, hP⟩ := (T' i₀).exists_figure_eq_slabPart ((T' i₀).isCut_level false) (hcuta i₀)
    le_rfl ha (hab.le.trans hb.le) (hW i₀) ((T' i₀).isSection_level false) (hX i₀)
  obtain ⟨Q, hQ⟩ := (T' i₀).exists_figure_eq_slabPart (hcutb i₀) ((T' i₀).isCut_level true)
    (ha.le.trans hab.le) hb le_rfl (hW i₀) (hY i₀) ((T' i₀).isSection_level true)
  choose S₀ hS₀ using fun i => (T' i).exists_figure_eq_slabPart (hcuta i) (hcutb i) ha.le hab
    hb.le (hW i) (hX i) (hY i)
  choose R hR using fun i => (T' i).exists_figure_eq_slabPart (hcuta i)
    ((T' i).isCut_level true) ha.le (hab.trans hb) le_rfl (hW i) (hX i)
    ((T' i).isSection_level true)
  obtain ⟨P', rfl⟩ := Diagram.surfaceEquiv.surjective P
  obtain ⟨Q', rfl⟩ := Diagram.surfaceEquiv.surjective Q
  choose S hS using fun i => Diagram.surfaceEquiv.surjective (S₀ i)
  have hS' i : (S i).toSurface = S₀ i := hS i
  refine ⟨_, _, S, fun i => ?_, fun i => toHom_eq_of_toSurface k (p := P'.toSurface.toHom k)
    (q := Q'.toSurface.toHom k) ?_⟩
  · rw [← Diagram.figure_toSurface, ← hS₀ i, hS']
  refine (SurfaceRibbonCat.toHom_eq_of_isomorphic k (hiso i)).trans (Eq.symm ?_)
  have hPi : P'.toSurface.figure = (T' i).figure.slabPart 0 a := hP.trans (hlow i₀ i)
  have hQi : Q'.toSurface.figure = (T' i).figure.slabPart b 1 := hQ.trans (hhigh i₀ i)
  rw [hS', SurfaceRibbonCat.toHom_comp_of_slabPart (S := T' i) k hab hb (hS₀ i) hQi (hR i)]
  exact SurfaceRibbonCat.toHom_comp_of_slabPart (S := T' i) k ha (hab.trans hb) hPi (hR i)
    (T' i).slabPart_figure.symm

end RibbonGraphB

end
