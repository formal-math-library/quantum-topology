/-
Lemmas on the ribbon diagrams of a surface that may have a boundary.
-/
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.Lemmas.RibbonGraph.Surface.SpaceIsotopic
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.RibbonGraph.Surface.Bordered

/-!
# Ribbon diagrams in a subset of a surface

The diagrams of a surface with boundary, given as a set `S` in a surface `M` without boundary,
form a stack system. Diagrams over an open set inside `S` that motions of space join are isomorphic
diagrams of `S`.

## Main results

* `RibbonGraphB.inSystem`: the stack system.
* `RibbonGraphB.SurfaceDiagram.SpaceIsotopic.toIn`: motions of space over an open set inside `S` are
  isotopies of diagrams of `S`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}

/-- The stack system of the diagrams of the surface `S`. -/
abbrev inSystem (S : Set M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : StackSystem where
  Obj := BoundaryIn S C
  Dia := fun X Y => DiagramIn X Y
  Iso := DiagramIn.Isomorphic
  IsStack := fun F G H => SurfaceDiagram.IsStack F.1 G.1 H.1
  IsUnit := fun E => SurfaceDiagram.IsVertical E.1

/-- The relations of the category of ribbon diagrams of `S` are those of its stack system. -/
theorem inSystem_rel (S : Set M) : (inSystem S C).Rel = ribbonRelIn S C :=
  rfl

/-- The points of a diagram with a given image figure are the images of the points. -/
theorem SurfaceDiagram.support_eq_image_of_figure_eq {U : Opens M}
    {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T : SurfaceDiagram U A B}
    {E : SurfaceDiagram U A' B'} {G : M × ℝ → M × ℝ} (h : E.figure = T.figure.mapSpace G) :
    E.support = G '' T.support := by
  rw [E.support_eq_figure, T.support_eq_figure, h, SurfaceFigure.points_mapSpace]

namespace DiagramIn

variable {X Y : BoundaryIn S C}

/-- Every stage of an isotopy of diagrams of `S` lies over `S`. -/
theorem IsIsotopy.image_subset {H : ℝ → M × ℝ → M × ℝ} {T T' : DiagramIn X Y}
    (h : IsIsotopy H T T') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    H t '' T.1.support ⊆ S ×ˢ (univ : Set ℝ) := by
  obtain ⟨-, E, hE⟩ := h.2.2.2.1 t ht
  rw [← SurfaceDiagram.support_eq_image_of_figure_eq hE]
  exact E.2

end DiagramIn

omit [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The interior of a set at heights in `[0, 1]` is at heights in `(0, 1)`. -/
theorem interior_subset_heights {P : Set M} {K : Set (M × ℝ)} (hK : K ⊆ P ×ˢ Icc (0 : ℝ) 1) :
    interior K ⊆ (univ : Set M) ×ˢ Ioo (0 : ℝ) 1 := by
  intro q hq
  have h := interior_mono (hK.trans (prod_mono (subset_univ P) Subset.rfl)) hq
  rw [interior_prod_eq, interior_univ, interior_Icc] at h
  exact h

/-! ### Open sets inside the surface -/

section Open

variable {U : Opens M}

/-- An object over an open set inside `S` as an object over `S`. -/
def SurfaceBoundary.toIn (h : (U : Set M) ⊆ S) (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    BoundaryIn S C :=
  ⟨A.inclusion le_top, fun a ha => h (A.mem_surface a ha)⟩

variable {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A diagram over an open set inside `S` as a diagram of `S`. -/
def SurfaceDiagram.toIn (h : (U : Set M) ⊆ S) (T : SurfaceDiagram U A B) :
    DiagramIn (A.toIn h) (B.toIn h) :=
  ⟨T.inclusion le_top, fun p hp => ⟨h (T.fst_mem_of_mem_support (p := p) hp), trivial⟩⟩

/-- An isotopy over an open set inside `S` is an isotopy of diagrams of `S`. -/
theorem SurfaceDiagram.IsIsotopy.toIn (h : (U : Set M) ⊆ S) {H : ℝ → M × ℝ → M × ℝ}
    {T T' : SurfaceDiagram U A B} (hH : SurfaceDiagram.IsIsotopy H T T') :
    DiagramIn.IsIsotopy H (T.toIn h) (T'.toIn h) := by
  obtain ⟨h1, h2, ⟨K, hK, hKU, hfix⟩, h4, h5⟩ := hH
  refine ⟨h1, h2, ⟨interior K, ⟨isOpen_interior, interior_subset_heights hKU, K, hK,
    hKU.trans (prod_mono (closure_mono h) Subset.rfl), inter_subset_left.trans interior_subset⟩,
    hfix⟩, fun t ht => ?_, h5⟩
  obtain ⟨hinj, E, hE⟩ := h4 t ht
  exact ⟨hinj, E.toIn h, hE⟩

/-- Diagrams over an open set inside `S` that motions of space join are isomorphic diagrams of
`S`. -/
theorem SurfaceDiagram.SpaceIsotopic.toIn (h : (U : Set M) ⊆ S) {T T' : SurfaceDiagram U A B}
    (hT : T.SpaceIsotopic T') : (T.toIn h).Isomorphic (T'.toIn h) := by
  induction hT with
  | rel a b r =>
    obtain ⟨H, hH⟩ := r
    exact .rel _ _ (.inl ⟨H, hH.toIn h⟩)
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

end Open

/-! ### The relations of the category -/

namespace RibbonCatIn

variable (k : Type w) [CommRing k] {X Y Z : BoundaryIn S C}

/-- Isomorphic diagrams of `S` give the same morphism. -/
theorem toHom_eq_of_isomorphic {T T' : DiagramIn X Y} (h : T.Isomorphic T') :
    T.toHom k = T'.toHom k :=
  congrArg (Free.embedding k (inSystem S C).Presented).map
    (StackSystem.homMk_eq_of_iso (S := inSystem S C) h)

/-- The composite of two diagrams of `S` is each of their stacks. -/
theorem toHom_comp_toHom {F : DiagramIn X Y} {G : DiagramIn Y Z} {H : DiagramIn X Z}
    (h : SurfaceDiagram.IsStack F.1 G.1 H.1) : F.toHom k ≫ G.toHom k = H.toHom k :=
  ((Free.embedding k (inSystem S C).Presented).map_comp _ _).symm.trans
    (congrArg (Free.embedding k (inSystem S C).Presented).map
      (StackSystem.homMk_comp_homMk (S := inSystem S C) h))

/-- Vertical ribbons over an object of `S` give its identity. -/
theorem toHom_eq_id {E : DiagramIn X X} (h : SurfaceDiagram.IsVertical E.1) :
    E.toHom k = 𝟙 (RibbonCatIn.of k X) :=
  (congrArg (Free.embedding k (inSystem S C).Presented).map
    (StackSystem.homMk_eq_id (S := inSystem S C) h)).trans
    ((Free.embedding k (inSystem S C).Presented).map_id _)

end RibbonCatIn

/-- The points of vertical ribbons lie over the points of their boundary. -/
theorem SurfaceDiagram.support_verticals_subset {U : Opens M}
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (SurfaceDiagram.verticals X).support ⊆
      ((fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => a.1.proj) '' X.pts) ×ˢ
        (univ : Set ℝ) := by
  rintro p (hp | hp)
  · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
    exact ⟨⟨_, (X.enum r).2, rfl⟩, trivial⟩
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact c.elim0

/-- Every object over `S` has a diagram of vertical ribbons in `S`. -/
theorem DiagramIn.exists_isVertical (X : BoundaryIn S C) :
    ∃ E : DiagramIn X X, SurfaceDiagram.IsVertical E.1 :=
  ⟨⟨SurfaceDiagram.verticals X.1, fun p hp => by
      obtain ⟨⟨a, ha, e⟩, -⟩ := SurfaceDiagram.support_verticals_subset X.1 hp
      exact ⟨e ▸ X.2 a ha, trivial⟩⟩, SurfaceDiagram.isVertical_verticals X.1⟩

/-- If composable diagrams over `M` have stacks, so have composable diagrams of `S`. -/
theorem DiagramIn.exists_isStack
    (hM : ∀ {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C} (F : SurfaceDiagram ⊤ A B)
      (G : SurfaceDiagram ⊤ B D), ∃ H : SurfaceDiagram ⊤ A D, F.IsStack G H)
    {X Y Z : BoundaryIn S C} (F : DiagramIn X Y) (G : DiagramIn Y Z) :
    ∃ H : DiagramIn X Z, SurfaceDiagram.IsStack F.1 G.1 H.1 := by
  obtain ⟨H, hH⟩ := hM F.1 G.1
  refine ⟨⟨H, ?_⟩, hH⟩
  rw [hH.support_eq]
  rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact ⟨(F.2 hq).1, trivial⟩
  · exact ⟨(G.2 hq).1, trivial⟩

end RibbonGraphB

end
