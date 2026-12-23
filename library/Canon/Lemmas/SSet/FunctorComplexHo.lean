import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Objects of the homotopy category of a functor complex

Lemmas on the objects of the homotopy category of `Fun(C, D) = (ihom C).obj D` named by the
vertices `SSet.diagramVertex F` of maps `F : C ⟶ D`.

* An edge with a left and a right inverse up to `2`-simplices gives an isomorphism of the
  homotopy category between its ends (`SSet.nonempty_hoIso_of_edge`), and an invertible edge
  of the nerve of a category is the edge of an isomorphism
  (`SSet.isIso_of_isInvertibleEdge_nerve_mk₁`).
* Composition with a map `D ⟶ D'` acts on the vertices of maps
  (`SSet.ihom_map_app_diagramVertex`), and the constant maps are the vertices in the image of
  `D ⟶ Fun(C, D)` (`SSet.curry_snd_app_eq_diagramVertex_const`).
* If the vertices of two maps are isomorphic in the homotopy category of `Fun(C, D)`, then so
  are the values of the maps at each vertex of `C`
  (`SSet.nonempty_hoIso_app_of_diagramVertex`); isomorphic vertices of `D` give isomorphic
  constant maps (`SSet.nonempty_hoIso_diagramVertex_const`), and a morphism between them gives a
  morphism between the constant maps (`SSet.nonempty_hoHom_diagramVertex_const`).
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {C D D' : SSet.{u}}

/-- An edge with a right inverse and a left inverse, each up to a `2`-simplex, gives an
isomorphism of the homotopy category between the objects named by its ends. -/
theorem nonempty_hoIso_of_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y)
    (h : ∃ g l : Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) ∧
      Nonempty (Edge.CompStruct l e (Edge.id y))) :
    Nonempty ((hoFunctor.obj.equiv X).symm x ≅ (hoFunctor.obj.equiv X).symm y) := by
  obtain ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩ := h
  have hg : Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk g.toTruncated = 𝟙 _ :=
    (Truncated.HomotopyCategory.homMk_comp_homMk cg.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)
  have hl : Truncated.HomotopyCategory.homMk l.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated = 𝟙 _ :=
    (Truncated.HomotopyCategory.homMk_comp_homMk cl.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)
  have hgl : Truncated.HomotopyCategory.homMk g.toTruncated =
      Truncated.HomotopyCategory.homMk l.toTruncated := by
    rw [← Category.id_comp (Truncated.HomotopyCategory.homMk g.toTruncated), ← hl,
      Category.assoc, hg, Category.comp_id]
  exact ⟨⟨Truncated.HomotopyCategory.homMk e.toTruncated,
    Truncated.HomotopyCategory.homMk g.toTruncated, hg, by rw [hgl]; exact hl⟩⟩

/-- An edge gives a morphism of the homotopy category between the objects named by its ends. -/
theorem nonempty_hoHom_of_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Nonempty ((hoFunctor.obj.equiv X).symm x ⟶ (hoFunctor.obj.equiv X).symm y) :=
  ⟨Truncated.HomotopyCategory.homMk e.toTruncated⟩

/-- A map of simplicial sets carries a morphism of the homotopy category between two vertices
to a morphism between their images. -/
theorem nonempty_hoHom_map {X Y : SSet.{u}} (f : X ⟶ Y) {a b : X _⦋0⦌}
    (h : Nonempty ((hoFunctor.obj.equiv X).symm a ⟶ (hoFunctor.obj.equiv X).symm b)) :
    Nonempty ((hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) a) ⟶
      (hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) b)) := by
  obtain ⟨m⟩ := h
  exact ⟨(hoFunctor.map f).toFunctor.map m⟩

/-- In the nerve of a category, an invertible edge is the edge of an isomorphism. -/
theorem isIso_of_isInvertibleEdge_nerve_mk₁ {A : Type u} [Category.{v} A] {x y : A} (f : x ⟶ y)
    (h : Nonempty (Edge.InvStruct (Edge.mk (X := nerve A) (ComposableArrows.mk₁ f) rfl rfl))) :
    IsIso f := by
  obtain ⟨I⟩ := h
  let I' : Edge.InvStruct (nerve.edgeMk f) := I.ofEq rfl
  have h1 := nerve.homEquiv_comp I'.homInvId
  have h2 := nerve.homEquiv_comp I'.invHomId
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_id] at h1 h2
  exact ⟨nerve.homEquiv I'.inv, h1, h2⟩

/-- Composition with `g : D ⟶ D'` sends the vertex of `Fun(C, D)` named by `F` to the vertex
named by `F ≫ g`. -/
theorem ihom_map_app_diagramVertex (F : C ⟶ D) (g : D ⟶ D') :
    ((ihom C).map g).app _ (diagramVertex F) = diagramVertex (F ≫ g) := by
  rw [diagramVertex, diagramVertex, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- The map `D ⟶ Fun(C, D)` of constant maps sends a vertex `x` to the vertex named by the
constant map at `x`. -/
theorem curry_snd_app_eq_diagramVertex_const (x : D _⦋0⦌) :
    (curry (snd C D)).app _ x = diagramVertex (const x : C ⟶ D) := by
  rw [diagramVertex, comp_const]
  have h : yonedaEquiv.symm x ≫ curry (snd C D) = curry (const x : C ⊗ Δ[0] ⟶ D) := by
    rw [← curry_natural_left, whiskerLeft_snd, yonedaEquiv_symm_zero, comp_const]
  rw [← h, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- If the vertices named by `F` and `F'` are isomorphic in the homotopy category of
`Fun(C, D)`, then the values of `F` and `F'` at each vertex of `C` are isomorphic in the
homotopy category of `D`. -/
theorem nonempty_hoIso_app_of_diagramVertex {F F' : C ⟶ D}
    (h : Nonempty ((hoFunctor.obj.equiv ((ihom C).obj D)).symm (diagramVertex F) ≅
      (hoFunctor.obj.equiv ((ihom C).obj D)).symm (diagramVertex F'))) (c : C _⦋0⦌) :
    Nonempty ((hoFunctor.obj.equiv D).symm (F.app _ c) ≅
      (hoFunctor.obj.equiv D).symm (F'.app _ c)) := by
  have h' := nonempty_hoIso_map (evalAt D c) h
  rwa [evalAt_app_diagramVertex, evalAt_app_diagramVertex] at h'

/-- Vertices of `D` that are isomorphic in its homotopy category give constant maps whose
vertices are isomorphic in the homotopy category of `Fun(C, D)`. -/
theorem nonempty_hoIso_diagramVertex_const (C : SSet.{u}) {x y : D _⦋0⦌}
    (h : Nonempty ((hoFunctor.obj.equiv D).symm x ≅ (hoFunctor.obj.equiv D).symm y)) :
    Nonempty ((hoFunctor.obj.equiv ((ihom C).obj D)).symm (diagramVertex (const x : C ⟶ D)) ≅
      (hoFunctor.obj.equiv ((ihom C).obj D)).symm (diagramVertex (const y : C ⟶ D))) := by
  have h' := nonempty_hoIso_map (curry (snd C D)) h
  rwa [curry_snd_app_eq_diagramVertex_const, curry_snd_app_eq_diagramVertex_const] at h'

/-- A morphism of the homotopy category of `D` from `x` to `y` gives one of the homotopy
category of `Fun(C, D)` between the vertices of the constant maps at `x` and at `y`. -/
theorem nonempty_hoHom_diagramVertex_const (C : SSet.{u}) {x y : D _⦋0⦌}
    (h : Nonempty ((hoFunctor.obj.equiv D).symm x ⟶ (hoFunctor.obj.equiv D).symm y)) :
    Nonempty ((hoFunctor.obj.equiv ((ihom C).obj D)).symm (diagramVertex (const x : C ⟶ D)) ⟶
      (hoFunctor.obj.equiv ((ihom C).obj D)).symm (diagramVertex (const y : C ⟶ D))) := by
  have h' := nonempty_hoHom_map (curry (snd C D)) h
  rwa [curry_snd_app_eq_diagramVertex_const, curry_snd_app_eq_diagramVertex_const] at h'

/-- A constant map out of a simplicial set with a vertex determines its value. -/
theorem const_injective_of_vertex (c : C _⦋0⦌) {x y : D _⦋0⦌}
    (h : (const x : C ⟶ D) = const y) : x = y := by
  rw [← const_app_vertex x c, h, const_app_vertex]

end SSet
