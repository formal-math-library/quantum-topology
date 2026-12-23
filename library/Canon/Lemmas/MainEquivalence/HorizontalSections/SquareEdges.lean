import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionMappingSpaces

/-!
# Edges and commutative squares

A commutative square of simplicial sets carries the edges between the images of vertices to such
edges.  Composites of edges of sections, up to identifications of their ends, are read from prisms.

## Main definitions and results

* `SSet.Edge.squareFrom`, `SSet.Edge.squareTo`: images of edges under a square.
* `InfinityCat.sectionsAt.homMk_comp_eqToHom_of_prism`: composites of edges of sections.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SSet

/-- The values of a composite. -/
theorem app_comp {A A' B : SSet.{u}} {r : A ⟶ A'} {i : A' ⟶ B} {j : A ⟶ B} (h : j = r ≫ i)
    {n : SimplexCategoryᵒᵖ} (x : A.obj n) : j.app _ x = i.app _ (r.app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h _) x

section

variable {A A' B B' : SSet.{u}} {r : A ⟶ A'} {i : A' ⟶ B'} {j : A ⟶ B} {t : B ⟶ B'}
  (h : r ≫ i = j ≫ t)

include h in
/-- The values of a commutative square. -/
theorem app_square {n : SimplexCategoryᵒᵖ} (x : A.obj n) :
    i.app _ (r.app _ x) = t.app _ (j.app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h _) x

/-- A commutative square carries edges from an image to such edges. -/
def Edge.squareFrom {x : A _⦋0⦌} {y : A' _⦋0⦌} (e : Edge (r.app _ x) y) :
    Edge (t.app _ (j.app _ x)) (i.app _ y) :=
  Edge.mk (e.map i).edge ((e.map i).src_eq.trans (app_square h x)) (e.map i).tgt_eq

/-- A commutative square carries edges to an image to such edges. -/
def Edge.squareTo {x : A _⦋0⦌} {y : A' _⦋0⦌} (e : Edge y (r.app _ x)) :
    Edge (i.app _ y) (t.app _ (j.app _ x)) :=
  Edge.mk (e.map i).edge (e.map i).src_eq ((e.map i).tgt_eq.trans (app_square h x))

/-- A commutative square respects composites of edges from images. -/
theorem homMk_squareFrom [Quasicategory A'] [Quasicategory B'] {x y : A _⦋0⦌} {z : A' _⦋0⦌}
    (f : Edge x y) (e : Edge (r.app _ y) z) (e' : Edge (r.app _ x) z)
    (he : HomotopyCategory.homMk (f.map r).toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk e'.toTruncated) :
    HomotopyCategory.homMk ((f.map j).map t).toTruncated ≫
        HomotopyCategory.homMk (e.squareFrom h).toTruncated =
      HomotopyCategory.homMk (e'.squareFrom h).toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 he
  let c := s.map i
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk c.simplex
    (c.d₂.trans (app_square h f.edge)) c.d₀ c.d₁⟩

end

end SSet

namespace InfinityCat.sectionsAt

variable {E D K L : SSet.{u}} {q : E ⟶ D} {G : K ⊗ L ⟶ D} {t : L _⦋0⦌}

/-- A section is determined by its value. -/
theorem vertex_eq_of_value_eq {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
    (h : value q G t a = value q G t b) : a = b := by
  have hs : (SSet.const a : Δ[0] ⟶ (sectionsAt q G t : SSet.{u})) = SSet.const b :=
    sectionsAt.hom_ext (by rw [whiskerLeft_const_family, whiskerLeft_const_family, h])
  exact (SSet.const_app_vertex a (SSet.stdSimplex.obj₀Equiv.symm 0)).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hs _) _).trans (SSet.const_app_vertex _ _))

/-- The composite of the faces of a prism whose ends are given up to identifications. -/
theorem homMk_comp_eqToHom_of_prism [SSet.InnerFibration q]
    [SSet.Quasicategory (sectionsAt q G t : SSet.{u})]
    {x₁ x₂ x₂' x₃ y₁ y₃ : (sectionsAt q G t : SSet.{u}) _⦋0⦌} (e₁₂ : SSet.Edge x₁ x₂)
    (e₂₃ : SSet.Edge x₂' x₃) (e₁₃ : SSet.Edge y₁ y₃) (h₂ : x₂ = x₂') (h₃ : x₃ = y₃) (h₁ : x₁ = y₁)
    (l : K ⊗ Δ[2] ⟶ E) (hl : l ≫ q = fst _ _ ≫ base G t)
    (hl₂ : K ◁ SSet.stdSimplex.δ 2 ≫ l = cylinder e₁₂)
    (hl₀ : K ◁ SSet.stdSimplex.δ 0 ≫ l = cylinder e₂₃)
    (hl₁ : K ◁ SSet.stdSimplex.δ 1 ≫ l = cylinder e₁₃) :
    HomotopyCategory.homMk e₁₂.toTruncated ≫ eqToHom (congrArg HomotopyCategory.mk h₂) ≫
        HomotopyCategory.homMk e₂₃.toTruncated ≫ eqToHom (congrArg HomotopyCategory.mk h₃) =
      eqToHom (congrArg HomotopyCategory.mk h₁) ≫ HomotopyCategory.homMk e₁₃.toTruncated := by
  subst h₁ h₂ h₃
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.id_comp]
  exact homMk_comp_of_prism e₁₂ e₂₃ e₁₃ l hl hl₂ hl₀ hl₁

end InfinityCat.sectionsAt

end
