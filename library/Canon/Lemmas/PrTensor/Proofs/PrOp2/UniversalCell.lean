/-
1-cells of families of locally presentable linear categories with universal coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.UniversalHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Rows.SymmetricMonoidal
import Canon.Lemmas.PrTensor.PrOp2.Cells

/-!
# 1-cells with universal coordinates

A 1-cell of families has universal coordinates when each of its coordinates is, as a functor of the
variables sent to it, a universal functor of several variables.  Composition with such a 1-cell is
an equivalence between the 1-cells over a map of indices and the 1-cells over the composite.

* `PrTensor.PrOp2.IsUniversalHom`: the condition.
* `PrTensor.PrOp2.IsUniversalHom.isUniversalCell`: composition with such a 1-cell is an equivalence.
* `PrTensor.PrOp2.exists_isUniversalCell`: every map of indices has such a 1-cell above it.
-/

universe w

open ComparisonTheorems.TCPresentation CategoryTheory CategoryTheory.Limits InfinityCat

namespace PrTensor.PrOp2

variable {k : Type w} [Field k] {X Y Z : PrOp2.{w} k}

/-- The family of categories that a family is, in the (2,1)-category of families. -/
abbrev toFam (X : PrOp2.{w} k) : PrOp.Fam.{w} k :=
  X

/-- The morphism of families that a 1-cell is. -/
def Hom.toFam (e : X ⟶ Y) : X.toFam ⟶ Y.toFam :=
  ⟨(fun i : Option (Fin X.size) => i.bind e.index, e.functor), isHom_iff.1 e.2⟩

/-- The 1-cell that a morphism of families is. -/
def Hom.ofFam (e : X.toFam ⟶ Y.toFam) : X ⟶ Y :=
  ⟨(PrOp.Fam.Hom.index e, PrOp.Fam.Hom.functor e), e.2.2⟩

/-- The coordinates of a 1-cell, with respect to a map equal to its index map. -/
theorem exists_coord (g : X ⟶ Z) {α : Fin X.size → Option (Fin Z.size)} (hα : g.index = α)
    (l : Fin Z.size) :
    ∃ G : (∀ i : {i : Fin X.size // α i = some l}, X.cat i.1) ⥤ Z.cat l,
      IsCocontinuousMultilinear k G ∧
        g.functor ⋙ Pi.eval (fun l => (Z.cat l : Type (w + 1))) l =
          Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G := by
  subst hα
  exact g.2 l

/-- A 1-cell of families has universal coordinates when every coordinate is a universal functor of
the variables sent to it. -/
def IsUniversalHom (e : X ⟶ Y) : Prop :=
  FactorizationHomology.Bridge.IsUniversalHom (Hom.toFam e)

namespace IsUniversalHom

variable {e : X ⟶ Y}

/-- **Composition with a 1-cell with universal coordinates is an equivalence** between the 1-cells
over a map of indices and the 1-cells over the composite. -/
theorem isUniversalCell (he : IsUniversalHom e) : IsUniversalCell (baseMap (proj k)) e where
  exists_comp_iso {Z} h β hβ := by
    obtain ⟨g, hg, ⟨i⟩⟩ :=
      FactorizationHomology.Bridge.IsUniversalHom.exists_comp_iso he (Hom.toFam h) β hβ.symm
    exact ⟨Hom.ofFam g, hg, ⟨isoMk i ((congrArg (e.index ≫ ·) hg).trans hβ)⟩⟩
  bijective {Z} g g' h := by
    have hb := FactorizationHomology.Bridge.IsUniversalHom.bijective_whiskerLeft he (Hom.toFam g)
      (Hom.toFam g') h
    refine ⟨fun θ θ' h' => hom₂_ext (hb.1 (congrArg Hom₂.natTrans h')), fun κ => ?_⟩
    obtain ⟨η, hη⟩ := hb.2 κ.natTrans
    exact ⟨⟨η, h⟩, hom₂_ext hη⟩

end IsUniversalHom

/-- Over every map of indices out of a family there is a 1-cell with universal coordinates. -/
theorem exists_isUniversalHom (X : PrOp2.{w} k) {n : ℕ} (α : Fin X.size → Option (Fin n)) :
    ∃ (P : Fin n → Pr.{w, w, w + 1} k) (e : X ⟶ (⟨n, P⟩ : PrOp2.{w} k)),
      e.index = α ∧ IsUniversalHom e := by
  obtain ⟨P, e, he, he'⟩ := FactorizationHomology.Bridge.exists_isUniversalHom X.toFam α
  exact ⟨P, Hom.ofFam e, he, he'⟩

/-- Every map of indices has a universal 1-cell above it. -/
theorem exists_isUniversalCell (X : PrOp2.{w} k) {m : FinPtd.{w + 2}}
    (φ : ((proj k).obj X).as ⟶ m) : ∃ (Y : PrOp2.{w} k) (e : X ⟶ Y),
      ComposableArrows.mk₁ (baseMap (proj k) e) = ComposableArrows.mk₁ φ ∧
        IsUniversalCell (baseMap (proj k)) e := by
  obtain ⟨P, e, he, he'⟩ := exists_isUniversalHom X (n := m.card) φ
  exact ⟨_, e, congrArg ComposableArrows.mk₁ he, he'.isUniversalCell⟩

end PrTensor.PrOp2
