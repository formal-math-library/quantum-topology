import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsTower
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.PointCategory

/-!
# The points of a chart with a coordinate as points of the line with sheets

Let a functor of points `F` have a natural coordinate, not necessarily injective, as an affine
curve with an étale coordinate has.  A sheet over a point `z` of the line of finite type is a
point of `F` over the reduced algebra of `z` with the coordinate of `z`.  The points with sheets
are the elements of `B ↦ F (B_red)` over algebras of finite type.  When the coordinate is
injective these are the points of the class it describes, and a chart point gives a chart sheet.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.coordinateSheets`,
  `DerivedGeometry.DeRhamLine.LinePoint.CoordinatePoints`
* `DerivedGeometry.DeRhamLine.LinePoint.sheetsElements`, an equivalence
-/

noncomputable section

open CategoryTheory
open LanglandsStatement.FormalLine (SheetsOf IsChartSheet)

universe u

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

open _root_.DerivedGeometry.DeRhamLine _root_.DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
    c S (F.map f p) = f.hom (c R p))

/-- The thickenings of a point of finite type are of finite type. -/
theorem finitePoints_thickening_mem (z : LinePoint k) (h : finitePoints k z) (m : ℕ) :
    finitePoints k (z.thickening m) :=
  have : Algebra.FiniteType k z.alg := h
  (finiteType_thickening (k := k) (A := z.alg) m :)

/-- The sheets over a point: points over its reduced algebra with its coordinate. -/
def coordinateSheets : (finitePoints k).FullSubcategory ⥤ Type u where
  obj z := {p : F.obj ((CommAlgCat.nilradicalReduction k).obj z.obj.alg) //
    c _ p = reducedPt z.obj}
  map {z w} f := ↾fun p =>
    ⟨F.map ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom f.hom.toAlgHom)) p.1,
      ((hmap _ _).trans (congrArg _ p.2)).trans ((isNilpotent_sub_iff f.hom.toAlgHom).1 (by
        have h := f.hom.isNilpotent
        rwa [coord_alg, coord_alg] at h))⟩
  map_id z := by
    ext p
    change F.map ((CommAlgCat.nilradicalReduction k).map (𝟙 z.obj.alg)) p.1 = p.1
    simp
  map_comp {z w v} f g := by
    ext p
    change F.map ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom f.hom.toAlgHom ≫
      CommAlgCat.ofHom g.hom.toAlgHom)) p.1 = _
    rw [Functor.map_comp, Functor.map_comp]
    rfl

/-- The points with sheets. -/
abbrev CoordinatePoints : Type (u + 1) := (coordinateSheets hmap).Elements

/-- The points with sheets as elements. -/
def sheetsElements : CoordinatePoints hmap ⥤ ReducedElements F where
  obj z := ⟨⟨z.1.obj.alg, z.1.property⟩, z.2.1⟩
  map f := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩
    (ObjectProperty.homMk (CommAlgCat.ofHom f.1.hom.toAlgHom)) (congrArg Subtype.val f.2)
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance faithful_sheetsElements : (sheetsElements hmap).Faithful where
  map_injective {z w} _ _ h := CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _
    (LinePoint.hom_ext (congrArg
      (fun g : (sheetsElements hmap).obj z ⟶ (sheetsElements hmap).obj w ↦ g.1.hom.hom) h)))

instance full_sheetsElements : (sheetsElements hmap).Full where
  map_surjective {z w} g := by
    let f : z.1.obj ⟶ w.1.obj := ⟨g.1.hom.hom, by
      rw [coord_alg, coord_alg]
      refine (isNilpotent_sub_iff (z := z.1.obj) (w := w.1.obj) g.1.hom.hom).2 ?_
      exact ((congrArg ((CommAlgCat.nilradicalReduction k).map g.1.hom).hom z.2.2).symm.trans
        ((hmap _ _).symm.trans (congrArg (c _) g.2))).trans w.2.2⟩
    exact ⟨CategoryOfElements.homMk _ _ (ObjectProperty.homMk f) (Subtype.ext g.2),
      Subtype.ext rfl⟩

instance essSurj_sheetsElements : (sheetsElements hmap).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨B, hB⟩, p⟩ := a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (c ((CommAlgCat.nilradicalReduction k).obj B) p)
    exact ⟨⟨⟨⟨B, b⟩, hB⟩, ⟨p, hb.symm⟩⟩, ⟨Iso.refl _⟩⟩

instance isEquivalence_sheetsElements : (sheetsElements hmap).IsEquivalence where

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

end
