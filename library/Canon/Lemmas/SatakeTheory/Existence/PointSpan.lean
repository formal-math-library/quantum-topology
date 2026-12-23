import Canon.DerivedGeometry.ClassicalStack

/-!
# Prestacks with a part that maps to a quotient

A part of a prestack in groupoids maps to another one that has an atlas.  Such data are compared by
four maps.

## Main definitions

* `SatakeTheory.PointSpan`: the data, with `SatakeTheory.PointSpan.Hom` and `SatakeTheory.PointSpan.Hom.comp`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

/-- Prestacks in groupoids `total ← part → base ← atlas`. -/
structure PointSpan (k : Type u) [CommRing k] where
  /-- All points. -/
  total : ClassicalPrestack k
  /-- A part. -/
  part : ClassicalPrestack k
  /-- A quotient to which the part maps. -/
  base : ClassicalPrestack k
  /-- An atlas of the quotient. -/
  atlas : ClassicalPrestack k
  /-- The inclusion of the part. -/
  incl : part.toBasedCategory ⥤ᵇ total.toBasedCategory
  /-- The map to the quotient. -/
  proj : part.toBasedCategory ⥤ᵇ base.toBasedCategory
  /-- The atlas. -/
  cover : atlas.toBasedCategory ⥤ᵇ base.toBasedCategory

namespace PointSpan

variable {k : Type u} [CommRing k] {S T U V : PointSpan k}

/-- Maps of all four prestacks. -/
@[ext]
structure Hom (S T : PointSpan k) where
  total : S.total.toBasedCategory ⥤ᵇ T.total.toBasedCategory
  part : S.part.toBasedCategory ⥤ᵇ T.part.toBasedCategory
  base : S.base.toBasedCategory ⥤ᵇ T.base.toBasedCategory
  atlas : S.atlas.toBasedCategory ⥤ᵇ T.atlas.toBasedCategory
  incl : part.comp T.incl = S.incl.comp total
  proj : part.comp T.proj = S.proj.comp base
  cover : atlas.comp T.cover = S.cover.comp base

/-- Composition. -/
@[simps]
def Hom.comp (f : Hom S T) (g : Hom T U) : Hom S U where
  total := f.total.comp g.total
  part := f.part.comp g.part
  base := f.base.comp g.base
  atlas := f.atlas.comp g.atlas
  incl := (congrArg f.part.comp g.incl).trans (congrArg (BasedFunctor.comp · g.total) f.incl)
  proj := (congrArg f.part.comp g.proj).trans (congrArg (BasedFunctor.comp · g.base) f.proj)
  cover := (congrArg f.atlas.comp g.cover).trans (congrArg (BasedFunctor.comp · g.base) f.cover)

end PointSpan

end SatakeTheory
