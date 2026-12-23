/-
The generators of the category of words among the surfaces with the same boundary.
-/
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# Recognising the generators of `2Cob^ext`

Each of the ten generating morphisms of the open-closed cobordism category is a connected surface of
genus zero without windows.  Eight of them are the only such surfaces with their source and target.
The merging strip and its reverse are the only ones on whose boundary the three intervals follow
each other in the given order.

## Main results

* `OpenClosedWord.eq_discHom_iff`, `OpenClosedWord.eq_capHom_iff`,
  `OpenClosedWord.eq_pantsHom_iff`, `OpenClosedWord.eq_copantsHom_iff`: surfaces with closed ends.
* `OpenClosedWord.eq_halfDiscHom_iff`, `OpenClosedWord.eq_halfDiscCapHom_iff`,
  `OpenClosedWord.eq_mergeHom_iff`, `OpenClosedWord.eq_splitHom_iff`: surfaces with open ends.
* `OpenClosedWord.eq_zipperHom_iff`, `OpenClosedWord.eq_cozipperHom_iff`: the two zippers.
-/

open CategoryTheory MonoidalCategory

namespace OpenClosedWord

/-- The disc is the only connected surface of genus zero without windows that has one outgoing
circle and no other end. -/
theorem eq_discHom_iff {f : 𝟙_ OpenClosedWord ⟶ circle} : f = discHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_discHom, fun h => h.eq isPlanar_discHom⟩

/-- The disc read backwards is the only connected surface of genus zero without windows that has one
incoming circle and no other end. -/
theorem eq_capHom_iff {f : circle ⟶ 𝟙_ OpenClosedWord} : f = capHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_discHom.cap, fun h => h.eq isPlanar_discHom.cap⟩

/-- The pair of pants is the only connected surface of genus zero without windows from two circles
to one. -/
theorem eq_pantsHom_iff {f : circle ⊗ circle ⟶ circle} : f = pantsHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_pantsHom, fun h => h.eq isPlanar_pantsHom⟩

/-- The pair of pants read backwards is the only connected surface of genus zero without windows
from one circle to two. -/
theorem eq_copantsHom_iff {f : circle ⟶ circle ⊗ circle} : f = copantsHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_pantsHom.copants, fun h => h.eq isPlanar_pantsHom.copants⟩

/-- The half disc is the only connected surface of genus zero without windows that has one outgoing
interval and no other end. -/
theorem eq_halfDiscHom_iff {f : 𝟙_ OpenClosedWord ⟶ interval} : f = halfDiscHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_halfDiscHom, fun h => h.eq isPlanar_halfDiscHom⟩

/-- The half disc read backwards is the only connected surface of genus zero without windows that
has one incoming interval and no other end. -/
theorem eq_halfDiscCapHom_iff {f : interval ⟶ 𝟙_ OpenClosedWord} :
    f = halfDiscCapHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_halfDiscHom.halfDiscCap, fun h => h.eq isPlanar_halfDiscHom.halfDiscCap⟩

/-- The merging strip is the only connected surface of genus zero without windows from two intervals
to one on whose boundary the first incoming interval is followed by the second one, and this by the
outgoing one. -/
theorem eq_mergeHom_iff {f : interval ⊗ interval ⟶ interval} : f = mergeHom ↔ IsPlanar f mulSucc :=
  ⟨fun h => h ▸ isPlanar_mergeHom, fun h => h.eq isPlanar_mergeHom⟩

/-- The merging strip read backwards is the only connected surface of genus zero without windows
from one interval to two on whose boundary the incoming interval is followed by the second outgoing
one, and this by the first outgoing one. -/
theorem eq_splitHom_iff {f : interval ⟶ interval ⊗ interval} :
    f = splitHom ↔ IsPlanar f comulSucc :=
  ⟨fun h => h ▸ isPlanar_mergeHom.split, fun h => h.eq isPlanar_mergeHom.split⟩

/-- The zipper is the only connected surface of genus zero without windows from a circle to an
interval. -/
theorem eq_zipperHom_iff {f : circle ⟶ interval} : f = zipperHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_zipperHom, fun h => h.eq isPlanar_zipperHom⟩

/-- The zipper read backwards is the only connected surface of genus zero without windows from an
interval to a circle. -/
theorem eq_cozipperHom_iff {f : interval ⟶ circle} : f = cozipperHom ↔ IsPlanar f 1 :=
  ⟨fun h => h ▸ isPlanar_zipperHom.cozipper, fun h => h.eq isPlanar_zipperHom.cozipper⟩

end OpenClosedWord
