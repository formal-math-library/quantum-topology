/-
Null cocycles of patterned cell complexes against the coboundaries of gluings of polyhedra.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.Vertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Published3.PolyhedralGluing.Cochain

/-!
# Null cocycles of patterned cell complexes

The certificate of knottedness calls a function of the darts null when it gives the changes of a
height of the vertices.  These functions are the official coboundaries.

## Main result

* `Published3.Links.PatternedComplex.isNull_iff`
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness

variable {C : PatternedComplex} {A : Type*} [AddCommGroup A]

/-- **Null cocycles** are the official coboundaries. -/
theorem isNull_iff {w : Fin C.size → A} :
    C.IsNull w ↔ ∃ f, PolyhedralGluing.coboundary (gluing C) A f = w := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨Quotient.lift g fun d e hde => hg d e ((vertexSetoid_iff C d e).2 hde),
      funext fun d => sub_eq_of_eq_add' (h d)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun d => f ((gluing C).vertexOf d),
      fun d e h => congrArg f (Quotient.sound ((vertexSetoid_iff C d e).1 h)),
      fun d => (add_sub_cancel _ _).symm⟩

end Published3.Links.PatternedComplex
