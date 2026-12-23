import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.NeighbourhoodStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SpectrumPoints

/-!
# The stalks of sheaves on an affine variety

The stalks of a sheaf on an affine variety that is compatible with inverse images, and their
Frobenius automorphisms, depend on the coordinates of the points alone.
-/

open CategoryTheory

namespace WebsterWilliamson.spectrum

open QuotientStack

variable {k L : Type} [Field k] [Fintype k] [CommRing L] [Algebra k L] [Algebra.FiniteType k L]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {P : GeometricPoint (spectrum k L) F} {e : L →ₐ[k] F}
  (π : P.toPoint ⟶ (affinePoint F e).toPoint) {V : WeilSystem (spectrum k L) F R}
  (hV : ∀ (m : ℕᵒᵖ) {p q : LisseEtale (spectrum k L) F} (f : p ⟶ q),
    Weil.IsInverseImage (V.obj.a.obj m) f) {n : ℕ}

include π hV in
/-- The stalks of a Weil sheaf at points with the same coordinates, with the action of
`F_(q ^ n)^*`. -/
theorem nonempty_frobeniusStalk_iso (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)
    (f' : frobeniusPoint^[n] (affinePoint F e).toPoint ≅ (affinePoint F e).toPoint) :
    Nonempty ((frobeniusStalk f').obj V ≅ (frobeniusStalk f).obj V) :=
  nonempty_frobeniusStalk_iso_of_hom π (fun π' ↦ hom_affinePoint_ext π' π) hV f f'

end WebsterWilliamson.spectrum
