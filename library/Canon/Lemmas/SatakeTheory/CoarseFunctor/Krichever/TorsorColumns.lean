/-
The sections of the bundles which a representation gives on torsors.
-/
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Family

/-!
# The bundles of a representation on torsors

A representation of an affine group with a basis gives a vector bundle on the base of each torsor.
Its sections are the equivariant functions from the torsor to the representation.

* `SatakeTheory.CoarseFunctor.torsorColumns`: the sections, as a functor on torsors.
-/

universe u

open CategoryTheory DerivedGeometry HopfAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

open SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} (c : Fin n → Fin n → H)

/-- The sections of the bundle of a representation with coefficients `c` on a torsor. -/
abbrev columnSections {R : Type u} [CommRing R] [Algebra k R] (P : AffineTorsor k H R) :
    Submodule R (Fin n → P.A) :=
  rows (fun i l => antipode k (c l i)) P

/-- The sections of the bundle of a representation with coefficients `c`, for every torsor. -/
def torsorColumns : LocallyTrivialTorsor k H ⥤ RingModule k where
  obj T := ⟨T.base, ModuleCat.of _ (columnSections c T.torsor)⟩
  map f := ⟨f.base, (Hom.mapRows f.map).toAddMonoidHom, Hom.mapRows_smul f.map⟩

end SatakeTheory.CoarseFunctor

end
