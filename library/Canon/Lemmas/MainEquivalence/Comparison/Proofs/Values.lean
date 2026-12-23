import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Maps from the vacuum object

The left adjoint of a Langlands functor sends the structure sheaf of the stack of local systems to
the vacuum object.  Its *values* at a sheaf `N` are the maps from the vacuum object to the shifts of
the image of `N`.

## Main definitions

* `SatakeTheory.MainEquivalence.IsPointSheaf`: the direct image of the structure sheaf of a point.
* `SatakeTheory.MainEquivalence.LanglandsDatum.Value`: the values at a sheaf.
* `SatakeTheory.MainEquivalence.LanglandsDatum.ofSection`: the value of a section.
* `SatakeTheory.MainEquivalence.LanglandsDatum.ComesFrom`: values that come from an inverse image.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  LanglandsStatement ClassicalLanglands DerivedGeometry.Prestack SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- The direct image of the structure sheaf of a point. -/
def IsPointSheaf {k : Type u} [Field k] [CharZero k] (Y : Prestack k) (z : Y.points _⦋0⦌)
    (N : StableHomotopy (isStableCategory_qcoh Y)) : Prop :=
  ∃ (G : StableHomotopy (isStableCategory_qcoh (pointSlice Y z)) ⥤
      StableHomotopy (isStableCategory_qcoh Y))
    (_ : hoPull (pointSlice.toBase Y z) ⊣ G), Nonempty (N ≅ G.obj (unitObject (pointSlice Y z)))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

namespace LanglandsDatum

variable (D : LanglandsDatum X P Pd)

/-- **The values** at a sheaf: the maps from the vacuum object. -/
abbrev Value (N : D.Sheaves) (i : ℤ) : Type (u + 1) :=
  D.vacuum ⟶ (D.e.obj N)⟦i⟧

variable {D}

/-- The value of a section. -/
abbrev ofSection {N : D.Sheaves} (v : D.unit ⟶ N) : D.Value N 0 :=
  D.e.map v ≫ (shiftFunctorZero D.Crystals ℤ).inv.app _

/-- A value **comes from** `q` if it is the image of a value at an inverse image along `q`. -/
def ComesFrom {Y : Prestack k} (q : D.LS ⟶ Y) {W : D.Sheaves} {i : ℤ} (x : D.Value W i) : Prop :=
  ∃ (N : StableHomotopy (isStableCategory_qcoh Y)) (x' : D.Value ((hoPull q).obj N) i)
    (t : (hoPull q).obj N ⟶ W), x = x' ≫ (D.e.map t)⟦i⟧'

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
