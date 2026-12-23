import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Colours
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass
import Canon.MainEquivalence.ParabolicLevel

/-!
# Edges

Let `P` be the attractor of a one-parameter group `ζ` of an affine group `G` and `M` its Levi
subgroup.  Let `F` be the stack of the local systems of `P` on a curve with a reduction to `M` at a
point `x`.  An *edge* is the direct image on the local systems of `G` of the inverse image on `F` of
a colour of `M` of negative weight under `ζ`.

## Main definitions

* `SatakeTheory.MainEquivalence.inverseImage f`: inverse images of sheaves.
* `SatakeTheory.MainEquivalence.IsWeightColour X ηM ζ d E`: colours of weight `d`.
* `MainEquivalence.ParabolicStack.HasEdges D X x ζ 𝒢`: the edges lie in `𝒢`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images of sheaves, on homotopy categories. -/
abbrev inverseImage {Y Z : Prestack k} (f : Y ⟶ Z) :
    StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
  StableHomotopy.map _ _ (underlyingPullback f)

/-- A colour of an affine group has the weight `d` under a one-parameter group `ζ` if it is that of
irreducible representations whose weights have the sum `d`. -/
def IsWeightColour {B : Type u} [CommRing B] [HopfAlgebra k B] {BM : Prestack k}
    (X : Over (Spec (CommRingCat.of k))) (ηM : classifyingPoints k B ⟶ BM.obj)
    (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ) (d : ℤ)
    (E : StableHomotopy (isStableCategory_qcoh (localSystems X BM))) : Prop :=
  ∃ (m : ℕ) (V : Labels.{u} m → FDComod.{u, u} k B) (w : Labels.{u} m → ℤ)
    (v : Labels.{u} m → SheafClasses BM) (N : _), (∀ i, Simple (V i) ∧
      _root_.MainEquivalence.HasWeight ζ (w i) (V i) ∧
        IsRepresentationClass ηM (degreeZero (V i)) (v i)) ∧
      ∑ i, w i = d ∧ IsColour (Tori.universalMap X BM) v N E

end SatakeTheory.MainEquivalence

namespace MainEquivalence

open SatakeTheory SatakeTheory.MainEquivalence

variable {k H A B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing A]
  [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **The edges lie in `𝒢`**: the direct images of the colours of negative weight. -/
def ParabolicStack.HasEdges (D : ParabolicStack π ι ρ η ηM) (X : Over (Spec (CommRingCat.of k)))
    (x : point k ⟶ schemeDeRham X) (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))) : Prop :=
  ∀ (d : ℤ) (E : _), IsWeightColour X ηM ζ d E → d < 0 →
    ∀ R, (inverseImage (D.toWholeSystems X x) ⊣ R) →
      𝒢 (R.obj ((inverseImage (D.toLeviSystems X x)).obj E))

end MainEquivalence

end
