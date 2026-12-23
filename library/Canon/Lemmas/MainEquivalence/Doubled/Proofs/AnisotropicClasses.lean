import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Classes of local systems without reducible members

Two local systems over the ground field are in one class if their bundles are.

## Main definitions

* `SatakeTheory.MainEquivalence.IsAnisotropic`: a local system whose class has no reducible members.
* `SatakeTheory.MainEquivalence.LanglandsDatum.HasNoMapsAt`: there are no maps from the vacuum object
  at a local system.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

/-- **A class without reducible members**: all local systems over the ground field in the class of
`A` are irreducible. -/
def IsAnisotropic (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) : Prop :=
  IsClosedPoint A ∧ ∀ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
    IsClosedPoint B → A.toBunPoint.SameClass B.toBunPoint → B.IsIrreducible

theorem IsAnisotropic.of_sameClass (hA : IsAnisotropic A) (hB : IsClosedPoint B)
    (h : A.toBunPoint.SameClass B.toBunPoint) : IsAnisotropic B :=
  ⟨hB, fun C hC h' => hA.2 C hC (h.trans h')⟩

theorem IsAnisotropic.isIrreducible (hA : IsAnisotropic A) : A.IsIrreducible :=
  hA.2 A hA.1 (.refl _)

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- There are no maps from the vacuum object to the images of the sheaves at the point of a local
system. -/
def LanglandsDatum.HasNoMapsAt (D : LanglandsDatum X P Pd)
    (f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj) (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))) : Prop :=
  ∀ N, pointImages D.LS (localSystemPoint f A).pt N → ∀ (i : ℤ) (a : D.Value N i), a = 0

end SatakeTheory.MainEquivalence

end
