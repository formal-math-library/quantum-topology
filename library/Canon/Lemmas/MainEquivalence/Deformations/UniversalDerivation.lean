import Canon.ClassicalLanglands.CoadjointComodule
import Canon.Lemmas.MainEquivalence.Deformations.LieValues

/-!
# The universal derivation of representations

The universal natural derivation of the representations of an affine group has its coefficients in
the coadjoint representation: the values at the vectors of the Lie algebra are their actions.

## Main definitions

* `SatakeTheory.MainEquivalence.NaturalDerivation.Reaches`: derivations that reach a vector.
* `SatakeTheory.MainEquivalence.NaturalDerivation.IsUniversal`: the universal derivation.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra

noncomputable section

namespace SatakeTheory.MainEquivalence.NaturalDerivation

/-- A natural derivation of representations **reaches a vector** of the Lie algebra if a linear form
on the coefficients turns it into the action of the vector. -/
def Reaches {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A] {Q : FDComod k A}
    (w : NaturalDerivation (𝟭 (FDComod k A)) Q) (ξ : PointDerivation k A) : Prop :=
  ∃ φ : Module.Dual k Q, ∀ (V : FDComod k A) (v : V),
    TensorProduct.rid k V (φ.lTensor V (FDComod.Hom.toLinearMap (w.app V) v)) = V.lieAction ξ v

/-- **The universal derivation** of representations: its coefficients are the coadjoint
representation, and the values at the vectors of the Lie algebra are their actions. -/
def IsUniversal {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) (coadjointComodule k A)) : Prop :=
  ∀ (V : FDComod.{u, u} k A) (ξ : PointDerivation k A) (v : V),
    TensorProduct.rid k V ((Module.Dual.eval k (PointDerivation k A) ξ).lTensor V
      (FDComod.Hom.toLinearMap (w.app V) v)) = V.lieAction ξ v

end SatakeTheory.MainEquivalence.NaturalDerivation

end
