import Canon.ClassicalLanglands.AdjointComodule
import Canon.MainEquivalence.LeviLevel
import Canon.MainEquivalence.ParabolicStack

/-!
# Local systems of a parabolic subgroup with a reduction at a point

Let `P` be the attractor of a one-parameter group of an affine group `G` and `M` its Levi subgroup.
The local systems of `P` with a reduction to `M` at a point of the curve map to the local systems of
`G` and of `M`.

## Main definitions

* `MainEquivalence.HasWeight ζ w V`: a one-parameter group `ζ` acts on `V` with the weight `w`.
* `MainEquivalence.IsFieldPoint Y z`: the points of a prestack over fields.
* `MainEquivalence.ParabolicStack.toWholeSystems`, `MainEquivalence.ParabolicStack.toLeviSystems`:
  the local systems of `G` and of `M`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsStatement

open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- The one-parameter group `ζ` acts on a representation with the weight `w`. -/
def HasWeight {B : Type u} [CommRing B] [HopfAlgebra k B] (ζ : B →ₐc[k] AddMonoidAlgebra k ℤ)
    (w : ℤ) (V : FDComod.{u, u} k B) : Prop :=
  ∀ v : V, (ζ : B →ₗ[k] AddMonoidAlgebra k ℤ).lTensor V (V.coact v) =
    v ⊗ₜ AddMonoidAlgebra.single w 1

/-- A point over a field.  Its animated algebra is to be the discrete one of a field itself, not
only equivalent to it; a point of the second kind is equivalent to one of the first, as prestacks
are left fibrations. -/
def IsFieldPoint (Y : Prestack k) (z : Y.points _⦋0⦌) : Prop :=
  ∃ K : CommAlgCat.{u} k, IsField K ∧
    Y.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ K)

namespace ParabolicStack

variable {H A B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B] {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {BG BM : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  (D : ParabolicStack π ι ρ η ηM) (X : Over (Spec (CommRingCat.of k)))
  (x : point k ⟶ schemeDeRham X)

/-- From the reduced local systems of the parabolic subgroup to the local systems of the group. -/
def toWholeSystems : reducedSystems x D.ofLevi ⟶ localSystems X BG :=
  fibreProduct.fst _ _ ≫ localSystemsMap X D.toWhole

/-- From the reduced local systems of the parabolic subgroup to those of the Levi subgroup. -/
def toLeviSystems : reducedSystems x D.ofLevi ⟶ localSystems X BM :=
  fibreProduct.fst _ _ ≫ localSystemsMap X D.toLevi

end ParabolicStack

end MainEquivalence

end
