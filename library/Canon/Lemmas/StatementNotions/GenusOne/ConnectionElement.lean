/-
Elements of Lusztig's form that act as connections along the conjugation.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.StatementNotions.GenusOne.ConjugationField
import Canon.Lemmas.StatementNotions.QuantumReduction.Conjugation

/-!
# Connections from the quantum group

Lusztig's form of the quantum group acts on the tensor products of its representations with the
moduli algebra of the torus.  The functions on the classical group are central there, by the
quantum Frobenius.  An element of the form is a connection along the conjugation by a tangent vector
`v` of the classical group, if it satisfies the Leibniz rule for these functions.

## Main definitions

* `StatementNotions.GenusOne.lieVector`: the tangent vector of an element of the Lie algebra.
* `StatementNotions.GenusOne.IsConnectionElement`: the Leibniz rule.

## Main results

* `StatementNotions.GenusOne.IsConnectionElement.lie`: commutators are connections along brackets.
-/

noncomputable section

open HopfAlgebra QuantumGroup ChainFactorization ClassicalCharacterVariety ReductiveDatum
  ReductiveDatum.envelopingAlgebra ShortProofs.GoodLocus
open scoped TensorProduct

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The tangent vector of an element of the Lie algebra. -/
def lieVector (y : G.lieAlgebra ℂ) : PointDerivation ℂ (ClassicalFunctions G) :=
  PointDerivation.mk (evalAt G (ι G ℂ y)) (QuantumReduction.isPointDerivation_evalAt y)

variable (Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1)

/-- The functions on the classical group as functions of the first loop of the torus. -/
abbrev loopFunction : ClassicalFunctions G →ₐ[ℂ] moduliAlgebra D 1 :=
  Fr.comp (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom

/-- The product with a function from the right on the tensor products with a representation. -/
abbrev tensorMulRight (V : FreeLusztigRep G ℂ q) :
    moduliAlgebra D 1 →ₗ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] moduliAlgebra D 1) :=
  LinearMap.lTensorHom V.obj.V ∘ₗ (LinearMap.mul ℂ (moduliAlgebra D 1)).flip

variable (D) in
/-- The action of the quantum group on the tensor product of a representation with the moduli
algebra. -/
abbrev tensorAction (V : FreeLusztigRep G ℂ q) : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ]
    Module.End ℂ (V.obj.V ⊗[ℂ] moduliAlgebra D 1) :=
  Hopf.tensorRep V.obj.ρ (moduliAlgebra.action D 1).act

/-- **The element `h` of Lusztig's form is a connection** along the conjugation by `v`, on the
tensor products of its representations with the moduli algebra of the torus. -/
def IsConnectionElement (h : RestrictedUq G.latticeDatum ℂ q)
    (v : PointDerivation ℂ (ClassicalFunctions G)) : Prop :=
  ∀ (V : FreeLusztigRep G ℂ q) (f : ClassicalFunctions G) (w : V.obj.V ⊗[ℂ] moduliAlgebra D 1),
    tensorAction D V h (tensorMulRight V (loopFunction Fr f) w) =
      tensorMulRight V (loopFunction Fr f) (tensorAction D V h w) +
        tensorMulRight V (loopFunction Fr (v.conjugationField f)) w

variable {Fr} {h h' : RestrictedUq G.latticeDatum ℂ q}
  {v v' : PointDerivation ℂ (ClassicalFunctions G)}

namespace IsConnectionElement

theorem zero : IsConnectionElement Fr 0 0 := fun V f w ↦ by simp

theorem add (hv : IsConnectionElement Fr h v) (hv' : IsConnectionElement Fr h' v') :
    IsConnectionElement Fr (h + h') (v + v') := fun V f w ↦ by
  simp only [map_add, LinearMap.add_apply, Derivation.add_apply, hv V f w, hv' V f w]
  abel

theorem smul (c : ℂ) (hv : IsConnectionElement Fr h v) : IsConnectionElement Fr (c • h) (c • v) :=
  fun V f w ↦ by
  simp only [map_smul, LinearMap.smul_apply, Derivation.smul_apply, hv V f w, smul_add]

/-- Commutators are connections along brackets. -/
theorem lie (hv : IsConnectionElement Fr h v) (hv' : IsConnectionElement Fr h' v') :
    IsConnectionElement Fr (h' * h - h * h') ⁅v, v'⁆ := fun V f w ↦ by
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, hv V, hv' V, map_add,
    PointDerivation.conjugationField_lie]
  abel

end IsConnectionElement

variable (Fr) in
/-- The tangent vectors with connections. -/
def connectionVectors : LieSubalgebra ℂ (PointDerivation ℂ (ClassicalFunctions G)) where
  carrier := {v | ∃ h, IsConnectionElement Fr h v}
  zero_mem' := ⟨0, .zero⟩
  add_mem' := fun ⟨_, hv⟩ ⟨_, hv'⟩ ↦ ⟨_, hv.add hv'⟩
  smul_mem' c _ := fun ⟨_, hv⟩ ↦ ⟨_, hv.smul c⟩
  lie_mem' := fun ⟨_, hv⟩ ⟨_, hv'⟩ ↦ ⟨_, hv.lie hv'⟩

end StatementNotions.GenusOne
