import Canon.Other.Proofs.Algebra.CompletedTensorPower
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization
import Canon.Other.Proofs.FiniteType.FreeSeries

/-!
# The quasi-Hopf algebra of a Lie algebra and a series in two variables

The enveloping algebra with its cocommutative coproduct, extended to formal series, is completed
to a quasi-Hopf algebra by the value `Φ(ℏt₁₂, ℏt₂₃)` of an associator at a tensor `t`. Its
category of topologically free modules carries the associativity constraint `Φ` and the braiding
`exp (ℏt/2)`.

## Main definitions

* `Canon.FiniteType.envelopingComul`, `Canon.FiniteType.envelopingCounit`
* `Canon.FiniteType.associatorAt`
* `Canon.FiniteType.IsDrinfeldBraiding`
-/

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The coproduct `Δ₀` of `U(g)`, in which `g` is primitive, with values in the constant series of
`U(g)^{⊗2}[[ℏ]]`.


-/
def envelopingComul :
    UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g) :=
  (constSeries k _).comp
    (UniversalEnvelopingAlgebra.lift k (EnvelopingPower.legFibre ![some (0 : Fin 1), some 0] 0))

variable (k g) in
/-- The counit of `U(g)`, zero on `g`.

-/
def envelopingCounit : UniversalEnvelopingAlgebra k g →ₐ[k] k :=
  UniversalEnvelopingAlgebra.lift k 0

/-- The value `Φ(ℏt₁₂, ℏt₂₃)` of a series in two non-commuting variables at a tensor `t`: in
degree `n` the variables of the homogeneous part of degree `n` are replaced by `t` in the first
two and in the last two legs.

-/
def associatorAt (t : g ⊗[k] g) (Φ : FreeSeries k (Fin 2)) :
    PowerSeries (EnvelopingPower k g 3) :=
  PowerSeries.mk fun n ↦ FreeAlgebra.lift k
    ![EnvelopingPower.placeTwo 0 1 t, EnvelopingPower.placeTwo 1 2 t]
    (GradedCompletion.component n Φ)

/-- Drinfeld's braided monoidal category of topologically free modules given by an associator `Φ`
of a tensor `t ∈ (S²g)^g`: the series `Φ` is invariant, is `1 + (ℏ²/24)[t₁₂, t₂₃] + O(ℏ³)` and
satisfies the pentagon relation, and the monoidal and braided structure `(M, B)` is the one with
the action of `Φ` as associativity constraint and the action of `exp (ℏt/2)` followed by the flip
as braiding, on the usual tensor product and unit.


-/
structure IsDrinfeldBraiding [Algebra ℚ k] (t : g ⊗[k] g)
    (Φ : PowerSeries (EnvelopingPower k g 3))
    (M : MonoidalCategory (TopologicallyFreeModule k g))
    (B : @BraidedCategory (TopologicallyFreeModule k g) _ M) : Prop where
  /-- The tensor lies in `(S²g)^g`. -/
  quasitriangular : IsQuasitriangularTensor t
  /-- The coefficients of `Φ` are invariant. -/
  invariant : IsInvariantSeries Φ
  /-- The series is `1 + (ℏ²/24)[t₁₂, t₂₃] + O(ℏ³)`. -/
  expansion : ∃ Ψ : PowerSeries (EnvelopingPower k g 3),
    Φ = 1 + PowerSeries.X ^ 2 * PowerSeries.C (quadraticTerm t) + PowerSeries.X ^ 3 * Ψ
  /-- The pentagon relation. -/
  pentagon :
    legMapSeries ![none, some 0, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 2, none] Φ =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ
  /-- The associativity constraint of `M` is the action of `Φ` and the braiding of `B` is the flip
  after the action of `exp (ℏt/2)`. -/
  constraints : open TopologicallyFreeModule in
    ∃ (α : ∀ X Y Z : TopologicallyFreeModule k g, tensor (tensor X Y) Z ≅ tensor X (tensor Y Z))
      (c : ∀ X Y : TopologicallyFreeModule k g, tensor X Y ≅ tensor Y X),
      (∀ X Y Z, (α X Y Z).hom.series = associatorSeries X Y Z Φ) ∧
        (∀ X Y, (c X Y).hom.series = braidingSeries X Y (halfExp t)) ∧
        M.toMonoidalCategoryStruct = tensorStruct α ∧
        ∀ X Y, HEq (B.braiding X Y) (c X Y)

end Canon.FiniteType

end
