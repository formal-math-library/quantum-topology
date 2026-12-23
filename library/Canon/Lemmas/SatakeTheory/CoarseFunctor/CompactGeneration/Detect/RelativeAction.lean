import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.FieldAction

/-!
# Lie–Rinehart algebras that act on algebras

Let a Lie–Rinehart algebra `L` over `S` act on an algebra `C` over `S` by derivations.  Then its
functions and vector fields are differential operators of `C`, and each module over the operators
of `C` is a flat connection over `L`.  On inverse images `L` acts by the chain rule.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Detect.relativeAction`: the functions and vector fields as operators.
* `SatakeTheory.CoarseFunctor.Detect.relativeAction_field_tmul`: the chain rule.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Point
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Detect

variable (k S : Type u) {C L : Type u} [CommRing k] [CommRing S] [CommRing C] [Algebra k S]
  [Algebra k C] [Algebra S C] [IsScalarTower k S C] [LieRing L] [LieAlgebra k L] [Module S L]
  [LieRingModule L S] [LieRinehartRing S L] [LieRinehartAlgebra k S L] [LieRingModule L C]
  [IsFlatConnection S L C] (hC : ∀ (x : L) (c c' : C), ⁅x, c * c'⁆ = ⁅x, c⁆ * c' + c * ⁅x, c'⁆)

/-- The action of an element of `L` on `C` as a derivation. -/
def relativeField (x : L) : Derivation k C C :=
  Derivation.mk'
    { toFun := fun c => ⁅x, c⁆
      map_add' := lie_add x
      map_smul' := fun t c => by
        have h : ⁅x, algebraMap k S t⁆ = 0 := (LieRinehartAlgebra.anchor k S L x).map_algebraMap t
        rw [← algebraMap_smul S t c, IsFlatConnection.lie_smul, h, zero_smul, zero_add,
          algebraMap_smul, RingHom.id_apply] }
    fun c c' => by
      change ⁅x, c * c'⁆ = c * ⁅x, c'⁆ + c' * ⁅x, c⁆
      rw [hC, add_comm, mul_comm c']

/-- The action of an element of `L` on `C` as a differential operator. -/
def relativeOperator (x : L) : differentialOperators k C :=
  ⟨(relativeField k S hC x : C →ₗ[k] C), 1, Derivation.isDifferentialOperatorLE_one _⟩

/-- The functions and vector fields of a Lie–Rinehart algebra that acts on `C`, as differential
operators of `C`. -/
def relativeAction : FieldAction S L (differentialOperators k C) where
  coeff := (mulOperator (k := k)).toRingHom.comp (algebraMap S C)
  field := AddMonoidHom.mk' (relativeOperator k S hC) fun x y =>
    Subtype.ext (LinearMap.ext fun c => add_lie x y c)
  field_smul a x := Subtype.ext (LinearMap.ext fun c =>
    (IsFlatConnection.smul_lie a x c).trans (Algebra.smul_def a _))
  field_lie x y := Subtype.ext (LinearMap.ext fun c => lie_lie x y c)
  field_mul_coeff x a := Subtype.ext (LinearMap.ext fun c => by
    change ⁅x, algebraMap S C a * c⁆ = algebraMap S C a * ⁅x, c⁆ + algebraMap S C ⁅x, a⁆ * c
    rw [← Algebra.smul_def, IsFlatConnection.lie_smul, Algebra.smul_def, Algebra.smul_def,
      add_comm])

section Inverse

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R C] [IsScalarTower k R C]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

attribute [local instance] functionsModule

/-- **The chain rule**: if an element of `L` acts on the functions from `R` as an operator of `R`,
it acts on inverse images of modules by the Leibniz rule. -/
theorem relativeAction_field_tmul {x : L} {P : differentialOperators k R}
    (hP : ∀ r : R, ⁅x, algebraMap R C r⁆ = algebraMap R C ((P : Module.End k R) r))
    (M : ModuleCat.{u} (differentialOperators k R)) (c : C) (m : M) :
    inducedAction M (mulOperator_smul M) ((relativeAction k S hC).field x) (c ⊗ₜ[R] m) =
      ⁅x, c⁆ ⊗ₜ[R] m + c ⊗ₜ[R] (P • m) := by
  refine (inducedAction_derivation M (mulOperator_smul M) ((relativeAction k S hC).field x) (hC x)
    (ι := Unit) (fun _ => 1) (fun _ => ⟨P.1, (mem_operators k R R).2 P.2⟩) (fun r => ?_)
    c m).trans ?_
  · rw [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact hP r
  · rw [Finset.univ_unique, Finset.sum_singleton, mul_one]
    rfl

end Inverse

end SatakeTheory.CoarseFunctor.Detect

end
