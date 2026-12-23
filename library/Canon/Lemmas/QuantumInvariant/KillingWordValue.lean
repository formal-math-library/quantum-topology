/-
The quantum trace of a braid word for a representation of a simple Lie algebra, normalised by the
Killing form.
-/
import Canon.QuantumGroup.UhDrinfeldJimboRibbon
import Canon.QuantumInvariant.KillingLinkValue.Lift
import Canon.QuantumInvariant.LinkValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.LaurentSeries

/-!
# The quantum trace of a braid word in the normalisation of the Killing form

Let `g` be a simple Lie algebra over `ℂ` and `ρ : g → End(V)` a representation of finite
dimension. An isomorphism of the h-adic quantum group of `g` onto `U(g)⟦h⟧` that is the identity
modulo `h` makes `V⟦h⟧` a module of the quantum group. The R-matrix followed by the flip braids this
module, `K_{-2ρ}` is its balanced element, and the trace of a braid word with `K_{-2ρ}` on every
strand is the Reshetikhin–Turaev invariant of the closure of the word with its blackboard framing.

## Main definitions

* `QuantumInvariant.IsKillingWordValue ρ L x`: the power series `x` is the trace of a braid word of
  which the framed link `L` is the closure.
-/

open scoped Manifold Kronecker

open PowerSeries

noncomputable section

namespace QuantumInvariant

open QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsKillingWordValue

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- A formal series of square matrices, read as a square matrix of formal series and then of
Laurent series. -/
def laurentMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Hadic.FormalSeries (Matrix κ κ ℂ)) : Matrix κ κ (LaurentSeries ℂ) :=
  Matrix.of fun a b => HahnSeries.ofPowerSeries ℤ ℂ
    (PowerSeries.mk fun d => coeff d (Hadic.FormalSeries.toPowerSeries P) a b)

/-- The action of `U(g)` on `V` that extends `ρ`, in matrices for a basis of `V`. -/
def envelopingMatrix (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).toAlgHom.comp
    (UniversalEnvelopingAlgebra.lift ℂ ρ)

/-- The action of `U(g)⟦h⟧` completely tensored with itself on `V⟦h⟧ ⊗ V⟦h⟧`: `a ⊗̂ b` acts by
`a` on the first factor and by `b` on the second. -/
def pairMatrix (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Hadic.completedTensor ℂ (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) →ₐ[ℂ⟦X⟧]
      Hadic.FormalSeries (Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) ℂ) :=
  Hadic.FormalSeries.tensorLift
    ((Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
      ℂ).toAlgHom.comp (Algebra.TensorProduct.includeLeft.comp (envelopingMatrix ρ)))
    ((Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
      ℂ).toAlgHom.comp (Algebra.TensorProduct.includeRight.comp (envelopingMatrix ρ)))
    fun a b => (((Commute.one_right (envelopingMatrix ρ a)).tmul
      (Commute.one_left (envelopingMatrix ρ b))).map
        (Matrix.kroneckerAlgEquiv (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V))
          ℂ).toAlgHom)

variable [FiniteDimensional ℂ g] {I : Type} [Fintype I] [DecidableEq I]
  {𝔥 : LieSubalgebra ℂ g} {C : CartanDatum I} {t : ℂ⟦X⟧}

variable (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))

/-- The braiding of `V⟦h⟧` with itself, in matrices: the action of `R`, read through `ψ` and
`ρ`, followed by the exchange of the two factors, `x ⊗ y ↦ ∑ β y ⊗ α x` for `R = ∑ α ⊗ β`. -/
def braidingMatrix (R : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)) :
    Matrix (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V)) (LaurentSeries ℂ) :=
  (laurentMatrix (pairMatrix ρ
    (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom R))).submatrix Prod.swap id

/-- The action on `V⟦h⟧` of an element of the quantum group, read through `ψ` and `ρ`, as a
matrix. -/
def actionMatrix (u : UhB ℂ C t) :
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) (LaurentSeries ℂ) :=
  laurentMatrix (Hadic.FormalSeries.map (envelopingMatrix ρ) (ψ u))

end IsKillingWordValue

open IsKillingWordValue in
/-- The power series `x` is the trace of a braid word `w` of which the framed link `L` is the
closure with its blackboard framing: the trace, on the `n`-th tensor power of `V⟦h⟧`, of the
braidings along `w` followed by `K_{-2ρ}` on every factor.  The quantum group, with its R-matrix, is
that of `QuantumGroup.UhB.drinfeldJimboRibbon` for some Chevalley generators `b` of `g`, and `V⟦h⟧`
is a module of it through an isomorphism `ψ` onto `U(g)⟦h⟧` that is the identity on the generators
modulo `h`. -/
def IsKillingWordValue {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (x : ℂ⟦X⟧) : Prop :=
  ∃ (r : ℕ) (𝔥 : LieSubalgebra ℂ g) (b : LieAlgebra.Basis (Fin r) 𝔥) (C : CartanDatum (Fin r))
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
    (w₀ : List (Fin r)) (hw₀ : C.IsLongestWord w₀) (i : Fin r)
    (ψ : UhB ℂ C (UhB.killingParameter b C i) ≃ₐ[ℂ⟦X⟧]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)),
    IsKillingLinkValue.IsLift b ψ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
        Braid.IsFramedClosure w L e ∧
          HahnSeries.ofPowerSeries ℤ ℂ x =
            (IsLinkValue.powOp (actionMatrix ρ ψ
                (UhB.rootK ℂ C (UhB.killingParameter b C i) (-C.twoRho) :
                  UhB ℂ C (UhB.killingParameter b C i))) *
              IsLinkValue.wordOp
                (braidingMatrix ρ ψ (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).1.1) w :
              Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
                (LaurentSeries ℂ)).trace

end QuantumInvariant

end
