/-
Linear maps on the entries of one loop of a surface.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# Point functionals

* `StatementNotions.SmallHopf.IsPointFunctional`: linear maps on the entries of a loop that are
  linear over the functions of its point.
* `StatementNotions.SmallHopf.IsAverage`: those that integrate over the small quantum group.
* `StatementNotions.SmallHopf.quantumTrace`: the quantum trace on an object.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries)

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The trace of an endomorphism times `K_(-μ)`. -/
def quantumTrace (μ : Λ →+ ℤ) (V : FreeLusztigRep G ℂ q) :
    Module.Dual ℂ (Module.End ℂ V.obj.V) :=
  LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ (rep V (K G q (-μ)))

variable {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The loop `b n` or `a n` with a given point. -/
abbrev placeLoop : Loops g → SurfaceLoop g :=
  Sum.elim SurfaceLoop.b SurfaceLoop.a

variable (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g)

/-- A linear map on the entries of a loop is a **point functional** if it is linear over the
functions of the point of the loop, which is `x_n` for `b n` and the inverse of `y_n` for `a n`. -/
def IsPointFunctional (s : Loops g) (ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G) : Prop :=
  ∀ h, ∀ x ∈ loopEntries D g (placeLoop s), ψ (Fr ((invertedPoint G g s).hom h) * x) = h * ψ x

/-- A linear map on the entries of a loop is an **average** if it takes them to those of the matrix
of the loop times `t`, as functions of the point of the loop. -/
def IsAverage (t : SmallHopf G q) (s : Loops g)
    (ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G) : Prop :=
  ∀ W ξ, Fr ((invertedPoint G g s).hom (ψ (entriesOf (loopMatrix D g (placeLoop s) W) ξ))) =
    entriesOf (loopMatrix D g (placeLoop s) W * (rep W t ⊗ₜ[ℂ] 1)) ξ

end StatementNotions.SmallHopf
