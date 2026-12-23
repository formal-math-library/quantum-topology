import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.CharacterVariety.Representation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The Liouville measure of the SU(2) character space of a surface group

The classes of irreducible representations of a surface group in `SU(2)` form a manifold of
dimension `6g - 6`, with Goldman's symplectic form `ω`. The measure of its volume form
`ω^(3g-3) / (3g-3)!` has, in coordinates, the density `√|det ω|`.

## Main definitions

* `Canon.CharacterVariety.SUTwoCharacterSpace`: classes of irreducible representations;
* `Canon.CharacterVariety.SUTwoCharacterSpace.traceAt`: the trace functions on it;
* `Canon.CharacterVariety.IsLiouvilleMeasure`: the measure of the Liouville volume form.
-/

noncomputable section

open Matrix MeasureTheory
open scoped MatrixGroups ContDiff

namespace Canon.CharacterVariety

variable (π : Type*) [Group π]

/-- The inclusion of `SU(2)` in `SL(2, ℂ)`. -/
def suTwoToSLTwo : specialUnitaryGroup (Fin 2) ℂ →* SL(2, ℂ) where
  toFun A := ⟨A.1, (mem_specialUnitaryGroup_iff.1 A.2).2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The representations of a group in `SU(2)` which leave no line of `ℂ²` invariant. -/
def IrreducibleSUTwoRep : Type _ :=
  {ρ : π →* specialUnitaryGroup (Fin 2) ℂ // IsIrreducible (suTwoToSLTwo.comp ρ)}

instance : TopologicalSpace (IrreducibleSUTwoRep π) :=
  TopologicalSpace.induced (fun ρ => ⇑ρ.1) inferInstance

/-- Conjugacy of irreducible representations in `SU(2)`, as a setoid. -/
instance conjugationSetoid : Setoid (IrreducibleSUTwoRep π) where
  r ρ σ := ∃ k : specialUnitaryGroup (Fin 2) ℂ, ∀ x, σ.1 x = k * ρ.1 x * k⁻¹
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => by simp⟩,
      fun ⟨k, h⟩ => ⟨k⁻¹, fun x => by rw [h x]; group⟩,
      fun ⟨k, h⟩ ⟨l, h'⟩ => ⟨l * k, fun x => by rw [h' x, h x]; group⟩⟩

/-- The space of conjugacy classes of irreducible representations of a group in `SU(2)`.

-/
def SUTwoCharacterSpace : Type _ :=
  Quotient (conjugationSetoid π)

instance : TopologicalSpace (SUTwoCharacterSpace π) :=
  inferInstanceAs (TopologicalSpace (Quotient (conjugationSetoid π)))

instance : MeasurableSpace (SUTwoCharacterSpace π) := borel _

instance : BorelSpace (SUTwoCharacterSpace π) := ⟨rfl⟩

variable {π}

/-- The class of an irreducible representation. -/
def SUTwoCharacterSpace.mk (ρ : IrreducibleSUTwoRep π) : SUTwoCharacterSpace π :=
  Quotient.mk _ ρ

/-- The function `[ρ] ↦ tr ρ(x)` on classes of irreducible `SU(2)` representations.

-/
def SUTwoCharacterSpace.traceAt (x : π) : SUTwoCharacterSpace π → ℝ :=
  Quotient.lift (fun ρ => (Matrix.trace (ρ.1 x : Matrix (Fin 2) (Fin 2) ℂ)).re) fun ρ σ ⟨k, h⟩ => by
    show _ = (Matrix.trace (σ.1 x : Matrix (Fin 2) (Fin 2) ℂ)).re
    rw [h x, Submonoid.coe_mul, Submonoid.coe_mul, trace_mul_cycle]
    have e : ((k⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 := congrArg Subtype.val (inv_mul_cancel k)
    rw [e, one_mul]

variable {g n : ℕ}

/-- A smooth family of irreducible representations over an open set of `ℝⁿ`, no two members of
which are conjugate: a parametrisation of a piece of the space of classes.

-/
structure IsClassParametrisation (U : Set (Fin n → ℝ))
    (φ : (Fin n → ℝ) → IrreducibleSUTwoRep π) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- Each matrix entry varies smoothly. -/
  contDiffOn : ∀ x i j,
    ContDiffOn ℝ ∞ (fun t => ((φ t).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) U
  /-- Different parameters give different classes. -/
  injOn : U.InjOn fun t => SUTwoCharacterSpace.mk (φ t)

/-- The cocycle `x ↦ (∂ₖ φ(x)) φ(x)⁻¹` of the velocity of a family in its `k`th parameter. -/
def velocityCocycle (φ : (Fin n → ℝ) → IrreducibleSUTwoRep π) (t : Fin n → ℝ) (k : Fin n)
    (x : π) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.of fun i j =>
      fderiv ℝ (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t (Pi.single k 1)) *
    star ((φ t).1 x : Matrix (Fin 2) (Fin 2) ℂ)

/-- The density `√|det ω(∂ₖ, ∂ₗ)|` of the Liouville volume form in the parameters of a family. -/
def liouvilleDensity (a b : Fin g → π) (φ : (Fin n → ℝ) → IrreducibleSUTwoRep π)
    (t : Fin n → ℝ) : ℝ :=
  Real.sqrt |(Matrix.of fun k l =>
    goldmanForm a b (φ t).1 (velocityCocycle φ t k) (velocityCocycle φ t l)).det|

/-- `ν` is the Liouville measure of the symplectic manifold of classes of irreducible `SU(2)`
representations of a surface group of genus `g`, that of the volume form `ω^(3g-3)/(3g-3)!` of
Goldman's form `ω`: in every parametrisation by an open set of `ℝ^(6g-6)` it has density
`√|det ω|`, and countably many parametrisations with open images cover the space.

-/
structure IsLiouvilleMeasure (a b : Fin g → π) (ν : Measure (SUTwoCharacterSpace π)) : Prop where
  /-- The group is that of a closed surface of genus `g`: `a` and `b` generate it subject to the
  single relation that the product of their commutators is the neutral element. -/
  isStandard : IsStandardSurfaceGenerators a b
  /-- The density in every parametrisation. -/
  measure_image : ∀ (U : Set (Fin (6 * g - 6) → ℝ))
    (φ : (Fin (6 * g - 6) → ℝ) → IrreducibleSUTwoRep π), IsClassParametrisation U φ →
      ∀ V ⊆ U, MeasurableSet V →
        ν ((fun t => SUTwoCharacterSpace.mk (φ t)) '' V) =
          ∫⁻ t in V, ENNReal.ofReal (liouvilleDensity a b φ t)
  /-- Countably many parametrisations cover the space. -/
  exists_cover : ∃ C : Set (Set (Fin (6 * g - 6) → ℝ) ×
      ((Fin (6 * g - 6) → ℝ) → IrreducibleSUTwoRep π)), C.Countable ∧
    (∀ p ∈ C, IsClassParametrisation p.1 p.2 ∧
      IsOpen ((fun t => SUTwoCharacterSpace.mk (p.2 t)) '' p.1)) ∧
    ∀ c, ∃ p ∈ C, c ∈ (fun t => SUTwoCharacterSpace.mk (p.2 t)) '' p.1

end Canon.CharacterVariety

end
