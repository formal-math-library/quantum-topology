import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Traces of commuting representations

Over an algebraically closed field the trace of a representation in `SL(2, k)` of a group in which
all elements commute is the sum of a character and its inverse.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]

/-- The trace of a representation of a commutative group is a character plus its inverse. -/
theorem exists_units_trace_eq (hc : ∀ g h : G, g * h = h * g) (ρ : G →* SL(2, k)) :
    ∃ c : G →* kˣ, ∀ g, (ρ g).1.trace = c g + ((c g)⁻¹ : kˣ) := by
  let s : Set (Matrix (Fin 2) (Fin 2) k) := Set.range fun g => (ρ g).1
  have := Algebra.isMulCommutative_adjoin k (s := s) <| by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    rw [← SpecialLinearGroup.coe_mul, ← map_mul, hc, map_mul, SpecialLinearGroup.coe_mul]
  let A := Algebra.adjoin k s
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := fun a b => mul_comm' a b }
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  let τ : A →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ k m)
  let mat : G →* A :=
    { toFun := fun g => ⟨(ρ g).1, Algebra.subset_adjoin ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp) }
  let c : G →* kˣ := (τ.toMonoidHom.comp mat).toHomUnits
  refine ⟨c, fun g => ?_⟩
  have h : mat g * mat g = (ρ g).1.trace • mat g - 1 :=
    Subtype.ext (mul_self_eq_trace_smul_sub_one (ρ g).2)
  have h' : (c g : k) * c g = (ρ g).1.trace * c g - 1 := by
    have := congrArg τ h
    rwa [map_mul, map_sub, map_smul, map_one, smul_eq_mul] at this
  have hinv : (c g : k) * ((c g)⁻¹ : kˣ) = 1 := Units.mul_inv _
  linear_combination -(((c g)⁻¹ : kˣ) : k) * h' + ((c g : k) - (ρ g).1.trace) * hinv

end Canon.CharacterVariety
