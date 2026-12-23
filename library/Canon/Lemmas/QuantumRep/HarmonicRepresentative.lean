/-
The harmonic representatives of the twisted cohomology of a surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Periods
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Periods

/-!
# Harmonic representatives

The theorem of Hodge for the first cohomology of a Riemann surface with values in the adjoint bundle
of a flat connection: the periods of the harmonic forms represent every class once.

## Main results

* `QuantumRep.SUn.exists_harmonicPeriod_and_unique`
-/

open FlatConnection FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups UpperHalfPlane

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **Harmonic representatives.**  At a point of Teichmüller space every class of `H¹(π, ad ρ)`,
given by a cocycle `c`, is the class of the periods of exactly one harmonic form: these periods
differ from `c` by the coboundary of a skew-Hermitian matrix `X` of trace zero. -/
theorem exists_harmonicPeriod_and_unique (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (ρ : IrreducibleRep g n d) (c : ρ.tangentCocycles) :
    ∃ (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (hf : IsAdjointDifferential h ρ f),
      (∃ X : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ X.trace = 0 ∧ ∀ x,
        harmonicPeriod h hh hf (PresentedGroup.of (some x)) = c.1 (FreeGroup.of x) +
          (ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)) - X)) ∧
      ∀ (f' : ℂ → Matrix (Fin n) (Fin n) ℂ) (hf' : IsAdjointDifferential h ρ f'),
        (∃ X : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ X.trace = 0 ∧ ∀ x,
          harmonicPeriod h hh hf' (PresentedGroup.of (some x)) = c.1 (FreeGroup.of x) +
            (ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x)) - X)) →
        ∀ z : ℍ, f' z = f z := by
  obtain ⟨f, hf, X, hX, hX0, hc⟩ := exists_harmonicPeriod_eq_add_coboundary hg hh ρ c
  refine ⟨f, hf, ⟨X, hX, hX0, hc⟩, ?_⟩
  rintro f' hf' ⟨X', -, -, hc'⟩ z
  have h0 := eq_zero_of_harmonicPeriod_eq_coboundary hg hh
    (isAdjointDifferential_add hf' (hf.const_smul ((-1 : ℝ) : ℂ))) (X := X' - X) (fun x => by
      rw [harmonicPeriod_add hh hf' (hf.const_smul _), harmonicPeriod_smul hh hf, hc, hc', mul_sub,
        sub_mul, neg_one_smul]
      abel) z
  simpa [add_neg_eq_zero] using h0

end QuantumRep.SUn
