/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TwistFrame
import Canon.Lemmas.FurtherProofs.LaszloRoute.ComparisonFamilies

/-!
# Values of holomorphic sections at reducible classes

A holomorphic section over the moduli space extends continuously to the reducible classes.  Its
values there are those of its vacuum as well.

## Main results

* `LaszloRoute.exists_vacuaFibre_equiv`: the vacua and the values of their sections.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloRoute

variable {g N : ℕ}

/-- **The values of the section of a vacuum** at all classes. -/
theorem exists_vacuaFibre_equiv (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) (k : ℕ+) :
    ∃ e : vacuaFibre hN k (mirrorMarking h) ≃ₗ[ℂ] Q.verlindeFibre k h hh,
      ∀ (φ : vacuaFibre hN k (mirrorMarking h)) (F : Q.Total → ℂ), Continuous F →
        (∀ p : IrrTotal Q, F p.1 = (e φ).1 p) → ∀ (ρ : Rep g N) (w : List (RootFactor N))
          (p : Q.Total), Glues h ρ w → Q.proj p = ρ.toModuli →
            (F p = 0 ↔ φ.1 (loopOrbitVector hN k w) = 0) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨W, κ, h0, hκ⟩ := FurtherProofs.LaszloSection.exists_comparisonFamily (T := ℝ) Q hN
    (h := fun _ => h) (fun _ => hh) (fun _ _ _ => contDiff_const) 0
  have hκ := hκ.isComparison (fun _ _ _ => contDiff_const) h0
  obtain ⟨e, he⟩ := hκ.exists_linearEquiv k
  refine ⟨e.symm, fun φ F hF hFe ρ w p hw hp => ?_⟩
  obtain ⟨F', hF', hφ⟩ := hκ.exists_section k φ.1 φ.2
  have hirr : Dense (irreducibleModuli g N 0) :=
    (LaszloCone.hasConeCharts Q.two_le_genus Q.rank_pos).dense
  rw [hF.ext_on (dense_preimage_proj hirr) hF'.1 fun q hq => ?_, hφ ρ w p hw hp, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (hκ.ne_zero ρ w p hw hp))]
  obtain ⟨ρ', hρ'⟩ := Quotient.exists_rep (Q.proj q)
  obtain ⟨w', hw'⟩ := exists_glues Q.two_le_genus hh ρ'
  rw [hFe ⟨q, hq⟩, hφ ρ' w' q hw' hρ'.symm, he (e.symm φ) ρ' w' ⟨q, hq⟩ hw' hρ'.symm,
    e.apply_symm_apply]

end LaszloRoute
