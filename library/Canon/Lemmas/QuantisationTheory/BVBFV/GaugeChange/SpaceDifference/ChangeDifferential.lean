/-
The changes made by primitives form a family on the complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Linearity

/-!
# The differential of the changes

For primitives `a` of the representatives on the `A`-side, the changes `d a + a D` have the
differential of the complex.

## Main results

* `QuantisationTheory.BVBFV.extDeriv_changeFormA`
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P}

/-- A change read in its degree under another name. -/
theorem degreeCast_changeFormA (a : PrimitivesA W) (s : W.Res) {q : ℕ} (hs : W.deg s = q) :
    degreeCast q (changeFormA a s).1 = degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) (a s).1) +
      ∑ t, W.differential s t • degreeCast q (a t).1 := by
  subst hs
  exact degreeCast_self _

/-- **The changes on the `A`-side are a family on the complex.** -/
theorem extDeriv_changeFormA (a : PrimitivesA W) (r : W.Res) (x : P.M)
    (w : Fin (W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormA a r).1 x w =
      ∑ s, W.differential r s * wedgeValue [⟨W.deg s, (changeFormA a s).1 x⟩] w := by
  have e : Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormA a r).1 =
      ∑ s, W.differential r s • degreeCast (W.deg r + 1) (changeFormA a s).1 := by
    let d := relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r)
    have h₁ : Manifold.extDeriv (𝓡∂ (n + 1)) (changeFormA a r).1 =
        ∑ s, W.differential r s • degreeCast (W.deg r + 1)
          (Manifold.extDeriv (𝓡∂ (n + 1)) (a s).1) := by
      have hadd : changeFormA a r = (⟨degreeCast (W.deg r) (Manifold.extDeriv _ (a r).1),
            degreeCast_mem_relativeForms _
              ⟨_, extDeriv_mem_relativeForms P.isClopen_aPart (a r)⟩⟩ :
            relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r)) +
          ∑ s, W.differential r s • ⟨degreeCast (W.deg r) (a s).1,
            degreeCast_mem_relativeForms _ (a s)⟩ :=
        Subtype.ext (by simp [changeFormA])
      show d (changeFormA a r) = _
      rw [hadd, map_add, map_sum]
      show Manifold.extDeriv _ (degreeCast _ _) + _ = _
      rw [extDeriv_degreeCast, Manifold.extDeriv_extDeriv (a r).2.1]
      rw [show degreeCast (W.deg r + 1)
        (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r - 1 + 1 + 1)]→L[ℝ] ℝ) = 0 by
          simpa using degreeCast_smul (q := W.deg r + 1) (0 : ℝ)
            (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r - 1 + 1 + 1)]→L[ℝ] ℝ),
        zero_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
      exact congrArg _ (extDeriv_degreeCast _)
    rw [h₁]
    have hcast : ∀ s, W.differential r s • degreeCast (W.deg r + 1) (changeFormA a s).1 =
        W.differential r s • degreeCast (W.deg r + 1) (Manifold.extDeriv (𝓡∂ (n + 1)) (a s).1) +
          ∑ t, (W.differential r s * W.differential s t) • degreeCast (W.deg r + 1) (a t).1 := by
      intro s
      by_cases hD : W.differential r s = 0
      · simp [hD]
      · rw [degreeCast_changeFormA a s (not_imp_comm.1 (W.differential_eq_zero r s) hD), smul_add,
          Finset.smul_sum]
        simp only [smul_smul]
    simp only [hcast, Finset.sum_add_distrib]
    rw [Finset.sum_comm (γ := W.Res)]
    simp only [← Finset.sum_smul, differential_comp, zero_smul, Finset.sum_const_zero, add_zero]
  rw [e]
  refine (map_sum (formEval x w) _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  exact congrArg (W.differential r s * ·) (degreeCast_apply (changeFormA a s).1 x w)

end QuantisationTheory.BVBFV

end
