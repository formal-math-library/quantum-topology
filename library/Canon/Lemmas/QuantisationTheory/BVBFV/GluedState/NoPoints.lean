/-
Kernels on no points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Unique

/-!
# Kernels on no points

A kernel on no points of a seam is a number, and the product of two kernels is the product of the
numbers.

## Main results

* `QuantisationTheory.BVBFV.GluedState.kernelProduct_noPoints`
-/

open BVBFV

set_option maxSynthPendingDepth 3

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}

/-- The product of two kernels on no points has the product of their values. -/
theorem kernelProduct_noPoints (κ κ' : SeamKernel G 0)
    (fs : (Fin 0 → G.S) → List (HomForm (PowerVector n 0))) (hfs : ∀ y, fs y = []) (x y w) :
    kernelProduct G κ κ' x y w = kernelIntegrand G fs κ x y w * kernelIntegrand G fs κ' x y w := by
  obtain ⟨r, a, a'⟩ := κ
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [kernelProduct, kernelIntegrand, hfs, List.nil_append, List.singleton_append,
      wedgeValue_cons_scalar]
    rw [wedgeValue_nil, if_pos (by simp)]
    push_cast
    ring
  · have h0 : ∀ c v, wedgeValue ((⟨r, v⟩ : HomForm (PowerVector n 0)) :: c)
        (fun a => (w a).2) = 0 := fun c v => dif_neg (by simp [degreeSum]; omega)
    simp [kernelProduct, kernelIntegrand, hfs, h0]

end QuantisationTheory.BVBFV.GluedState
