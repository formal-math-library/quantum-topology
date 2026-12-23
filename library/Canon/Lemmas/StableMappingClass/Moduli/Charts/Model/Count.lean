/-
The dimension of the chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Dimension

/-!
# The dimension of a slice

The model curves of a cover with many poles have `3 g - 3 + n` more parameters than the cover has
deformations on a fixed curve, which are the moved poles and the functions with those poles.

## Main results

* `CoverDiscs.paramDim_eq`, `CoverDiscs.Normalises.add_finrank_eq_paramDim`.
-/

open Set RiemannSurface Module

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The number of parameters: one per critical point, two per node, one per mark. -/
theorem paramDim_eq : F.paramDim = F.crit + 2 * C.nodes + n := by
  simp [paramDim, Module.finrank_prod, Module.finrank_pi_fintype]
  omega

variable {F}

/-- **The dimension of a slice.** -/
theorem Normalises.add_finrank_eq_paramDim {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
    (hF : F.Normalises f P r)
    (hg : 2 < 2 * g + n)
    (hmany : ∀ x, 2 * finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
      ((P : Set C.carrier) ∩ connectedComponent x).ncard) :
    (3 * g + n - 3) +
        (P.card + finrank ℂ (polarFunctions C.node (Subtype.val : P → C.carrier))) =
      F.paramDim := by
  have h := hF.parameter_count hmany
  rw [F.paramDim_eq]
  omega

end StableMappingClass.Moduli.CoverDiscs
