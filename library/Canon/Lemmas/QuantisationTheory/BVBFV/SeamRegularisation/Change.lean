/-
The image forms of all widths as slices of one family.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Image
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TimeIntegral

/-!
# The family of image forms

The image forms of all widths are the slices of one form on pairs times the logarithm of the
width, the pull-back of the angular form by a smooth map.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.familyMap`: the map.
* `QuantisationTheory.BVBFV.SeamRegularisation.familyPullback`: the pull-backs by it.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamFrame.pullback_slice_family`: the slices.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV
open FieldTheoryResults.BVBFV (angularPullback thomPullback mapDifference contMDiff_mapDifference)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {N : ℕ}
  (A₀ : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
  (es : P.M → EuclideanSpace ℝ (Fin N)) (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N))

/-- The difference of images of all widths, the width being the exponential of the last
variable. -/
def familyMap (p : (P.M × P.M) × ℝ) : P.M × EuclideanSpace ℝ (Fin N) :=
  mapDifference (profileMap es t ν (Real.exp p.2)) (profileMap es t (-ν) (Real.exp p.2)) p.1

/-- The pull-back of a form by the family. -/
def familyPullback {k : ℕ}
    (α : (z : P.M × EuclideanSpace ℝ (Fin N)) →
      TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) z [⋀^Fin k]→L[ℝ] ℝ) :
    (p : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ :=
  Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
    ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (familyMap es t ν) α

variable {A₀ es t ν} {W : Set P.M} (h : IsSeamFrame A₀ es t ν W)

include h in
/-- The family is smooth. -/
theorem IsSeamFrame.contMDiff_familyMap :
    ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) ∞ (familyMap es t ν) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile (Real.exp p.1) p.2 :=
    (Real.contDiff_exp.comp contDiff_fst).mul (contDiff_unitProfile.comp
      (contDiff_snd.div (Real.contDiff_exp.comp contDiff_fst) fun p => Real.exp_ne_zero _))
  have hx : ∀ (ν' : EuclideanSpace ℝ (Fin N)) {f : (P.M × P.M) × ℝ → P.M},
      ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) ∞ f →
      ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
        fun p => profileMap es t ν' (Real.exp p.2) (f p) := fun ν' f hf =>
    (h.contMDiff_horizontal.comp hf).add
      ((hp.contMDiff.comp (contMDiff_snd.prodMk_space (h.contMDiff_height.comp hf))).smul
        contMDiff_const)
  exact (contMDiff_snd.comp contMDiff_fst).prodMk
    ((hx ν (contMDiff_fst.comp contMDiff_fst)).sub (hx (-ν) (contMDiff_snd.comp contMDiff_fst)))

include h in
/-- A slice of the family of angular forms is an image form. -/
theorem IsSeamFrame.pullback_slice_family {ε : ℝ} (hε : 0 < ε) :
    Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (fun q : P.M × P.M => (q, Real.log ε))
        (familyPullback es t ν A₀.angular) =
      imageForm A₀ es t ν ε := by
  rw [familyPullback, ← Manifold.pullback_comp (h.contMDiff_familyMap.mdifferentiable (by simp))
    ((Manifold.contMDiff_slice _).mdifferentiable (by simp))]
  simp only [Function.comp_def, familyMap, Real.exp_log hε]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation
