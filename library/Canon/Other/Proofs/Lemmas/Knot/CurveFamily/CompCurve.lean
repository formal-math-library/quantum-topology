import Canon.Other.Proofs.Knot.KnotType
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Knots carried by maps of space

A map that is smooth, injective and of injective differential on an open set carries a knot in
that set to a knot.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Knot

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A smooth injective map with injective differential on an open set carries a knot in the set
to a knot. -/
theorem exists_curve_eq_comp {ψ : V → V} {U : Set V} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hinj : InjOn ψ U) (hd : ∀ x ∈ U, Injective (fderiv ℝ ψ x)) (K : Knot)
    (hK : range K.curve ⊆ U) : ∃ K' : Knot, K'.curve = ψ ∘ K.curve := by
  have hmem : ∀ t, K.curve t ∈ U := fun t => hK (mem_range_self t)
  have hsm : ∀ t, ContDiffAt ℝ ∞ ψ (K.curve t) := fun t => hψ.contDiffAt (hU.mem_nhds (hmem t))
  refine ⟨Knot.ofCurve (ψ ∘ K.curve) ?_ (fun t => congrArg ψ (K.periodic_curve t)) (fun t => ?_)
    (fun s t e => K.coe_eq_of_curve_eq (hinj (hmem s) (hmem t) e)), rfl⟩
  · exact contDiff_iff_contDiffAt.2 fun t => (hsm t).comp t K.contDiff_curve.contDiffAt
  · rw [fderiv_comp_deriv t ((hsm t).differentiableAt (by simp))
      (K.contDiff_curve.differentiable (by simp) t)]
    exact fun e => K.deriv_curve_ne_zero t (hd _ (hmem t) (e.trans (map_zero _).symm))

end Canon.Knot

end
