/-
Velocities along a disc and their values in the complex frame.
-/
import Canon.KnotContact.InsertedOperator
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.KnotContact.LinearisedStrip

/-!
# Velocities along a disc

## Main results

* `Supplements.complexFrame_frameField`: the complex frame takes a velocity in the frame back.
* `Supplements.hasDerivAt_comp_path`: a disc along a path in the half plane.
* `Supplements.map_smul_of_mem_discForms`: equations on velocities are homogeneous.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Supplements

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)

/-- The complex frame takes a velocity along a disc, written in this frame, back. -/
theorem complexFrame_frameField {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (V : ℂ → Phase) :
    complexFrame J (D.toFun z) (frameField J D.toFun (puncturedHalf D.puncture) V z) = V z := by
  have h := FurtherNotions.ConormalCaps.bijective_complexFrame D.cylindrical (D.fibre_ne_zero z hz)
  obtain ⟨ζ, hζ⟩ := h.2 (V z)
  rw [frameField, if_pos hz, inverse_eq_of_bijective h hζ, hζ]

/-- The velocity of a disc along a path in the half plane. -/
theorem hasDerivAt_comp_path {γ : ℝ → ℂ} {v : ℂ} (hz : γ 0 ∈ puncturedHalf D.puncture)
    (hγ : HasDerivAt γ v 0) (h : ∀ t, γ t ∈ upperHalf) :
    HasDerivAt (fun t => D.toFun (γ t)) (fderivWithin ℝ D.toFun upperHalf (γ 0) v) 0 := by
  have h1 : puncturedHalf D.puncture ∈ 𝓝[upperHalf] γ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_all.2 fun i => isOpen_compl_singleton.mem_nhds (hz.2 i))] with w hw hw'
    exact ⟨hw, hw'⟩
  exact hasDerivWithinAt_univ.1 <| (((D.contDiffOn _ hz).mono_of_mem_nhdsWithin
    h1).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt (s := univ)
      (0 : ℝ) hγ.hasDerivWithinAt fun t _ => h t

/-- Combinations of evaluations are homogeneous. -/
theorem map_smul_of_mem_discForms {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms x) (a : ℝ) (ξ : ℂ → Vec) : q (a • ξ) = a * q ξ := by
  refine Submodule.span_induction (p := fun q _ => q (a • ξ) = a * q ξ) ?_ (by simp)
    (fun f g _ _ hf hg => by simp [hf, hg, mul_add])
    (fun r f _ hf => by simp [hf, mul_left_comm]) hq
  rintro q ⟨z, -, ℓ, rfl⟩
  simp

end Supplements
