/-
Conjugations of configurations read in another frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftResidual
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.SpinorConjugationEquation

/-!
# Conjugations read in another frame

The one-form of a conjugation is one form in all frames in which the fields have the same
directions, so configurations which are conjugate in one frame are conjugate when they are read
in the other.  The residual of the equations has one norm at conjugate configurations.

## Main results

* `SeibergWitten.Cylinder.frameMatrix_mulVec_conjugationForm`: the one-forms.
* `SeibergWitten.Cylinder.IsConjugate.read`: conjugate configurations read in another frame.
* `SeibergWitten.Cylinder.IsConjugate.norm_seibergWittenAt`: the norm of the residual.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u u' v v' : (x : M) → TangentSpace I x}

/-- **The one-form of a conjugation** is one form in both frames. -/
theorem frameMatrix_mulVec_conjugationForm (hdir : direction he' u' = direction he u)
    (g : M → ℍ[ℝ]) (x : M) :
    frameMatrix he' e x *ᵥ conjugationForm he' u' g x = conjugationForm he u g x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, conjugationForm, mulFrameVec, hdir,
    frameDeriv_eq_sum_frameMatrix_smul he' e i g x, Fin.sum_univ_three, imVec, add_mul,
    smul_mul_assoc]
  simp
  ring

/-- **Conjugate configurations read in another frame** in which the fields have the same
directions are conjugate. -/
theorem IsConjugate.read (hu : direction he' u' = direction he u)
    (hv : direction he' v' = direction he v) {f' h' : M → C₇}
    (h : IsConjugate he' (u', f') (v', h')) :
    IsConjugate he (u, fun y => ((f' y).1, frameMatrix he' e y *ᵥ (f' y).2))
      (v, fun y => ((h' y).1, frameMatrix he' e y *ᵥ (h' y).2)) := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := h
  simp only at hgc hgf
  refine ⟨g, hg, hg1, fun x => ?_, fun x => ?_⟩
  · show imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x
    rw [← hu, ← hv]
    exact hgc x
  · simp only [hgf x, Matrix.mulVec_add, frameMatrix_mulVec_conjugationForm hu g x]

/-- **The residual has one norm** at conjugate configurations. -/
theorem IsConjugate.norm_seibergWittenAt [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {f h : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hc : IsConjugate he (u, f) (v, h))
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    ‖seibergWittenAt he v η x (h x, fun i => frameDeriv e i h x)‖ =
      ‖seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)‖ := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := hc
  obtain rfl : h = fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y) := funext hgf
  have h1 : ‖g x‖ = 1 := by
    have h2 := (Quaternion.normSq_eq_norm_mul_self (g x)).symm.trans (hg1 x)
    nlinarith [norm_nonneg (g x)]
  rw [seibergWittenAt_conjugated_eq hdir hn hg hg1 hgc hf η x, Prod.norm_mk, norm_mul, h1,
    mul_one, ← Prod.norm_def]

end SeibergWitten.Cylinder

end
