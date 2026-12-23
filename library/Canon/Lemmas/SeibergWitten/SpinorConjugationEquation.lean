/-
Conjugated configurations solve the equations of the conjugated field.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Equations of conjugated configurations

A map `g` to the unit quaternions which conjugates the direction of `u` into that of `v` carries a
smooth configuration `(ψ, a)` to `(ψ g, a + θ)`, whose jet is the conjugated jet, so solutions
of the equations of `u` go to solutions of those of `v`.

## Main results

* `SeibergWitten.seibergWittenAt_conjugated`: the equations.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}
  {f : M → ℍ[ℝ] × (Fin 3 → ℝ)}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The conjugated configuration is smooth. -/
theorem contMDiff_conjugated (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞
      fun x => ((f x).1 * g x, (f x).2 + conjugationForm he u g x) :=
  (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf) hg).prodMk_space
    (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf).add
      (contMDiff_conjugationForm hdir hg))

/-- The equations at a conjugated configuration are those at the configuration, with the spinor
component multiplied by `g`. -/
theorem seibergWittenAt_conjugated_eq (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    seibergWittenAt he v η x (((f x).1 * g x, (f x).2 + conjugationForm he u g x), fun i =>
      frameDeriv e i (fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y)) x) =
      ((seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)).1 * g x,
        (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)).2) := by
  set p := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set q := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hs := contMDiff_conjugated hdir hg hf
  have hj : (((f x).1 * g x, (f x).2 + conjugationForm he u g x), fun i =>
      frameDeriv e i (fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y)) x) =
      conjugationJet he u g x (f x, fun i => frameDeriv e i f x) := by
    refine Prod.ext rfl (funext fun i => Prod.ext ?_ ?_)
    · refine ((frameDeriv_clm_apply e i p (hs.mdifferentiableAt (by simp))).symm).trans ?_
      show frameDeriv e i (fun y => p (f y) * g y) x = _
      rw [frameDeriv_fun_mul e i (p := fun y => p (f y))
        ((p.contMDiff.comp hf).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
        add_comm, frameDeriv_clm_apply e i p (hf.mdifferentiableAt (by simp))]
      rfl
    · refine ((frameDeriv_clm_apply e i q (hs.mdifferentiableAt (by simp))).symm).trans ?_
      show frameDeriv e i (fun y => q (f y) + conjugationForm he u g y) x = _
      rw [frameDeriv_fun_add e i (f := fun y => q (f y))
        ((q.contMDiff.comp hf).mdifferentiableAt (by simp))
        ((contMDiff_conjugationForm hdir hg).mdifferentiableAt (by simp)),
        frameDeriv_clm_apply e i q (hf.mdifferentiableAt (by simp))]
      rfl
  rw [hj, seibergWittenAt_conjugationJet hdir hn hg hg1 h η x]

/-- **The equations go over by conjugation.** -/
theorem seibergWittenAt_conjugated (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M}
    (heq : seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0) :
    seibergWittenAt he v η x (((f x).1 * g x, (f x).2 + conjugationForm he u g x), fun i =>
      frameDeriv e i (fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y)) x) = 0 := by
  rw [seibergWittenAt_conjugated_eq hdir hn hg hg1 h hf η x, heq]
  simp

end SeibergWitten

end
