/-
Differentiable configurations in a rotated frame.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Monopole

/-!
# Rotation of differentiable configurations

For two frames which differ by a rotation `A` at every point a differentiable configuration
`(ψ, a)` of the first becomes `(rotQ A ψ, A (a - β))`.  Its jet in the second frame is the rotated
jet, so the pointwise equations go over.

## Main definitions

* `SeibergWitten.rotatedConfiguration`: the configuration.

## Main results

* `SeibergWitten.rotatedJet_eq_jet_rotatedConfiguration`: its jet.
* `SeibergWitten.seibergWittenAt_rotatedConfiguration`: the equations at a point.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- A configuration of `e` in the frame `e'`. -/
def rotatedConfiguration (he : IsLocalFrameOn I E ∞ e univ) (e' : Fin 3 → (x : M) → TangentSpace I x)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) (x : M) :
    ℍ[ℝ] × (Fin 3 → ℝ) :=
  (rotQ (frameMatrix he e' x) (ψ x),
    fun m => ∑ n, frameMatrix he e' x m n * (a x n - frameRotationForm he e' u n x))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- **The jet of the rotated configuration is the rotated jet.** -/
theorem rotatedJet_eq_jet_rotatedConfiguration [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (ha : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) a x) :
    rotatedJet he e' u x ((ψ x, a x), fun k => (frameDeriv e k ψ x, frameDeriv e k a x)) =
      (rotatedConfiguration he e' u ψ a x, fun i =>
        (frameDeriv e' i (fun y => (rotatedConfiguration he e' u ψ a y).1) x,
          frameDeriv e' i (fun y => (rotatedConfiguration he e' u ψ a y).2) x)) := by
  have hA' : MDifferentiableAt I 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
      (fun y j l => frameMatrix he e' y j l) x :=
    (contMDiff_frameMatrix_pi he he').mdifferentiableAt (by simp)
  refine Prod.ext rfl (funext fun i => Prod.ext ?_ (funext fun j => ?_))
  · simp only [rotatedJet, rotatedConfiguration]
    rw [frameDeriv_eq_sum_frameMatrix_smul he e' i]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hre : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => reQL (ψ y)) x :=
      (reQL.hasFDerivAt.differentiableAt.mdifferentiableAt).comp x hψ
    have him : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
        (fun y => rotImL (fun j l => frameMatrix he e' y j l) (ψ y)) x :=
      (rotImL.isBoundedBilinearMap.differentiableAt (_, _)).mdifferentiableAt.comp x
        (hA'.prodMk_space hψ)
    rw [show (fun y => rotQ (frameMatrix he e' y) (ψ y)) = fun y =>
      reQL (ψ y) + rotImL (fun j l => frameMatrix he e' y j l) (ψ y) from
        funext fun y => rotQ_eq_reQL_add_rotImL _ _,
      frameDeriv_fun_add e k hre him, frameDeriv_clm_apply e k reQL hψ,
      frameDeriv_fun_bilin e k rotImL hA' hψ, rotImL_frameDeriv_frameMatrix he he' hA, rotQ_add,
      rotQ_eq_reQL_add_rotImL _ (frameDeriv e k ψ x)]
    abel
  · show _ = frameDeriv e' i (fun y m => ∑ n, frameMatrix he e' y m n *
      (a y n - frameRotationForm he e' u n y)) x j
    have hl : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => a y l - frameRotationForm he e' u l y) x :=
      fun l => (((ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.differentiableAt
          |>.mdifferentiableAt).comp x ha).sub
        ((contMDiff_frameRotationForm he he' hu hu0 l).mdifferentiableAt (by simp))
    have hm : ∀ m l, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he e' y m l) x :=
      fun m l => (contMDiff_frameMatrix he he' m l).mdifferentiableAt (by simp)
    have hp : ∀ m l, MDifferentiableAt I 𝓘(ℝ)
        (fun y => frameMatrix he e' y m l * (a y l - frameRotationForm he e' u l y)) x :=
      fun m l => (hm m l).mul (hl l)
    have hsum : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y m => ∑ n, frameMatrix he e' y m n *
        (a y n - frameRotationForm he e' u n y)) x :=
      by
      have hs : ∀ m, MDifferentiableAt I 𝓘(ℝ) (fun y => ∑ n, frameMatrix he e' y m n *
          (a y n - frameRotationForm he e' u n y)) x := fun m => by
        simp only [Fin.sum_univ_three]
        exact (hp m 0).add (hp m 1) |>.add (hp m 2)
      have h2 := ((hs 0).smul (mdifferentiableAt_const (c := (Pi.single 0 1 : Fin 3 → ℝ)))).add
        ((hs 1).smul (mdifferentiableAt_const (c := (Pi.single 1 1 : Fin 3 → ℝ)))) |>.add
        ((hs 2).smul (mdifferentiableAt_const (c := (Pi.single 2 1 : Fin 3 → ℝ))))
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => funext fun m => ?_)
      fin_cases m <;> simp
    have h1 := frameDeriv_clm_apply e' i
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) hsum
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [← h1]
    simp only [Fin.sum_univ_three]
    have h01 : MDifferentiableAt I 𝓘(ℝ) (fun y =>
        frameMatrix he e' y j 0 * (a y 0 - frameRotationForm he e' u 0 y) +
          frameMatrix he e' y j 1 * (a y 1 - frameRotationForm he e' u 1 y)) x :=
      (hp j 0).add (hp j 1)
    rw [frameDeriv_fun_add e' i h01 (hp j 2), frameDeriv_fun_add e' i (hp j 0) (hp j 1),
      frameDeriv_fun_mul e' i (hm j 0) (hl 0), frameDeriv_fun_mul e' i (hm j 1) (hl 1),
      frameDeriv_fun_mul e' i (hm j 2) (hl 2)]
    have hd : ∀ l, frameDeriv e' i (fun y => a y l - frameRotationForm he e' u l y) x =
        ∑ k, frameMatrix he e' x i k *
          (frameDeriv e k a x l - frameDeriv e k (frameRotationForm he e' u l) x) := fun l => by
      rw [frameDeriv_eq_sum_frameMatrix_smul he e' i]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := frameDeriv_clm_apply e k
        (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) ha
      simp only [ContinuousLinearMap.proj_apply] at h2
      have hal : MDifferentiableAt I 𝓘(ℝ) (fun y => a y l) x :=
        ((ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.differentiableAt
          |>.mdifferentiableAt).comp x ha
      have h3 := (hal.hasMFDerivAt.sub ((contMDiff_frameRotationForm he he' hu hu0 l).mdifferentiableAt
        (x := x) (by simp)).hasMFDerivAt).mfderiv
      rw [smul_eq_mul, ← h2]
      exact congrArg (frameMatrix he e' x i k * ·)
        (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e k x)) h3)
    simp only [rotatedJet, hd, Fin.sum_univ_three]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- **The equations of the rotated configuration** at a point. -/
theorem seibergWittenAt_rotatedConfiguration [FiniteDimensional ℝ E]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) ψ x) (ha : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) a x)
    (h : seibergWittenAt he u η x
      ((ψ x, a x), fun k => (frameDeriv e k ψ x, frameDeriv e k a x)) = 0) :
    seibergWittenAt he' u η x (rotatedConfiguration he e' u ψ a x, fun i =>
      (frameDeriv e' i (fun y => (rotatedConfiguration he e' u ψ a y).1) x,
        frameDeriv e' i (fun y => (rotatedConfiguration he e' u ψ a y).2) x)) = 0 := by
  rw [← rotatedJet_eq_jet_rotatedConfiguration he he' hA hu hu0 hψ ha,
    seibergWittenAt_rotatedJet he he' hA hdet hu hu0 η x, h]
  refine Prod.ext (rotQ_zero _) (funext fun i => ?_)
  simp

end SeibergWitten

end
