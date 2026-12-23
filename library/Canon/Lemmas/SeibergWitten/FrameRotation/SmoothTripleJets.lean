/-
Rotations of smooth triples and their derivatives.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.LinearizationSymbol

/-!
# Smooth triples in a rotated frame

For smooth frames related by a rotation at every point the jet of
`SeibergWitten.rotatedTripleJet` of the first-order jet of a smooth triple is the jet of the
rotated triple.

## Main results

* `SeibergWitten.contMDiff_rotTriple`: the rotated triple is smooth.
* `SeibergWitten.frameDeriv_rotTriple`: its jet.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **The rotated triple is smooth.** -/
theorem contMDiff_rotTriple (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {w : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ w) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞
      fun y => rotTriple (frameMatrix he e' y) (w y) := by
  have hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (w y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).contMDiff.comp hw
  have hbf : ContMDiff I 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) ∞ fun y => (w y).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).contMDiff.comp hw
  have hb : ∀ n, ContMDiff I 𝓘(ℝ) ∞ fun y => (w y).2.1 n :=
    contMDiff_pi_space.1 ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).contMDiff.comp hbf)
  refine ContMDiff.prodMk_space ?_ (ContMDiff.prodMk_space (contMDiff_pi_space.2 fun m => ?_)
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).contMDiff.comp hbf))
  · simp only [rotQ_eq_reQL_add_rotImL]
    exact (reQL.contMDiff.comp hφ).add fun x => ContDiffAt.comp_contMDiffAt
      (g := fun p : (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => rotImL p.1 p.2)
      (f := fun y => ((fun j l => frameMatrix he e' y j l), (w y).1))
      rotImL.isBoundedBilinearMap.contDiff.contDiffAt
      (((contMDiff_frameMatrix_pi he he') x).prodMk_space (hφ x))
  · show ContMDiff I 𝓘(ℝ) ∞ fun y => ∑ n, frameMatrix he e' y m n * (w y).2.1 n
    exact ContMDiff.sum fun n _ => (contMDiff_frameMatrix he he' m n).mul (hb n)

/-- **The jet of the rotated triple.** -/
theorem frameDeriv_rotTriple (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ w)
    (x : M) (i : Fin 3) :
    frameDeriv e' i (fun y => rotTriple (frameMatrix he e' y) (w y)) x =
      (rotatedTripleJet he e' x (w x, fun k => frameDeriv e k w x)).2 i := by
  set F : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ := fun y => rotTriple (frameMatrix he e' y) (w y)
  have hFd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) F x :=
    (contMDiff_rotTriple he he' hw).mdifferentiableAt (by simp)
  have hwd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) w x :=
    hw.mdifferentiableAt (by simp)
  set P₁ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  set P₂ : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ := fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j ∘L
      ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L
        ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  set P₃ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · show P₁ (frameDeriv e' i F x) = _
    rw [← frameDeriv_clm_apply e' i P₁ hFd, frameDeriv_eq_sum_frameMatrix_smul he e' i]
    simp only [rotatedTripleJet]
    refine Finset.sum_congr rfl fun k _ => congrArg (frameMatrix he e' x i k • ·) ?_
    have hφd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => P₁ (w y)) x :=
      (P₁.contMDiff.comp hw).mdifferentiableAt (by simp)
    have hB : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
        (fun y => rotImL (fun j l => frameMatrix he e' y j l) (P₁ (w y))) x :=
      (ContDiffAt.comp_contMDiffAt (n := ∞)
        (g := fun p : (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => rotImL p.1 p.2)
        (f := fun y => ((fun j l => frameMatrix he e' y j l), P₁ (w y)))
        rotImL.isBoundedBilinearMap.contDiff.contDiffAt
        (((contMDiff_frameMatrix_pi he he') x).prodMk_space
          ((P₁.contMDiff.comp hw) x))).mdifferentiableAt (by simp)
    rw [show (fun y => P₁ (F y)) =
        fun y => reQL (P₁ (w y)) + rotImL (fun j l => frameMatrix he e' y j l) (P₁ (w y)) from
      funext fun y => rotQ_eq_reQL_add_rotImL (frameMatrix he e' y) (w y).1,
      frameDeriv_fun_add e k (show MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => reQL (P₁ (w y))) x from
        (reQL.contMDiff.comp (P₁.contMDiff.comp hw)).mdifferentiableAt (by simp)) hB,
      frameDeriv_clm_apply e k reQL hφd,
      frameDeriv_fun_bilin e k rotImL
        ((contMDiff_frameMatrix_pi he he').mdifferentiableAt (by simp)) hφd,
      rotImL_frameDeriv_frameMatrix he he' hA, rotQ_add,
      frameDeriv_clm_apply e k P₁ hwd, rotQ_eq_reQL_add_rotImL _ (frameDeriv e k w x).1]
    simp only [P₁, ContinuousLinearMap.coe_fst']
    abel
  · show P₂ j (frameDeriv e' i F x) = _
    rw [← frameDeriv_clm_apply e' i _ hFd]
    have hAd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he e' y j l) x := fun l =>
      (contMDiff_frameMatrix he he' j l).mdifferentiableAt (by simp)
    have hbd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => P₂ l (w y)) x := fun l =>
      ((P₂ l).contMDiff.comp hw).mdifferentiableAt (by simp)
    rw [show (fun y => P₂ j (F y)) = fun y => ∑ l ∈ Finset.univ,
        frameMatrix he e' y j l * P₂ l (w y) from rfl,
      frameDeriv_finsetSum e' i Finset.univ
        (f := fun l y => frameMatrix he e' y j l * P₂ l (w y)) fun l _ => (hAd l).mul (hbd l)]
    simp only [rotatedTripleJet]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [frameDeriv_fun_mul e' i (hAd l) (hbd l),
      frameDeriv_eq_sum_frameMatrix_smul he e' i (fun y => P₂ l (w y)) x]
    simp_rw [fun k => frameDeriv_clm_apply e k (P₂ l) hwd]
    simp only [smul_eq_mul, P₂,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    ring
  · show P₃ (frameDeriv e' i F x) = _
    rw [← frameDeriv_clm_apply e' i P₃ hFd, show (fun y => P₃ (F y)) = fun y => P₃ (w y) from rfl,
      frameDeriv_eq_sum_frameMatrix_smul he e' i (fun y => P₃ (w y)) x]
    simp_rw [fun k => frameDeriv_clm_apply e k P₃ hwd]
    simp only [smul_eq_mul, rotatedTripleJet]
    rfl

end SeibergWitten

end
