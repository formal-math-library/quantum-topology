/-
Rotations of smooth configurations and their derivatives.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Jets

/-!
# Smooth configurations in a rotated frame

For smooth frames related by a rotation at every point the jet of `SeibergWitten.rotatedJet` of
the first-order jet of a smooth configuration is the jet of the rotated configuration.

## Main results

* `SeibergWitten.contMDiffAt_rotatedConfiguration`: the rotated configuration is smooth.
* `SeibergWitten.frameDeriv_rotatedConfiguration`: its jet.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- A smooth rotated spinor, less its real part. -/
private theorem contMDiffAt_rotImL (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {ψ : M → ℍ[ℝ]} {x : M}
    (hψ : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun y => rotImL (fun j l => frameMatrix he e' y j l) (ψ y)) x :=
  ContDiffAt.comp_contMDiffAt
    (g := fun p : (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] => rotImL p.1 p.2)
    (f := fun y => ((fun j l => frameMatrix he e' y j l), ψ y))
    rotImL.isBoundedBilinearMap.contDiff.contDiffAt
    (((contMDiff_frameMatrix_pi he he') x).prodMk_space hψ)

/-- **The rotated configuration is smooth.** -/
theorem contMDiffAt_rotatedConfiguration (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (fun y => (rotQ (frameMatrix he e' y) (w y).1,
      fun m => ∑ n, frameMatrix he e' y m n * ((w y).2 n - frameRotationForm he e' u n y))) x := by
  have hψ : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (w y).1) x :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp x hw
  have ha : ∀ n, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (w y).2 n) x := fun n =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) n).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).contDiff.contMDiff.contMDiffAt.comp x hw
  refine ContMDiffAt.prodMk_space ?_ (contMDiffAt_pi_space.2 fun m =>
    ContMDiffAt.sum fun n _ => ((contMDiff_frameMatrix he he' m n) x).mul
      ((ha n).sub (contMDiff_frameRotationForm he he' hu hu0 n x)))
  simp only [rotQ_eq_reQL_add_rotImL]
  exact (reQL.contDiff.contMDiff.contMDiffAt.comp x hψ).add (contMDiffAt_rotImL he he' hψ)

/-- **The jet of the rotated configuration.** -/
theorem frameDeriv_rotatedConfiguration (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w x) (i : Fin 3) :
    frameDeriv e' i (fun y => (rotQ (frameMatrix he e' y) (w y).1,
      fun m => ∑ n, frameMatrix he e' y m n * ((w y).2 n - frameRotationForm he e' u n y))) x =
      (rotatedJet he e' u x (w x, fun k => frameDeriv e k w x)).2 i := by
  set F : M → ℍ[ℝ] × (Fin 3 → ℝ) := fun y => (rotQ (frameMatrix he e' y) (w y).1,
    fun m => ∑ n, frameMatrix he e' y m n * ((w y).2 n - frameRotationForm he e' u n y)) with hF
  have hFd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) F x :=
    (contMDiffAt_rotatedConfiguration he he' hu hu0 hw).mdifferentiableAt (by simp)
  have hwd := hw.mdifferentiableAt (n := ∞) (by simp)
  set pj : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hψd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (w y).1) x :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.mdifferentiableAt (n := ∞)
      (by simp) |>.comp x hwd
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) (frameDeriv e' i F x) = _
    rw [← frameDeriv_clm_apply e' i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hFd,
      frameDeriv_eq_sum_frameMatrix_smul he e' i]
    simp only [rotatedJet]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (fun z : ℍ[ℝ] => frameMatrix he e' x i k • z) ?_
    have hB : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
        (fun y => rotImL (fun j l => frameMatrix he e' y j l) (w y).1) x :=
      (contMDiffAt_rotImL he he'
        ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp x
          hw)).mdifferentiableAt (by simp)
    rw [show (fun y => (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) (F y)) =
        fun y => reQL (w y).1 + rotImL (fun j l => frameMatrix he e' y j l) (w y).1 from
      funext fun y => rotQ_eq_reQL_add_rotImL (frameMatrix he e' y) (w y).1,
      frameDeriv_fun_add e k
        (show MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => reQL (w y).1) x from
          (reQL.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp x hψd) hB,
      frameDeriv_clm_apply e k reQL hψd,
      frameDeriv_fun_bilin e k rotImL
        ((contMDiff_frameMatrix_pi he he').mdifferentiableAt (by simp)) hψd,
      rotImL_frameDeriv_frameMatrix he he' hA, rotQ_add]
    rw [show frameDeriv e k (fun y => (w y).1) x = (frameDeriv e k w x).1 from
      frameDeriv_clm_apply e k (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hwd,
      rotQ_eq_reQL_add_rotImL _ (frameDeriv e k w x).1]
    abel
  · show pj j (frameDeriv e' i F x) = _
    rw [← frameDeriv_clm_apply e' i _ hFd]
    have hAd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he e' y j l) x := fun l =>
      (contMDiff_frameMatrix he he' j l).mdifferentiableAt (by simp)
    have had : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => pj l (w y)) x := fun l =>
      (pj l).contMDiff.mdifferentiableAt (n := ∞) (by simp) |>.comp x hwd
    have hβd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => (-1 : ℝ) • frameRotationForm he e' u l y) x :=
      fun l => (((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.mdifferentiableAt (n := ∞)
        (by simp)).comp x ((contMDiff_frameRotationForm he he' hu hu0 l).mdifferentiableAt
          (by simp))
    have hg : ∀ l, MDifferentiableAt I 𝓘(ℝ)
        (fun y => pj l (w y) + (-1 : ℝ) • frameRotationForm he e' u l y) x := fun l =>
      (had l).add (hβd l)
    rw [show (fun y => pj j (F y)) = fun y => ∑ l ∈ Finset.univ, frameMatrix he e' y j l *
      (pj l (w y) + (-1 : ℝ) • frameRotationForm he e' u l y) from funext fun y => by
        simp [hF, pj, sub_eq_add_neg], frameDeriv_finsetSum e' i Finset.univ
        (f := fun l y => frameMatrix he e' y j l *
          (pj l (w y) + (-1 : ℝ) • frameRotationForm he e' u l y))
        fun l _ => (hAd l).mul (hg l)]
    simp only [rotatedJet]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk : ∀ k, frameDeriv e k (fun y => pj l (w y) + (-1 : ℝ) • frameRotationForm he e' u l y) x =
        (frameDeriv e k w x).2 l - frameDeriv e k (frameRotationForm he e' u l) x := fun k => by
      rw [frameDeriv_fun_add e k (had l) (hβd l), frameDeriv_clm_apply e k (pj l) hwd]
      have hneg := frameDeriv_clm_apply (I := I) e k ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        ((contMDiff_frameRotationForm he he' hu hu0 l).mdifferentiableAt (by simp) (x := x))
      simp at hneg
      simp [pj, hneg, sub_eq_add_neg]
    have hs : frameDeriv e' i (fun y => pj l (w y) + (-1 : ℝ) • frameRotationForm he e' u l y) x =
        ∑ k, frameMatrix he e' x i k *
          ((frameDeriv e k w x).2 l - frameDeriv e k (frameRotationForm he e' u l) x) :=
      (frameDeriv_eq_sum_frameMatrix_smul he e' i _ x).trans
        (Finset.sum_congr rfl fun k _ => by rw [hk k, smul_eq_mul])
    rw [frameDeriv_fun_mul e' i (hAd l) (hg l), hs]
    simp only [pj, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    ring

end SeibergWitten
