import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Families of bands which start with annuli

A band immersed along its core is not both an annulus and a Möbius band, and both are closed
conditions on a band of a continuous family.  So a smooth family of immersed annuli and Möbius
bands which starts with annuli is a family of band germs.

## Main results

* `Skein.Fibred.not_flipped_of_periodic`
* `Skein.Fibred.isGermFamily_of_periodic_start`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A band immersed along its core which is an annulus is not a Möbius band. -/
theorem not_flipped_of_periodic {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (0, 0)))
    (hp : ∀ s t, g (s + 1, t) = g (s, t)) : ¬ ∀ s t, g (s + 1, t) = g (s, -t) := by
  intro hf
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) with hR
  have hcomp : g ∘ R = g := funext fun q =>
    ((hf q.1 q.2).symm.trans (hp q.1 q.2))
  have hR0 : R ((0, 0) : ℝ × ℝ) = (0, 0) := by simp [hR]
  have h := mfderiv_comp ((0, 0) : ℝ × ℝ) (hg.mdifferentiable (by simp) (R (0, 0)))
    R.differentiableAt.mdifferentiableAt
  rw [hcomp, mfderiv_eq_fderiv, R.fderiv, hR0] at h
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I g (0, 0) ((0 : ℝ), (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g (0, 0) (R ((0 : ℝ), (1 : ℝ))) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] E => L ((0 : ℝ), (1 : ℝ))) h
  have h2 := congrArg Prod.snd (hi h1)
  simp [hR] at h2
  norm_num at h2

/-- A smooth family of annuli and Möbius bands immersed along a core system which starts with
annuli is a family of band germs. -/
theorem isGermFamily_of_periodic_start [T2Space M] {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hG : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreSystem I (fun i s => G u i (s, 0)) ∧
      (∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (s, 0))) ∧
      ∀ i, (∀ s t, G u i (s + 1, t) = G u i (s, t)) ∨ ∀ s t, G u i (s + 1, t) = G u i (s, -t))
    (h0 : ∀ i s t, G 0 i (s + 1, t) = G 0 i (s, t)) : IsGermFamily I G := by
  have hslice : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G u i) := fun u i =>
    (hsm i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  refine ⟨hsm, fun u hu => ⟨hslice u, fun i => ?_, (hG u hu).2.1,
    (hG u hu).1.2.2.2.1, (hG u hu).1.2.2.2.2⟩⟩
  by_contra hn
  have hcont : ∀ s t : ℝ, Continuous fun v : ℝ => G v i (s, t) := fun s t =>
    (hsm i).continuous.comp (continuous_id.prodMk continuous_const)
  have hP : IsClosed {v : ℝ | ∀ s t, G v i (s + 1, t) = G v i (s, t)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (hcont (s + 1) t) (hcont s t)
  have hQ : IsClosed {v : ℝ | ∀ s t, G v i (s + 1, t) = G v i (s, -t)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (hcont (s + 1) t) (hcont s (-t))
  obtain ⟨v, hv, hvP, hvQ⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hP hQ
    (fun v hv => (hG v hv).2.2 i) ⟨0, left_mem_Icc.2 zero_le_one, h0 i⟩
    ⟨u, hu, ((hG u hu).2.2 i).resolve_left hn⟩
  exact not_flipped_of_periodic (hslice v i) ((hG v hv).2.1 i 0) hvP hvQ

end Skein.Fibred
