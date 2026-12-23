import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Collar
import Canon.Other.Proofs.Manifold.Morse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A function which is the height on a thick surface

The height of a thick surface extends from a compact part of it to a smooth function on the
manifold, with values in the unit interval after a shift by one half.

## Main results

* `Canon.CassonHeegaard.IsThickSurface.exists_height`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : ManifoldOrientation (𝓡 3) M}
  {K : Set M} {e : (Circle × Circle) × ℝ → M}

/-- A smooth function with values in the unit interval is, on a compact part of small height of a
thick surface, one half more than the height, and has no critical points there. -/
theorem IsThickSurface.exists_height (he : IsThickSurface o K e)
    {A : Set ((Circle × Circle) × ℝ)} (hA : IsCompact A) (hAd : A ⊆ thickDomain)
    (hAh : ∀ p ∈ A, |p.2| < 1 / 3) :
    ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, g x ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ e '' A, ¬IsCriticalPoint (𝓡 3) g x) ∧ ∀ p ∈ A, g (e p) = 1 / 2 + p.2 := by
  have : SigmaCompactSpace M := inferInstance
  have : NormalSpace M := inferInstance
  set O : Set ((Circle × Circle) × ℝ) := thickDomain ∩ {p | |p.2| < 1 / 3}
  have hOo : IsOpen O :=
    isOpen_thickDomain.inter (isOpen_lt continuous_snd.abs continuous_const)
  have hAe : IsClosed (e '' A) :=
    (hA.image_of_continuousOn (he.contMDiffOn.continuousOn.mono hAd)).isClosed
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (he.isOpen_image hOo inter_subset_left).isClosed_compl hAe
    (disjoint_left.2 fun x hx ⟨p, hp, hpx⟩ => hx ⟨p, ⟨hAd hp, hAh p hp⟩, hpx⟩)
  set τ : M → ℝ := fun x => (invFunOn e thickDomain x).2
  have hτ : ∀ p ∈ thickDomain, τ (e p) = p.2 := fun p hp => by
    simp only [τ, he.injOn.leftInvOn_invFunOn hp]
  have hτs : ∀ p ∈ thickDomain, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ (e p) := fun p hp => by
    have hl := he.isLocalDiffeomorphAt hp
    have hinv := hl.localInverse_contMDiffAt
    have hp' : hl.localInverse (e p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    refine (contMDiffAt_snd.comp _ hinv).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right,
      hinv.continuousAt.preimage_mem_nhds (hp'.symm ▸ isOpen_thickDomain.mem_nhds hp)] with x hx hm
    exact (congrArg τ hx.symm).trans (hτ _ hm)
  set g : M → ℝ := fun x => 1 / 2 + ρ x * τ x
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hx : x ∈ e '' O
    · obtain ⟨p, hp, rfl⟩ := hx
      exact contMDiffAt_const.add (ρ.contMDiff.contMDiffAt.mul (hτs p hp.1))
    · refine (contMDiffAt_const (c := (1 / 2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hρ0 x hx] with y hy
      simp [g, hy]
  refine ⟨g, hg, fun x => ?_, ?_, fun p hp => ?_⟩
  · by_cases hx : x ∈ e '' O
    · obtain ⟨p, hp, rfl⟩ := hx
      have h1 := abs_lt.1 hp.2.out
      simp only [g, hτ p hp.1, mem_Ioo]
      constructor <;> nlinarith [(hρI (e p)).1, (hρI (e p)).2]
    · simp [g, (eventually_nhdsSet_iff_forall.1 hρ0 x hx).self_of_nhds]
      norm_num
  · rintro _ ⟨p, hp, rfl⟩ hcr
    set γ : ℝ → M := fun t => e (p.1, t)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ p.2 := by
      refine (((he.isLocalDiffeomorphAt (hAd hp)).contMDiffAt.comp p.2
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp))
    have hev : g ∘ γ =ᶠ[𝓝 p.2] fun t => 1 / 2 + t := by
      have hc : ContinuousAt γ p.2 := hγ.continuousAt
      filter_upwards [hc.eventually (eventually_nhdsSet_iff_forall.1 hρ1 (e p)
        (mem_image_of_mem e hp)), (isOpen_thickDomain.preimage
          ((continuous_const (y := p.1)).prodMk continuous_id)).mem_nhds (hAd hp)] with t ht htd
      simp only [comp_apply, g, γ] at ht ⊢
      rw [ht, one_mul, hτ (p.1, t) htd]
    have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ γ) p.2 = 0 := by
      rw [mfderiv_comp p.2 (hg.mdifferentiableAt (by simp)) hγ,
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (γ p.2) = 0 from hcr.2]
      exact ContinuousLinearMap.zero_comp _
    have h1 : HasDerivAt (g ∘ γ) 1 p.2 :=
      ((hasDerivAt_id p.2).const_add (1 / 2)).congr_of_eventuallyEq hev
    rw [mfderiv_eq_fderiv] at h0
    have h2 := h1.deriv
    rw [← fderiv_apply_one_eq_deriv, h0] at h2
    exact zero_ne_one (α := ℝ) h2
  · have h := (eventually_nhdsSet_iff_forall.1 hρ1 (e p) (mem_image_of_mem e hp)).self_of_nhds
    simp only [g, h, one_mul, hτ p (hAd hp)]

end Canon.CassonHeegaard

end
