/-
The band of a saddle as a band of the middle level surface.
-/
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Sutured.Slides.Realise.SaddleBand

/-!
# The band in the level surface

In a surface that is the middle level of a height flow the crossing points of the band of a
saddle, with the width stretched to the whole line, form an embedded open cylinder about the
circle of the points that come from the saddle.

## Main results

* `Sutured.IsSaddleChart.exists_levelBand`: the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured.IsSaddleChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {p : M} {k : Fin 3}
  {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {ρ η : ℝ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}

/-- **The band in the level surface.** -/
theorem exists_levelBand (hΦ : IsSaddleChart v p k Φ) (h : IsHeightFlow v g Θ)
    (H : IsSaddleBand Φ g Θ k ρ η) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hιe : Topology.IsEmbedding ι) (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι x))
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0}) :
    ∃ e : Circle × ℝ → S, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ e ∧ Injective e ∧
      (∀ q, ι (e q) =
        bandHit Φ g Θ k ρ (q.1, OpenPartialHomeomorph.univBall (0 : ℝ) η q.2)) ∧
      ι '' range (fun z => e (z, 0)) =
        {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)} := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  set β := OpenPartialHomeomorph.univBall (0 : ℝ) η
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hβt : β.target = ball 0 η := OpenPartialHomeomorph.univBall_target _ H.pos
  have hβ : ∀ t, |β t| < η := fun t => by
    simpa [hβt] using β.map_source (hβs.symm ▸ mem_univ t : t ∈ β.source)
  have hρ := H.radius_pos
  have hn : ∀ z : Circle, ‖ρ • (z : ℂ)‖ ≤ 2 * ρ := fun z => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hρ]; linarith
  have hσ : ∀ t, |β t| < 2 * ρ := fun t => (hβ t).trans_le (by linarith [H.le])
  set ε : Circle × ℝ → M := fun q => bandHit Φ g Θ k ρ (q.1, β q.2) with hε
  have hεS : ∀ q, ε q ∈ range ι := fun q => by
    rw [hιr]
    exact ⟨h.levelPoint_mem_interior (hΦ.subset_interior
      (Φ.map_target (H.mem_target _ _ (hσ q.2).le (hn q.1)))),
      IsHeightFlow.height_levelPoint (H.exists_time q.1 _ (hβ q.2).le)⟩
  choose e he using hεS
  have hinj : Injective e := fun q q' hqq => by
    have h1 : ε q = ε q' := by rw [← he, ← he, hqq]
    have h2 := H.injOn ⟨mem_univ _, abs_le.1 (hβ q.2).le⟩ ⟨mem_univ _, abs_le.1 (hβ q'.2).le⟩ h1
    exact Prod.ext (Prod.ext_iff.1 h2).1
      (β.injOn (by simp [hβs]) (by simp [hβs]) (Prod.ext_iff.1 h2).2)
  have hloc : ∀ q : Circle × ℝ, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ ε q ∧
      ∃ R : M → ℂ × ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) ∞ R (ε q) ∧
        R ∘ ε =ᶠ[𝓝 q] fun q => ((q.1 : ℂ), q.2) := fun q => by
    obtain ⟨hs, R, hR, hRe⟩ := hΦ.exists_leftInverse_bandHit h hρ H.mem_target
      (q₀ := (q.1, β q.2)) (hσ q.2) (H.exists_time q.1 _ (hβ q.2).le)
    have hc : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : Circle × ℝ => (q.1, β q.2)) q :=
      contMDiffAt_fst.prodMk
        (OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt.comp q contMDiffAt_snd)
    refine ⟨ContMDiffAt.comp (g := bandHit Φ g Θ k ρ)
      (f := fun q : Circle × ℝ => (q.1, β q.2)) q hs hc, fun y => ((R y).1, β.symm (R y).2), ?_, ?_⟩
    · have h1 : R (ε q) = ((q.1 : ℂ), β q.2) := hRe.self_of_nhds
      refine (contDiff_fst.contMDiff.contMDiffAt.comp (ε q) hR).prodMk_space ?_
      refine ContMDiffAt.comp (g := β.symm) (ε q) (ContDiffAt.contMDiffAt ?_)
        (contDiff_snd.contMDiff.contMDiffAt.comp (ε q) hR)
      rw [h1]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (isOpen_ball.mem_nhds (by simpa using hβ q.2))
    · filter_upwards [hc.continuousAt.eventually hRe] with x hx
      simp only [comp_apply, hε, hx]
      exact Prod.ext rfl (β.left_inv (by simp [hβs]))
  have hes : ∀ q, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ e q := fun q =>
    Manifold.contMDiffAt_of_immersion_comp hι hιe.isInducing (hd _)
      ((hloc q).1.congr_of_eventuallyEq (Eventually.of_forall he))
  refine ⟨e, fun q => ?_, hinj, he, ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hes) ?_
    obtain ⟨hεs, R, hR, hRe⟩ := hloc q
    have h0 : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ)
        (fun q : Circle × ℝ => ((q.1 : ℂ), q.2)) q) := by
      have h1 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (fun q : Circle × ℝ => (q.1 : ℂ)) q
          ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) q.1).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) :=
        ((contMDiff_coe_sphere (m := ∞) q.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
          (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) q)
      have h2 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : Circle × ℝ => q.2) q
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) :=
        hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) q
      have h12 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ)
          (fun q : Circle × ℝ => ((q.1 : ℂ), q.2)) q _ := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
      rw [HasMFDerivAt.mfderiv h12]
      rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
      obtain ⟨hx, hy⟩ := Prod.ext_iff.1 hxy
      have hcoe : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) q.1) :=
        injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) q.1
      exact Prod.ext (hcoe hx) hy
    rw [← hRe.mfderiv_eq, mfderiv_comp q (hR.mdifferentiableAt (by simp))
      (hεs.mdifferentiableAt (by simp))] at h0
    have h3 : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ε q) :=
      Injective.of_comp (f := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) R (ε q)) h0
    rw [show ε = ι ∘ e from (funext he).symm, mfderiv_comp q
      ((hι _).mdifferentiableAt (by simp)) ((hes q).mdifferentiableAt (by simp))] at h3
    have h4 : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) e q) :=
      Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι (e q)) h3
    set D : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] ℂ := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) e q
    exact ⟨h4, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 h4⟩
  · rw [← hΦ.range_bandHit_core h H, ← range_comp]
    refine congrArg range (funext fun z => ?_)
    simp [he, hε, β]

end Sutured.IsSaddleChart

end
