/-
The orders of the limit of a sequence of solutions, in coordinates of `ℂ × ℂ`.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceLimit

/-!
# Orders of limits

In coordinates of `ℂ × ℂ` the zeros of the spinors of a sequence of solutions tend to the zeros of a
holomorphic function. In other coordinates they tend to the zeros of the same function.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.exists_tendstoZeros_plane`: the function.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.exists_comp`,
  `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.exists_eventually_eq_comp`: other coordinates.
-/

open Complex EmbeddedContact Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o}
  {Φ Φ' : ℂ × ℂ → ℝ × M} {N N' : ℂ → ℂ → ℕ∞} {q : ℂ × ℂ}

/-- Limits in coordinates of `ℂ × ℂ`. -/
theorem TendstoAt.exists_tendstoZeros_plane (h : P.TendstoAt Φ N q) :
    ∃ W f, IsOpen W ∧ q ∈ W ∧
      TendstoZeros W (fun n => Φ ⁻¹' P.smallSet n) (fun n => boxForm Φ (P.form n)) f ∧
      ∀ x ∈ W, N x.1 x.2 = analyticOrderAt (fun w => f (x.1, w)) x.2 := by
  obtain ⟨W, f, hW, hqW, -, h1⟩ := h.exists_tendstoZeros (κ := OpenPartialHomeomorph.refl ℂ)
    (IsManifold.subset_maximalAtlas (mem_singleton _)) (mem_univ _)
  exact ⟨W, f, hW, hqW, h1⟩

/-- **Limits in other coordinates** are given by the same function. -/
theorem TendstoAt.exists_comp {Θ : ℂ × ℂ → ℂ × ℂ} (h : P.TendstoAt Φ' N' (Θ q))
    (hΘ : AnalyticAt ℂ Θ q) (hi : Function.Injective (fderiv ℂ Θ q)) (he : Φ =ᶠ[𝓝 q] Φ' ∘ Θ) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (Θ q) ∧ (∃ᶠ x in 𝓝 (Θ q), f x ≠ 0) ∧
      (∀ᶠ x in 𝓝 (Θ q), N' x.1 x.2 = analyticOrderAt (fun w => f (x.1, w)) x.2) ∧
      P.TendstoAt Φ (fun ζ w => analyticOrderAt (fun w => f (Θ (ζ, w))) w) q := by
  obtain ⟨W, f, hW, hqW, hf, hN'⟩ := h.exists_tendstoZeros_plane
  refine ⟨f, hf.analyticOnNhd _ hqW, hf.frequently_ne _ hqW,
    eventually_of_mem (hW.mem_nhds hqW) hN', ?_⟩
  obtain ⟨V, hV, hVo, hqV⟩ := _root_.eventually_nhds_iff.1 (hΘ.eventually_analyticAt.and
    ((hΘ.continuousAt.eventually_mem (hW.mem_nhds hqW)).and
      ((hΘ.fderiv.continuousAt.eventually_mem
        (ContinuousLinearMap.isOpen_injective.mem_nhds hi)).and he.eventually_nhds)))
  refine ⟨OpenPartialHomeomorph.refl ℂ, IsManifold.subset_maximalAtlas (mem_singleton _),
    mem_univ _, V, f ∘ Θ, hVo, hqV, fun _ _ => ⟨mem_univ _, mem_univ _⟩, ?_, fun _ _ => rfl⟩
  refine hf.comp hVo (fun x hx => (hV x hx).1) (fun x hx => (hV x hx).2.1)
    (fun x hx => (hV x hx).2.2.1) (fun n x hx h2 => ?_) fun n x hx v w => ?_
  · have h3 := (hV x hx).2.2.2.self_of_nhds
    change Φ x ∈ P.smallSet n at h2
    rwa [h3] at h2
  · have h3 := (hV x hx).2.2.2
    change boxForm Φ (P.form n) x ![v, w] = _
    rw [boxForm_apply, boxForm_apply, boxDeriv_congr h3,
      boxDeriv_comp_of_injective _ (hV x hx).1 (hV x hx).2.2.1, h3.self_of_nhds]
    rfl

/-- **Orders in other coordinates.** -/
theorem TendstoAt.exists_eventually_eq_comp {Θ : ℂ × ℂ → ℂ × ℂ} (h : P.TendstoAt Φ N q)
    (h' : P.TendstoAt Φ' N' (Θ q)) (hΘ : AnalyticAt ℂ Θ q)
    (hi : Function.Injective (fderiv ℂ Θ q)) (he : Φ =ᶠ[𝓝 q] Φ' ∘ Θ) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (Θ q) ∧ (∃ᶠ x in 𝓝 (Θ q), f x ≠ 0) ∧
      (∀ᶠ x in 𝓝 (Θ q), N' x.1 x.2 = analyticOrderAt (fun w => f (x.1, w)) x.2) ∧
      ∀ᶠ x in 𝓝 q, N x.1 x.2 = analyticOrderAt (fun w => f (Θ (x.1, w))) x.2 := by
  obtain ⟨f, hf, hf0, hfN, h1⟩ := h'.exists_comp hΘ hi he
  exact ⟨f, hf, hf0, hfN, h.eventually_eq h1⟩

end SeibergWitten.HeegaardPlug.PathSequence
