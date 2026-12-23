/-
The points of a Heegaard plug at which the lines of the curves begin or end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GluedForm

/-!
# The points at which the lines of the curves begin or end

* `SeibergWitten.HeegaardPlug.Plug.mfderiv_time_eq_zero`: they are critical points of the time.
* `SeibergWitten.HeegaardPlug.Plug.notMem_outer_target`: they do not come from the ellipsoid.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X} (P : Plug o ι a b c μ β) {z : M}
  (hz : z ∈ range (P.lower · 0) ∪ range (P.upper · 0))

include hz

/-- The time is critical at the points at which the lines of the curves begin or end. -/
theorem Plug.mfderiv_time_eq_zero : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time z = 0 := by
  have h1 (f : OpenPartialHomeomorph (ℂ × ℝ) M) (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f)
      (h0 : 0 ∈ f.source) (r σ : ℝ)
      (h : ∀ p ∈ f.source, P.time (f p) = r + σ * (‖p.1‖ ^ 2 - p.2 ^ 2)) :
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (f 0) = 0 := by
    have h1 : P.time ∘ f =ᶠ[𝓝 0] fun p => r + σ * (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) := by
      filter_upwards [f.open_source.mem_nhds h0] with p hp
      rw [Real.norm_eq_abs, sq_abs]
      exact h p hp
    have h2 : HasFDerivAt (fun p : ℂ × ℝ => r + σ * (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2))
        (0 : ℂ × ℝ →L[ℝ] ℝ) 0 := by
      refine ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℂ × ℝ))).norm_sq.fun_sub
        hasFDerivAt_snd.norm_sq).const_mul σ).const_add r).congr_fderiv ?_
      ext v <;> simp
    have h3 := mfderiv_comp 0 (P.contMDiff_time.mdifferentiableAt (by simp))
      (hf.mdifferentiable.mdifferentiableAt h0)
    rw [h1.mfderiv_eq] at h3
    ext v
    obtain ⟨w, rfl⟩ := hf.mdifferentiable.mfderiv_surjective h0 v
    refine (congrArg (fun A => A w) h3).symm.trans ?_
    exact congrArg (fun A => A w) h2.hasMFDerivAt.mfderiv
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
  · exact h1 _ (P.isSmoothChart_lower i) (P.lower_source i) 1 1 fun p hp => by
      rw [P.time_lower i p hp]
      ring
  · exact h1 _ (P.isSmoothChart_upper i) (P.upper_source i) 2 (-1) fun p hp => by
      rw [P.time_upper i p hp]
      ring

/-- The points at which the lines of the curves begin or end do not come from the ellipsoid. -/
theorem Plug.notMem_outer_target (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : cylinder 1 0 3 ⊆ β.source) : z ∉ P.outer.target := by
  intro h
  have hzc : z ∈ core β P.outer := by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
    exacts [P.lower_target i ((P.lower i).map_source (P.lower_source i)),
      P.upper_target i ((P.upper i).map_source (P.upper_source i))]
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ P.outer.source, P.outer x = z :=
    ⟨P.outer.symm z, P.outer.map_target h, P.outer.right_inv h⟩
  obtain ⟨p, hp, rfl⟩ := P.exists_of_mem_core hx hzc
  have h1 := P.mfderiv_time_shell hβ hβs hp (0, 1)
  rw [P.mfderiv_time_eq_zero hz] at h1
  exact zero_ne_one (α := ℝ) h1

end SeibergWitten.HeegaardPlug
