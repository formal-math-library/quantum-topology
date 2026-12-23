/-
The graph integrals of two metrics are those of the ends of a family.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons.Variation
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimonsPath
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.LocalKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.StatementNotions.AxelrodSinger.DiagonalReading
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopExistence
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalKernel

/-!
# From one metric to another

The propagators of two metrics, with their smooth parts on the diagonal, are the ends of a polar
family with diagonal values.  So the graph integrals of the metrics are those of the ends of the
family, and the square of its curvature has the difference of the gravitational Chern–Simons
integrals as integral, up to a factor.

## Main results

* `StatementNotions.AxelrodSinger.exists_isLoopFamily_metrics`.
-/

open Module Manifold Jacobi Jacobi.Diagram Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- **From one metric to another.**  Propagators of two metrics, with their smooth parts on the
diagonal, have the graph integrals of the ends of a polar family with diagonal values, whose
curvature has the difference of the Chern–Simons integrals as integral of its square. -/
theorem exists_isLoopFamily_metrics {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (X : FramedFlatBundle 𝓘(ℝ, E) G)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)}
    {L L' : X.bundle.E → X.bundle.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L)
    (hd : Gauge.HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L)
    (hL' : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g'
      X.manifold.orientation B L')
    (hd' : Gauge.HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L')
    {s s' : ℝ} (hs : Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s)
    (hs' : Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s') :
    ∃ (τ : ℝ → (p : X.manifold.carrier) →
          EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
        (α : ℝ × X.manifold.carrier →
          ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (Ω : ℝ → X.bundle.E → X.bundle.E →
          (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
        (ρ : ℝ × X.bundle.E →
          (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      IsFamilyData X.manifold.orientation τ α ∧
      IsLoopFamily (⟨X.form, X.mem_connections, X.isFlat⟩ :
        X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth) B τ α Ω ρ ∧
      (∀ (m : ℕ) (D : Diagram (Fin m) Empty) (r : ℝ),
        IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L r →
          IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B (familySlice Ω 0) r) ∧
      (∀ (m : ℕ) (D : Diagram (Fin m) Empty) (r : ℝ),
        IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L' r →
          IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B (familySlice Ω 1) r) ∧
      ∫ t in (0 : ℝ)..1, Manifold.integral (𝓡 3) X.manifold.orientation (curvatureSquareForm α t) =
        -(16 * Real.pi ^ 2) * (s' - s) := by
  let Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth :=
    ⟨X.form, X.mem_connections, X.isFlat⟩
  have huniq : ∀ {g L L'}, IsPropagatorKernel Θ g X.manifold.orientation B L →
      IsPropagatorKernel Θ g X.manifold.orientation B L' →
      ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L' p q = L p q :=
    fun hL hL' p q h => eq_of_isPropagatorKernel
      (fun _ _ hψ => (existsUnique_isTwistedLaplacian hB hΘ hψ).exists) hL hL' h
  have hval : ∀ {τ hτ L ρ L'}, IsPolarKernel Θ B τ hτ L ρ → Gauge.HasDiagonalValue Θ L' →
      (∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L' p q = L p q) →
      ∀ (p : X.bundle.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L' p p ![(v, v), (w, w)] ξ ζ = ρ p ![v, w] ξ ζ := by
    intro τ hτ L ρ L' hL h heq p v w ξ ζ
    first
    | exact eq_of_hasDiagonalValue hL hB.1.eq h heq p v w ξ ζ
    | obtain ⟨U, s, -, hp, hs, hsp⟩ :=
        exists_isParallelSection Θ p isOpen_univ (Set.mem_univ _)
      have := neBot_punctured_nhds (X.bundle.proj p)
      have h1 := tendsto_antisymmetric hL hB.1.eq hs hp v w ξ ζ
      have h2 := h U s hs (X.bundle.proj p) hp v w ξ ζ
      simp only [hsp] at h1 h2
      refine tendsto_nhds_unique (h2.congr' ?_) h1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.1.mem_nhds hp)] with y hne hy
      rw [heq p (s y) (by rw [(hs.2.2 y hy).1]; exact fun he => hne he.symm)]
  obtain ⟨τ, α, h₀, h₁, hf, hα₀, hα₁, hcs₀, hcs₁⟩ :=
    exists_isFamilyData_of_framing X.manifold.orientation X.isLocalFrameOn_framing g g'
  obtain ⟨L₀, ρ₀, hL₀, hp₀⟩ := exists_isPropagatorKernel_isPolarKernel (Θ := Θ) hB hΘ h₀
  obtain ⟨L₁, ρ₁, hL₁, hp₁⟩ := exists_isPropagatorKernel_isPolarKernel (Θ := Θ) hB hΘ h₁
  obtain ⟨Ω, ρ, hΩ, hoff, hdiag⟩ :=
    exists_isLoopFamily_joining X hB hΘ hf rfl rfl hα₀ hα₁ hp₀ hp₁
  have hv : ∀ v w : EuclideanSpace ℝ (Fin 3),
      (fun i => (![v, w] i, ![v, w] i)) = ![(v, v), (w, w)] := fun v w =>
    funext fun i => by fin_cases i <;> rfl
  exact ⟨τ, α, Ω, ρ, hf, hΩ, fun m D r => isGraphIntegral_congr
      (fun p q h => ((hoff p q h).1).trans (huniq hL hL₀ p q h)) (fun p v w ξ ζ => by
        rw [hval hp₀ hd (huniq hL₀ hL) p v w ξ ζ, ← hv]
        exact (hdiag p ![v, w] ξ ζ).1), fun m D r => isGraphIntegral_congr
      (fun p q h => ((hoff p q h).2).trans (huniq hL' hL₁ p q h)) (fun p v w ξ ζ => by
        rw [hval hp₁ hd' (huniq hL₁ hL') p v w ξ ζ, ← hv]
        exact (hdiag p ![v, w] ξ ζ).2),
    intervalIntegral_curvatureSquareForm (a := 0) (b := 1) hf.smooth_form
      X.manifold.orientation h₀.smooth h₁.smooth hα₀ hα₁ ((hcs₀ s).1 hs) ((hcs₁ s').1 hs')⟩

end StatementNotions.AxelrodSinger

end
