/-
The contribution of all connected graphs at two metrics.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.ChernSimons
import Canon.Lemmas.StatementNotions.AxelrodSinger.MetricPath
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalTransport
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalVariation

/-!
# The contribution of order `l` at two metrics

The propagators of two metrics, with their smooth parts on the diagonal, are the ends of a polar
family with diagonal values.  Along it the contribution of all connected graphs changes by a
multiple of the change of the gravitational Chern–Simons integral.

## Main results

* `StatementNotions.AxelrodSinger.exists_loopContribution_eq`: the invariance on one manifold.
* `StatementNotions.AxelrodSinger.exists_loopContribution_invariance`: the invariance under
  isomorphisms of framed flat bundles.
-/

open Module Manifold Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- **The contribution at two metrics.**  For a Lie algebra with a form and an order `l` there is
one number `c` such that around every acyclic flat connection on a framed manifold the contribution
of order `l` plus `c` times the gravitational Chern–Simons integral is the same for any two metrics.
-/
theorem exists_loopContribution_eq {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Module.Finite ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (l : ℕ) :
    ∃ c : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) →
      (B₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B₀ x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀) →
      ∀ (X : FramedFlatBundle 𝓘(ℝ, E) G)
        (g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (a a' s s' : ℝ),
        IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
          ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B₀ l a →
        IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
          ⟨X.form, X.mem_connections, X.isFlat⟩ g' X.manifold.orientation B₀ l a' →
        Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s →
        Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s' →
          a + c * s = a' + c * s' := by
  obtain ⟨K, hK⟩ := exists_total_variation B l
  refine ⟨(-1) ^ l * (K * (16 * Real.pi ^ 2)), fun E _ _ _ G _ _ _ _ _ _ e B₀ hB₀ hB X g g'
    a a' s s' ⟨_, hac, ⟨L, hL, hd⟩, ha⟩ ⟨_, _, ⟨L', hL', hd'⟩, ha'⟩ hs hs' => ?_⟩
  obtain ⟨τ, α, Ω, ρ, hf, hΩ, h₀, h₁, hint⟩ :=
    exists_isLoopFamily_metrics hB X hac hL hd hL' hd' hs hs'
  obtain ⟨J, hJ, rfl⟩ := ha L hL hd
  obtain ⟨J', hJ', rfl⟩ := ha' L' hL' hd'
  have hvar := hK E G e B₀ hB₀ hB X τ α Ω ρ J J' hf hΩ (fun D hD => h₀ _ D _ (hJ D hD))
    fun D hD => h₁ _ D _ (hJ' D hD)
  rw [hint] at hvar
  linear_combination (-(-1) ^ l) * hvar

/-- Around an acyclic flat connection every propagator is a polar kernel off the diagonal. -/
theorem exists_isPolarKernel_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (X : FramedFlatBundle 𝓘(ℝ, E) G)
    (hac : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)}
    {L : X.bundle.E → X.bundle.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L) :
    ∃ (τ : (p : X.manifold.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i p => τ p (EuclideanSpace.single i 1)) Set.univ)
      (L₀ : X.bundle.E → X.bundle.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
      (ρ : X.bundle.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)),
      IsPolarKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ hτ L₀ ρ ∧
        ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L p q = L₀ p q := by
  obtain ⟨τ, -, hτ, -⟩ :=
    exists_isFamilyData_of_framing X.manifold.orientation X.isLocalFrameOn_framing g g
  obtain ⟨L₀, ρ, hL₀, hp⟩ := exists_isPropagatorKernel_isPolarKernel (hP := X.isSmooth)
    (Θ := ⟨X.form, X.mem_connections, X.isFlat⟩) hB hac hτ
  exact ⟨τ 0, hτ.smooth, L₀, ρ, hp, fun p q h => eq_of_isPropagatorKernel
    (fun _ _ hψ => (existsUnique_isTwistedLaplacian hB hac hψ).exists) hL₀ hL h⟩

/-- **Invariance of the contribution.**  For a Lie algebra with a form and an order `l` there is one
number `c` such that around an acyclic flat connection the contribution of order `l` plus `c` times
the gravitational Chern–Simons integral is the same for any two metrics, also on manifolds related
by a diffeomorphism that carries orientation, framing, bundle and connection along. -/
theorem exists_loopContribution_invariance {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [Module.Finite ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (l : ℕ) :
    ∃ c : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) →
      (B₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B₀ x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀) →
      ∀ X Y : FramedFlatBundle 𝓘(ℝ, E) G, X.IsCarriedTo Y → ∀ (g g') (a a' s s' : ℝ),
        IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
          ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B₀ l a →
        IsLoopContribution (I := 𝓘(ℝ, E)) (hP := Y.isSmooth)
          ⟨Y.form, Y.mem_connections, Y.isFlat⟩ g' Y.manifold.orientation B₀ l a' →
        Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s →
        Manifold.IsGravitationalChernSimons Y.manifold.orientation g' Y.framing s' →
          a + c * s = a' + c * s' := by
  obtain ⟨c, hc⟩ := exists_loopContribution_eq B l
  refine ⟨c, fun E _ _ _ G _ _ _ _ _ _ e B₀ hB₀ hB X Y hXY g g' a a' s s' ha ha' hs hs' => ?_⟩
  obtain ⟨φ, Φ, ho, hframe, hproj, hsmul, hform⟩ := hXY
  exact hc E G e B₀ hB₀ hB X g (Manifold.pullbackMetric φ g') a a' s s' ha
    (isLoopContribution_pullback ⟨hproj, hsmul, hform⟩ ho
      (fun L hL => exists_isPolarKernel_eq hB X ha.2.1 hL)
      (fun L hL => exists_isPolarKernel_eq hB Y ha'.2.1 hL) ha') hs
    (Manifold.IsGravitationalChernSimons.pullback φ ho hframe hs')

end StatementNotions.AxelrodSinger

end
