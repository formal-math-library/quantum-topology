/-
The zeros of solutions of the monopole equations for large multiples of stopped fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedSequence
import Canon.Lemmas.SeibergWitten.MovingPath.MovedFunctions
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumAtAllTimes
import Canon.Lemmas.SeibergWitten.VortexSurface.VelocityEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroLimit

/-!
# The zeros of solutions for stopped fields

We consider solutions for larger and larger multiples of a stopped field, and also move them in the
time. If their limit currents vanish off the limits of a set `X` that moves in the same way, then
the zeros of the solutions tend to those of each section that is zero in `X`.

## Main result

* `SeibergWitten.HeegaardPlug.IsMovingField.hasZeroLimit`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The zeros of solutions for stopped fields** tend to the set `X`, if the limit currents vanish
off the limits of `X`, also for solutions that are moved in the time. -/
theorem IsMovingField.hasZeroLimit {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {A : Set M}
    {G₁ G₂ : ExactField o} {G : ℝ → ExactField o} (h : IsMovingField G A G₁ G₂)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hGe : G₁.frame = e)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : ∀ i, IsFlowOn he u
      (fun t _ => (r i • stoppedField G G₁ G₂ (Real.log (r i) ^ 2) t, 0)) univ (z i)) {C D : ℝ}
    (hC : ∀ᶠ i in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, MovingPath.energyDensity he u
      (fun t => r i • stoppedField G G₁ G₂ (Real.log (r i) ^ 2) t) (z i) p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ C * r i)
    (hD : ∀ i, ∀ s t, s ≤ t → ∫ t in s..t, fieldNorm e 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * r i)
    {X : Set (ℝ × M)}
    (hX : ∀ (s : ℕ → ℝ) (φ : ℕ → ℕ) (F₀ : ℝ → M → Fin 3 → ℝ), StrictMono φ →
      (s = 0 ∧ F₀ = (fun t => (G t).field) ∨ Tendsto s atTop atBot ∧ F₀ = (fun _ => G₁.field) ∨
        Tendsto s atTop atTop ∧ F₀ = fun _ => G₂.field) →
      ∃ (ψ : ℕ → ℕ) (Z : Set (ℝ × M)), StrictMono ψ ∧
        (∀ p ∈ Z, ∃ p' : ℕ → ℝ × M, Tendsto p' atTop (𝓝 p) ∧
          ∀ᶠ i in atTop, ((p' i).1 + s (ψ i), (p' i).2) ∈ X) ∧
        ∀ (U : Ultrafilter ℕ) (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
          (Λ : PathForm M →ₗ[ℝ] ℝ), (U : Filter ℕ) ≤ atTop →
          (∀ i, IsZeroForm he u (fun t => r (φ (ψ i)) •
              stoppedField G G₁ G₂ (Real.log (r (φ (ψ i))) ^ 2) (t + s (ψ i)))
            (fun t => z (φ (ψ i)) (t + s (ψ i))) (τ i)) →
          TendsToCurrent e F₀ U τ Λ → IsPositiveCurrent e F₀ Λ → VanishesOn F₀ Λ Zᶜ)
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) (hσX : ∀ p ∈ X, σ p.1 p.2 = 0) :
    HasZeroLimit he u D r (fun i t => r i • stoppedField G G₁ G₂ (Real.log (r i) ^ 2) t) σ z := by
  subst hGe
  refine ⟨.of_forall fun i => ⟨(hz i).1, fun t => (hz i).2 t trivial⟩,
    .of_forall fun i => integral_extendedSection_le he (hz i).1 (hD i), fun δ hδ => ?_⟩
  refine MovingPath.eventually_isVacuumOff hu hu1 (F := fun i t =>
    stoppedField G G₁ G₂ (Real.log (r i) ^ 2) t) (fun s φ hφ hs => ?_) hδ
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ → M → Fin 3 → ℝ, s = 0 ∧ F₀ = (fun t => (G t).field) ∨
      Tendsto s atTop atBot ∧ F₀ = (fun _ => G₁.field) ∨
        Tendsto s atTop atTop ∧ F₀ = fun _ => G₂.field := by
    rcases hs with hs | hs | hs
    exacts [⟨_, .inl ⟨hs, rfl⟩⟩, ⟨_, .inr (.inl ⟨hs, rfl⟩)⟩, ⟨_, .inr (.inr ⟨hs, rfl⟩)⟩]
  obtain ⟨χ, hχ, f, hf, hlim⟩ := exists_subseq_comp_add he hσ s
  have hsub {θ : ℕ → ℕ} (hθ : StrictMono θ) : s ∘ θ = 0 ∧ F₀ = (fun t => (G t).field) ∨
      Tendsto (s ∘ θ) atTop atBot ∧ F₀ = (fun _ => G₁.field) ∨
        Tendsto (s ∘ θ) atTop atTop ∧ F₀ = fun _ => G₂.field := by
    rcases hF₀ with ⟨rfl, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [.inl ⟨rfl, h1⟩, .inr (.inl ⟨h1.comp hθ.tendsto_atTop, h2⟩),
      .inr (.inr ⟨h1.comp hθ.tendsto_atTop, h2⟩)]
  obtain ⟨ψ, Z, hψ, hZ, hΛ⟩ := hX (s ∘ χ) (φ ∘ χ) F₀ (hφ.comp hχ) (hsub hχ)
  have hlim' : TendstoLocallyUniformly (fun i (p : ℝ × M) => σ (p.1 + s (χ (ψ i))) p.2) f atTop :=
    fun v hv x => by
      obtain ⟨t, ht, h1⟩ := hlim v hv x
      exact ⟨t, ht, hψ.tendsto_atTop.eventually h1⟩
  refine ⟨χ ∘ ψ, hχ.comp hψ, F₀, fun t y => f (t, y), h.isLargeSequence
    (hr.comp (hφ.comp (hχ.comp hψ)).tendsto_atTop) (fun i => hz _)
    ((hφ.comp (hχ.comp hψ)).tendsto_atTop.eventually hC) (hsub (hχ.comp hψ)), hf, hlim',
    fun U τ Λ hU hτ hT hΛ' θ hθ hθσ => hΛ U τ Λ hU hτ hT hΛ' θ hθ (hθσ.trans fun p hp hpZ => hp ?_)⟩
  obtain ⟨p', hp', h1⟩ := hZ p hpZ
  exact tendsto_nhds_unique (hlim'.tendsto_comp hf.continuousAt hp')
    (tendsto_const_nhds.congr' (h1.mono fun i hi => (hσX _ hi).symm))

end SeibergWitten.HeegaardPlug
