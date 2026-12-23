/-
Stationary solutions near a generator are vacua off its lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VacuumLimit

/-!
# Stationary solutions off the lines of their generator

For a large perturbation the spinor of a stationary solution near a generator is as large as that of
the vacuum, off the lines of the generator.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_le_norm_sq_add`
-/

open Filter HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace Topology
open SeibergWitten.LargeField (IsPath IsVacuumData)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField.IsVariant

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o} {y : SymmetricProductSpace S g}
  {k : ℕ} {C : ℝ} {n : M → Fin 3 → ℝ} {σ : M → ℍ[ℝ]} {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}

/-- **Stationary solutions near a generator** are vacua off its lines. -/
theorem exists_le_norm_sq_add (hD : IsPlugDiagram a b c T) (h : F.IsVariant A G E μ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) (hε : F.IsFine ε)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : F.IsLabelSection G n y k σ) (hδ : 0 < δ) : ∃ R, ∀ r ≥ R, ∀ x,
      IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r (fun _ => x) →
      VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
        (fun y k => G.form y fun _ => G.frame k y) W x ≤ C →
      F.HasLabel n ε y k x → ∀ z, δ ≤ ‖σ z‖ → √(G.field z ⬝ᵥ G.field z) ≤ ‖x.2 z‖ ^ 2 + δ := by
  by_contra! h0
  choose r hr x hx hE hxy z hz hzx using fun i : ℕ => h0 (i + 1)
  obtain ⟨P, φ, hφ, rfl, N, B, K, Λ, hΛ⟩ := h.exists_hasCurrent hn hn1 hW hWi hr hx hE
    (U := hyperfilter ℕ) Nat.hyperfilter_le_atTop
  have hb (z : M) (hz : z ∈ F.outside) : G.HasMultiplicity Λ 0 z :=
    hΛ.hasMultiplicity_outside hD h hε (fun i => ⟨y, hy, k, hxy (φ i)⟩) hz
  -- the generator of the limit
  obtain ⟨y', hy', k', h1, h2, -, h3⟩ := hΛ.exists_hasLabel_of_outside hD h hb
  obtain ⟨i, hi⟩ := (h3 ε hε).exists
  obtain ⟨rfl, rfl⟩ := h.eq_of_hasLabel hD hn hn1 hε (hx (φ i)).smooth hy hy' (hxy (φ i)) hi
  -- a limit of the points
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun i => z (φ i)) (by simp)
  change Tendsto (fun i => z (φ i)) (hyperfilter ℕ) (𝓝 z₀) at hz₀
  have h4 : G.field z₀ ≠ 0 := fun h4 => by
    have h5 : Continuous fun z => √(G.field z ⬝ᵥ G.field z) := by
      have := G.contMDiff.continuous
      fun_prop
    have h6 := ge_of_tendsto ((h5.tendsto z₀).comp hz₀) (.of_forall fun i =>
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt (hzx (φ i))).le)
    simp [h4] at h6
    exact h6.not_gt hδ
  have h5 : σ z₀ ≠ 0 := fun h5 => by
    have h6 := ge_of_tendsto ((hσ.continuousAt z₀ h4).norm.tendsto.comp hz₀)
      (.of_forall fun i => hz (φ i))
    rw [h5, norm_zero] at h6
    exact h6.not_gt hδ
  obtain ⟨γ, hγ, rfl⟩ := G.exists_isTrajectory z₀
  have h6 := h.vanishesAt_of_notMem hD hΛ.isCurrent hb
    (fun q hq ht hqy => by simpa [hqy] using h1 q hq ht)
    (fun hk t => by simpa [hk] using h2 (t, 0) (by simpa using (half_pos F.short.radius_pos).le))
    hγ h4 (fun p hp hpγ => h5 (hσ.eq_zero γ hγ (.inl ⟨p, hp, hpγ⟩)))
    fun hk hw => h5 (hσ.eq_zero γ hγ (.inr ⟨hk, hw⟩))
  obtain ⟨i, hi⟩ := ((tendsto_id.prodMk hz₀).eventually
    (hΛ.isStationary.eventually_le_norm_sq_of_vanishesAt hW Nat.hyperfilter_le_atTop
      hΛ.tendsto_energy h4 h6 hδ)).exists
  exact (hzx (φ i)).not_ge hi

end SeibergWitten.HeegaardPlug.PlugField.IsVariant
