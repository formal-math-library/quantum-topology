/-
The amplitude of the connected graphs as a sum over the graphs with named slots.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.FeynmanAmplitude
import Canon.StatementNotions.ConnectedAmplitude

/-!
# The amplitude of the connected graphs

The amplitude of the connected trivalent graphs with `l + 1` loops, a sum over the graphs with named
and directed edges, is the contribution of order `l`, a sum over the connected graphs with `2l`
vertices and named slots.

## Main results

* `StatementNotions.AxelrodSinger.isConnectedAmplitude_succ_iff`: the two sums.
-/

open Module Gauge Gauge.AxelrodSinger Jacobi
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) Set.univ}
  {L L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ₀ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {n l : ℕ}

/-- The two graphs of a bijection from the ends of the edges to the slots are connected together. -/
theorem isConnectedTrivalent_iff {V N : ℕ} {β : Fin N × Fin 2 ≃ Fin V × Fin 3}
    {D : Diagram (Fin V) Empty} (hD : ∀ e, D.slotPair (β (e, 0)) = β (e, 1)) :
    IsConnectedTrivalent (fun h => (β h).1) ↔ D.Connected :=
  (and_iff_left (card_fibre_slots β)).trans (connected_fromRel_iff hD)

/-- **The amplitude of the connected graphs** with `l + 1` loops is the contribution of order `l`. -/
theorem isConnectedAmplitude_succ_iff (hΘ : IsAcyclic Θ) (hg : IsPropagatorKernel Θ g o B L)
    (hL : IsPolarKernel Θ B τ hτ L₀ ρ₀)
    (heq : ∀ p q, P.proj p ≠ P.proj q → L p q = L₀ p q) (r : ℝ) :
    IsConnectedAmplitude Θ g o B (l + 1) r ↔ IsLoopContribution Θ g o B l r := by
  have h36 : ((-36 : ℝ) ^ l) ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨L₁, hL₁, hd₁, heq₁⟩ := exists_hasDiagonalValue hL hg.1.1.eq
    (isPropagatorKernel_congr hg hL.equivariant fun p q h => (heq p q h).symm)
  have hne : ∀ L', IsPropagatorKernel Θ g o B L' → ∀ p q, P.proj p ≠ P.proj q →
      L' p q = L₀ p q := fun L' hL' p q h => (eq_of_isPropagatorKernel (fun _ _ hψ =>
        (existsUnique_isTwistedLaplacian ⟨⟨hg.1.1.eq⟩, hg.1.2⟩ hΘ hψ).exists) hg hL' h).trans
      (heq p q h)
  constructor
  · rintro ⟨f, hf, hr⟩
    refine ⟨⟨⟨hg.1.1.eq⟩, hg.1.2⟩, hΘ, ⟨L₁, hL₁, hd₁⟩, fun L' hL' hd' => ?_⟩
    have hex : ∀ D : Diagram (Fin (2 * l)) Empty, ∃ z, D.Connected →
        IsGraphIntegral I o D B L' z := by
      intro D
      obtain ⟨β, hβ⟩ := exists_equiv_of_slotPair D
      refine ⟨((-36) ^ l)⁻¹ * f fun h => (β h).1, fun hD => ?_⟩
      refine (isFeynmanAmplitude_iff hΘ hL' hd' hL (hne L' hL') β hβ _).1 ?_
      rw [mul_inv_cancel_left₀ h36]
      exact hf _ ((isConnectedTrivalent_iff hβ).2 hD)
    choose z hz using hex
    rw [sum_feynmanAmplitudes_eq hΘ hL' hd' hL (hne L' hL') (fun _ h => h.2)
      (fun _ _ => isConnectedTrivalent_iff) hf hz, ← div_eq_mul_inv] at hr
    exact ⟨z, hz, hr⟩
  · rintro ⟨-, -, -, h⟩
    obtain ⟨z, hz, rfl⟩ := h L₁ hL₁ hd₁
    have hex : ∀ Γ : Fin (3 * l) × Fin 2 → Fin (2 * l), ∃ r, IsConnectedTrivalent Γ →
        IsFeynmanAmplitude Θ g o B Γ r := by
      intro Γ
      by_cases hΓ : IsConnectedTrivalent Γ
      · obtain ⟨β, rfl⟩ := exists_equiv_of_card hΓ.2
        obtain ⟨D, hD⟩ := exists_slotPair β
        rw [forall_endSwap_iff] at hD
        exact ⟨(-36) ^ l * z D, fun _ => (isFeynmanAmplitude_iff hΘ hL₁ hd₁ hL heq₁ β hD _).2
          (hz D ((isConnectedTrivalent_iff hD).1 hΓ))⟩
      · exact ⟨0, fun h => absurd h hΓ⟩
    choose f hf using hex
    refine ⟨f, hf, ?_⟩
    rw [div_eq_mul_inv]
    exact (sum_feynmanAmplitudes_eq hΘ hL₁ hd₁ hL heq₁ (fun _ h => h.2)
      (fun _ _ => isConnectedTrivalent_iff) hf hz).symm

end StatementNotions.AxelrodSinger
