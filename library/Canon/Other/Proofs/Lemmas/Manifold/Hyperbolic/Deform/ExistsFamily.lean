import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreNerve
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndLoop
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyModuli
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Partition
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.StructureFamily

/-!
# The deformed structures near the complete one

Over a cover of the core the space of holonomies near the inclusion is parametrised by the traces
of the meridians, and over it the deformed structures by their complex lengths.

## Main results

* `Canon.IsCuspData.exists_deformedStructures`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 CoreCover DeformedEnd

variable {ι : Type*} [Fintype ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}
  {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [Module.Finite 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- Near the complete structure there are deformed structures for all small complex lengths of
the meridians, depending analytically on them, and every holonomy near the inclusion is conjugate
to one of the family of holonomies in the traces. -/
theorem IsCuspData.exists_deformedStructures (hD : IsCuspData Γ g h m l τ)
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3))
    (hlin : ActsLinearly Γ 𝕜) :
    ∃ (K : (ι → ℂ) → Γ → SL(2, ℂ)) (ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
      (U : Set (ι → ℂ)) (ε : ℝ) (F : (ι → ℂ) → HyperbolicDevelopingPair Γ)
      (k : (ι → ℂ) → ι → SL(2, ℂ)) (T : (ι → ℂ) → ι → ℂ),
      IsOpen U ∧ 0 ∈ U ∧ 0 < ε ∧ (∀ γ, K 0 γ = 1) ∧
      (∀ γ p q, AnalyticOnNhd 𝕜 (fun z => K z γ p q) U) ∧
      (∀ z ∈ U, ∀ (γ : Γ) q, ρ z γ q = K z γ • γ • q) ∧
      (∀ z ∈ U, ∀ i, (K z (m i) * (g i * translationMatrix 1 * (g i)⁻¹)).1.trace = 2 + z i) ∧
      IsDeformationFamily g τ (fun i => 2 * h i) (ball 0 ε) F k T ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε,
        traceParameter u ∈ U ∧ (F u).holonomy = ρ (traceParameter u)) ∧
      (∀ i, AnalyticOnNhd 𝕜 (fun u => T u i) (ball 0 ε)) ∧
      (∀ γ p q, AnalyticOnNhd 𝕜 (fun u => K (traceParameter u) γ p q) (ball 0 ε)) ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i,
        HasComplexLengths ((F u).holonomy (m i)) ((F u).holonomy (l i)) (u i) (u i * T u i)) ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε, ∀ u', (∀ i, u' i = u i ∨ u' i = -u i) →
        u' ∈ ball (0 : ι → ℂ) ε ∧ (F u').holonomy = (F u).holonomy ∧ T u' = T u) ∧
      ∃ S : Finset (Γ × UpperHalfSpace3), ∀ N ∈ 𝓝 (0 : ι → ℂ), ∃ δ > (0 : ℝ),
        ∀ ρ' : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
          (∀ y ∈ S, dist (ρ' y.1 y.2) (y.1.1 y.2) < δ) →
          ∃ z ∈ N, z ∈ U ∧ ∃ C : SL(2, ℂ), ∀ γ p, ρ' γ (C • p) = C • ρ z γ p := by
  obtain ⟨W, _, c, r, hC, hne⟩ := hD.exists_isCoreCover_cell_nonempty
  obtain ⟨χ, hχ⟩ := hC.exists_partition hD
  choose x P Q hx hP hQ hloop using fun i => hC.exists_loopWord_mem_normalClosure hD i
  obtain ⟨x₀⟩ : Nonempty (Γ × W) := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · obtain ⟨y, -⟩ := hC.exists_mem_ball ⟨0, 1, one_pos⟩ fun i => hι.elim i
      exact ⟨y⟩
    · exact ⟨x i⟩
  obtain ⟨U, b, K, ρ, hU, hU0, hb, hK, hb0, hK0, -, hρ, hmap, htr, S, hS⟩ :=
    hD.exists_holonomy_family (𝕜 := 𝕜) hlin (x₀ := x₀)
      (fun i => (hP i).isMeetingPath) (hC.hasCuspCohomology hD hP hQ)
      (fun i s hs => meets_of_mem_endTriples hs) hloop
      (fun y => hC.exists_isMeetingPath hD (hne _) (hne y)) (hC.exists_cell_primitive hD)
  obtain ⟨ε, hε, F, k, T, hF, hhol, hT, hKa, hlen, hsym⟩ :=
    exists_structureFamily hD hχ hΓ hU hU0 hb hK hb0 hK0 hρ hmap htr
  exact ⟨K, ρ, U, ε, F, k, T, hU, hU0, hε, hK0, hK, hρ, htr, hF, hhol, hT, hKa, hlen, hsym,
    S, hS⟩

end Canon

end
