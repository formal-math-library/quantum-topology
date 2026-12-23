import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspedHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.DeformationFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SurgeryCoefficients

/-!
# Families of deformed structures from families of holonomies

A family of holonomies parametrised by the traces of the meridians gives a family of deformed
structures parametrised by their complex lengths, with analytic moduli of the ends, and invariant
under changes of the signs of the lengths.

## Main results

* `Canon.DeformedEnd.exists_structureFamily`
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp CoreCover EquivariantForm

variable {ι V : Type*} [Fintype ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {c : V → UpperHalfSpace3} {r : ℝ}
  {χ : Γ × V → Space → ℝ}
  {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- A family of holonomies in the traces of the meridians is the holonomy of a family of deformed
structures in their complex lengths. -/
theorem exists_structureFamily (hD : IsCuspData Γ g h m l τ) (hχ : IsPartition g h c r χ)
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3))
    {U : Set (ι → ℂ)} {b : (ι → ℂ) → Γ × V → SL(2, ℂ)} {K : (ι → ℂ) → Γ → SL(2, ℂ)}
    {ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (hU : IsOpen U) (hU0 : 0 ∈ U)
    (hb : ∀ x r s, AnalyticOnNhd 𝕜 (fun z => b z x r s) U)
    (hK : ∀ γ r s, AnalyticOnNhd 𝕜 (fun z => K z γ r s) U)
    (hb0 : ∀ x, b 0 x = 1) (hK0 : ∀ γ, K 0 γ = 1)
    (hρ : ∀ z ∈ U, ∀ (γ : Γ) q, ρ z γ q = K z γ • γ • q)
    (hmap : ∀ z ∈ U, ∀ (γ : Γ) (x : Γ × V) (q : UpperHalfSpace3),
      ρ z γ ((b z x)⁻¹ • q) = (b z (γ * x.1, x.2))⁻¹ • γ • q)
    (htr : ∀ z ∈ U, ∀ i, (K z (m i) * (g i * translationMatrix 1 * (g i)⁻¹)).1.trace = 2 + z i) :
    ∃ ε > 0, ∃ (F : (ι → ℂ) → HyperbolicDevelopingPair Γ) (k : (ι → ℂ) → ι → SL(2, ℂ))
      (T : (ι → ℂ) → ι → ℂ),
      IsDeformationFamily g τ (fun i => 2 * h i) (ball 0 ε) F k T ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε,
        traceParameter u ∈ U ∧ (F u).holonomy = ρ (traceParameter u)) ∧
      (∀ i, AnalyticOnNhd 𝕜 (fun u => T u i) (ball 0 ε)) ∧
      (∀ γ r s, AnalyticOnNhd 𝕜 (fun u => K (traceParameter u) γ r s) (ball 0 ε)) ∧
      (∀ u ∈ ball (0 : ι → ℂ) ε, ∀ i,
        HasComplexLengths ((F u).holonomy (m i)) ((F u).holonomy (l i)) (u i) (u i * T u i)) ∧
      ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ u', (∀ i, u' i = u i ∨ u' i = -u i) →
        u' ∈ ball (0 : ι → ℂ) ε ∧ (F u').holonomy = (F u).holonomy ∧ T u' = T u := by
  obtain ⟨ε, -, k, T, hS, hZ, hT, hlen, hsym⟩ :=
    exists_isHolonomyFamily hD hU hU0 hb hK hb0 hK0 hρ hmap htr
  obtain ⟨U', hU'ε, F, hF, hhol⟩ := hS.exists_isDeformationFamily hD hχ hΓ
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hF.isOpen 0 hF.zero_mem
  have hδε : ball (0 : ι → ℂ) δ ⊆ ball 0 ε := hδU.trans hU'ε
  refine ⟨δ, hδ, F, k, T, hF.mono isOpen_ball (mem_ball_self hδ) hδU,
    fun u hu => ⟨hZ u (hδε hu), hhol u (hδU hu)⟩, fun i => (hT i).mono hδε,
    fun γ r s u hu => (hK γ r s _ (hZ u (hδε hu))).comp (analyticAt_traceParameter u),
    fun u hu i => ?_, fun u hu u' huu' => ?_⟩
  · rw [hhol u (hδU hu)]
    exact hlen u (hδε hu) i
  · have hu' : u' ∈ ball (0 : ι → ℂ) δ := by
      rw [mem_ball_zero_iff] at hu ⊢
      refine (pi_norm_lt_iff hδ).2 fun i => ?_
      have hi := (pi_norm_lt_iff hδ).1 hu i
      rcases huu' i with e | e
      · rwa [e]
      · rwa [e, norm_neg]
    obtain ⟨-, hρeq, hTeq⟩ := hsym u (hδε hu) u' huu'
    exact ⟨hu', by rw [hhol u (hδU hu), hhol u' (hδU hu'), hρeq], hTeq⟩

end Canon.DeformedEnd

end
