/-
The spanning levels of the sporadic configurations of the band of a core.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Sporadic.Improvable
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Sporadic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Count
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.GoodIndex

/-!
# The sporadic levels of a core

A core of good multiplicity with a partner in the exceptional configurations has a band in one of
the five sporadic configurations. Where it is placed with low arcs below, high arcs above and
spanning arcs alone between, it improves.

## Main results

* `Manifold3.SeifertIsotopy.isImprovable_of_partner`
-/

open Set Function Filter Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol} {ε : ℝ}

/-- **The sporadic triples have no spanning slab**: at a good multiplicity with a partner the
placed band with low arcs under high ones and spanning arcs between improves the knot. -/
theorem isImprovable_of_partner (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i)
    (hβ3 : ∀ i, i ≠ 0 → 3 ≤ β i) (hs : B.IsSweep ε)
    (hε : ε ≤ 1 / 8 ∧ IsSaddleProfile (SeifertBlocks.Sweep.profile ε)) {i j : Fin 3}
    (hi : IsGoodIndex β i) (hj : j ≠ i)
    (hc : β i = 4 ∧ β j = 2 ∨ β i = 3 ∧ (β j = 2 ∨ β j = 3))
    (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∀ γ A, γ = Ψ ∘ B.coreCurve i → A = Ψ ∘ B.coreBand i → IsPlaced B ε γ (β i).natAbs A →
      ∀ t₀ v w t₁, t₀ < v → v < w → w < t₁ →
      HasLowArc (B.height ε ∘ A) ((β i).natAbs : ℝ)⁻¹ t₀ →
      HasLowArc (fun z => -(B.height ε ∘ A) z) ((β i).natAbs : ℝ)⁻¹ (-t₁) →
      (∀ t ∈ Icc t₀ t₁, t < v ∨ w < t →
        t ∈ regularLevels ε ∧ IsRegularLevel (B.height ε ∘ A) t) →
      (∀ t ∈ Ioo v w, t ∈ regularLevels ε → IsRegularLevel (B.height ε ∘ A) t →
        ¬HasLowArc (B.height ε ∘ A) ((β i).natAbs : ℝ)⁻¹ t ∧
          ¬HasLowArc (fun z => -(B.height ε ∘ A) z) ((β i).natAbs : ℝ)⁻¹ (-t)) →
      IsImprovable (B.height ε) γ (regularLevels ε) := by
  rintro γ A rfl rfl hP t₀ v w t₁ h₀v hvw hw₁ hL hH hout hnone
  obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k :=
    (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
  have hne := sum_slope_ne_zero_of_isSmallBase hI hB hsmall
  have h3 : 3 ≤ β i := by omega
  have hγ : ∀ r, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) (Ψ (B.coreCurve i r)) ≠ 0 :=
    hP.position.knot_regular
  have hrange := range_height_subset hs hP
  obtain ⟨V, V', Φ, Φ', ψ, ψ', δ, δ', q, q', κ, κ', e, hS, hS', hVV, hcompl, hq, hq', hqκ, hqκ',
    heuler, he, heα, htriple⟩ := SeifertBlocks.exists_sporadic_sides B hβ2 hne hj.symm hik hjk
      (hi.sporadic (hβ2 0) hβ3 hj.symm hik hjk hc) Ψ
  refine isImprovable_of_sporadic o hP.band (B.contMDiff_height ε) hP.position
    (fun z hz hr h0 => hP.crossing z hz h0 (hrange hr))
    (fun t htr ht => hs.mem_image_critical hγ htr ht) ?_
    (fun t ht hreg e e' μ μ' P Q P' Q' w w' hμ hμ' hlow hhigh hQ hQ' x hx y hy k hk =>
      isImprovable_of_common_end o (B.contMDiff_height ε) hP.band
        (hP.band.finite_eventValues (B.contMDiff_height ε) hP.position).2 hγ ht
        (fun z hz he h0 => hP.crossing z hz h0 (he ▸ ht.1)) hreg hμ hμ' hlow hhigh hQ hQ' hx hy hk)
    (fun t ht x hx h0 => ?_)
    (fun t t' _ ht ht' htr htr' hg hg' hsp hsp' => hs.Icc_subset_regular_of_spanning hε.1 hε.2
      hβ2 hne h3 Ψ ht ht' htr htr' hg hg' hsp hsp')
    (fun t ht htr hg hsp => ?_) hS hS' hVV hcompl hq hq' hqκ hqκ' heuler he heα htriple h₀v hvw
    hw₁ hL hH hout hnone
  · refine (Set.toFinite ({SeifertBlocks.Sweep.lowSaddle ε, SeifertBlocks.Sweep.highSaddle ε} :
      Set ℝ)).subset fun t ht => ?_
    by_contra hne'
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne'
    exact ht.2 ⟨hrange ht.1, hne'⟩
  · subst hx; exact hs.mfderiv_ne_zero ht.1 ht.2.1 ht.2.2 h0
  · obtain ⟨hmid, -, N, hN, hχ⟩ := hs.middle_of_spanning hε.1 hε.2 hβ2 hne h3 Ψ ht htr hg hsp
    exact ⟨Subtype.connectedSpace (hs.isConnected_middle hε.1 hε.2 hmid), N, hN, hχ.ge⟩

end Manifold3.SeifertIsotopy

end
