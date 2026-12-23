import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Data
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Moved

/-!
# The sheet after slides

The frame moved by slides has its cores off the sheet, which is then swapped for one that meets
the discs in arcs only and keeps the arcs that were there.

## Main results

* `Canon.Sutured.Frame.Slides.exists_isSlid`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {F : Frame O P} {φ : N → ℂ}

/-- **The moved frame and the sheet swapped to arcs on it.** -/
theorem Frame.Slides.exists_isSlid [SimplyConnectedSpace N] (hN : IsOrientableManifold 3 N)
    (S : F.Slides φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1) :
    ∃ (F₂ : Frame O P) (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (σ : Fin F₂.card ≃ Fin F.card) (ψ : N → ℝ)
      (φ' : N → ℂ), S.IsSlid F₂ G σ ψ φ' ∧ P.MeetsEdge φ' ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      F₂.collarIndex = F.collarIndex + ∑ b, (S.cuts b).card * (S.slopes b).card ∧
      F₂.leading = (Finset.univ.val.map F.label, F₂.collarIndex, F.total,
        F.total - F.posDiscs.ncard, 2 * F.total - F.posRegions.ncard) ∧
      (F₂.IsNullOffBands φ' → F.IsNullOffBands φ) := by
  obtain ⟨F₂, G, σ, ψ, hG, hcore, -, hdisc, hfix, hchart, hψ, hψ0, hψe, hbox, hmouth, hcores,
    htr', htre', hoff', hdiscEq, -, hindex, hlead, hnull⟩ := F.exists_slid hφ htr htre hoff
    S.core_injective S.isSlideChart S.pairwise_disjoint
  have hcores₂ : ∀ k x, 0 ≤ P.height x → 0 ≤ F₂.core k x → φ x ≠ 1 := fun k x hx0 hk h1 => by
    obtain ⟨b, hb⟩ : ∃ b, σ k = S.core b := by
      by_cases hx : ∃ b, x ∈ S.chart b '' slideBox (S.len b)
      · obtain ⟨b, p, hp, rfl⟩ := hx
        obtain ⟨j, hj, -, -, hneg, -⟩ := hbox b p hp (((S.isSlideChart b).nonneg_iff hp).1 hx0)
        exact ⟨b, (by_contra fun hne => (hneg k hne).not_ge hk : k = j) ▸ hj⟩
      · push Not at hx
        have hfx : G.symm x = x := G.injective ((G.apply_symm_apply x).trans (hfix x hx).symm)
        rw [hcore, hfx] at hk
        obtain ⟨b, hb⟩ := S.exists_core (σ k) ⟨x, hx0, hk, h1⟩
        exact ⟨b, hb.symm⟩
    exact hcores b k x hb hx0 hk h1
  obtain ⟨φ', hφ', hm', hfree, hedge, ⟨θ, hθ, hθe⟩, hχ, hcores', htr'', htre'', harcs, hev⟩ :=
    F₂.exists_swap_arcs hN hφ hm hcores₂ htr' htre'
  refine ⟨F₂, G, σ, ψ, φ', ?_, hm', ⟨θ, hθ, hθe⟩, hfree, hχ, hindex, hlead, fun h => hnull ?_⟩
  · refine ⟨hG, hcore, hdisc, hdiscEq, hfix, hchart, hψ, hψ0, hψe, hbox, hmouth, hφ',
      hedge, hev, ?_,
      ⟨hcores', htr'', htre'', fun x hx hxs h1 => hoff' x hx hxs ?_, harcs⟩⟩
    · -- the new crossings are clopen in the old and are the old ones on the edge
      intro z hz hz1 ⟨w, hw, hwe⟩
      have hwA := connectedComponentIn_subset _ _ hw
      have hw' : w ∈ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} :=
        ⟨hwA.1, (hedge hwe).trans hwA.2⟩
      have hev' : ∀ y ∈ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}, φ' =ᶠ[𝓝 y] φ := fun y hy =>
        hev y ⟨hy.1.1.1, hy.2⟩ (.inl hy.1)
      have heq := connectedComponentIn_of_clopen (A := discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1})
        (fun y hy => ⟨hy.1, (hev' y hy).eq_of_nhds.symm.trans hy.2⟩)
        (F₂.isCompact_discSet.isClosed.inter (isClosed_singleton.preimage hφ'.contMDiff.continuous))
        (fun y hy => (hev' y hy).mono fun u hu hA => ⟨hA.1, hu.trans hA.2⟩) hw'
      have hzw : z ∈ connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) w := by
        rw [← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn ⟨hz, hz1⟩
      rw [← heq] at hzw
      exact (connectedComponentIn_subset _ _ hzw).2
    · rwa [← hedge hxs.1]
  · obtain ⟨θ', hθ', hθ'e⟩ := h
    refine ⟨fun x => θ' x - θ x, hθ'.sub (hθ.mono sdiff_subset), fun x hx => ?_⟩
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθ'e x hx, ← hθe x hx.1,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

end Canon.Sutured

end
