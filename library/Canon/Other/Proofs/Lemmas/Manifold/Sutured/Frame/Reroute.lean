import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Leading
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.NullTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Single

/-!
# Rerouting a disc

A part of a disc is replaced by patches that with it cut off a part of the piece, and the corner is
smoothed. Two components or more lower the crossings of the squares or the total index. A single
one leaves all counts, except perhaps more regions beside positive discs, and then what vanishes
off the discs of index zero is as before.

## Main results

* `Canon.Sutured.Frame.IsReroute.exists_frame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- The rerouted frame is lower in the leading entries, or it has the measure and every class that
vanishes off its discs of index zero does so off the old ones. -/
theorem Smoothed.leadingLT_or_measure_eq (σ : F.Smoothed b s D B G X)
    (h : F.IsReroute b s D B G X) :
    LeadingLT O (σ.frame h).leading F.leading ∨
      (σ.frame h).measure = F.measure ∧ ∀ φ : N → ℂ, Continuous φ → (∀ x ∈ P.side, ‖φ x‖ = 1) →
        (σ.frame h).IsNullOffBands φ → F.IsNullOffBands φ := by
  have hlab : (Finset.univ.val.map (σ.frame h).label) = Finset.univ.val.map F.label := rfl
  rcases σ.lt_or_single h with hc | ⟨hc, ht⟩ | h1
  · left
    rw [leading, leading, hlab]
    exact .right _ (.left _ _ hc)
  · left
    rw [leading, leading, hlab, hc]
    exact .right _ (.right _ (.left _ _ ht))
  · obtain ⟨hc, ht, hp, hz⟩ := σ.counts_eq_of_single h h1
    rcases (Nat.sub_le_sub_left (σ.ncard_posRegions_le_of_single h h1) (2 * F.total)).lt_or_eq
      with hr | hr
    · left
      rw [leading, leading, hlab, hc, ht, hp]
      exact .right _ (.right _ (.right _ (.right _ hr)))
    · refine .inr ⟨?_, fun φ hφ hn => σ.isNullOffBands_of_frame h h1 hφ hn⟩
      rw [measure, measure, hlab, hc, ht, hp, hz, hr]

/-- A rerouting gives a frame that is lower in the leading entries, or of the same measure with no
more classes off its discs of index zero. Its cores are the old ones, where the function is not
positive its discs are old, and outside a given neighbourhood of the patches only the part that
goes is gone. -/
theorem IsReroute.exists_frame (h : F.IsReroute b s D B G X) {U : Set N} (hU : IsOpen U)
    (hGU : G ⊆ U) :
    ∃ F' : Frame O P,
      (LeadingLT O F'.leading F.leading ∨ F'.measure = F.measure ∧
        ∀ φ : N → ℂ, Continuous φ → (∀ x ∈ P.side, ‖φ x‖ = 1) →
          F'.IsNullOffBands φ → F.IsNullOffBands φ) ∧
      (∃ e : Fin F'.card ≃ Fin F.card, ∀ i, F'.core i = F.core (e i) ∧
        F'.label i = F.label (e i)) ∧
      (∀ x ∈ discSet P F'.core F'.disc, 0 < b x ∨
        x ∈ discSet P F.core F.disc ∧ x ∉ D \ B ∪ G ∧ F'.disc =ᶠ[𝓝 x] F.disc) ∧
      ∀ x ∉ U,
        (x ∈ discSet P F'.core F'.disc ↔ x ∈ discSet P F.core F.disc ∧ x ∉ D \ B) ∧
          (x ∈ discSet P F'.core F'.disc → F'.disc =ᶠ[𝓝 x] F.disc) := by
  obtain ⟨σ, hσ⟩ := h.exists_smoothed hU hGU
  refine ⟨σ.frame h, σ.leadingLT_or_measure_eq h, ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩, σ.eq_disc,
    fun x hx => ⟨?_, (hσ x hx).2⟩⟩
  change x ∈ discSet P F.core σ.disc ↔ _
  rw [σ.mem_iff, (hσ x hx).1]
  refine ⟨?_, fun hd => ?_⟩
  · rintro ((hd | hB) | hG)
    exacts [⟨hd.1, fun hm => hd.2 hm.1⟩,
      ⟨F.subset_discSet h.mem_discs (h.subset_disc hB), fun hm => hm.2 hB⟩, absurd (hGU hG) hx]
  · by_cases hxD : x ∈ D
    exacts [.inl (.inr (by_contra fun hn => hd.2 ⟨hxD, hn⟩)), .inl (.inl ⟨hd.1, hxD⟩)]

end Canon.Sutured.Frame

end
