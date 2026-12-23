import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ZeroDiscMoves

/-!
# The cases of a class that dies off the zero discs

Let a class of a piece vanish off the discs of index zero of a frame without vanishing. Then one of
these discs gives a cancellation, or one is a product disc off the filled sutures with a class that
is not zero, or the class is carried by bands whose classes satisfy no relation.

## Main results

* `Canon.Sutured.Frame.zeroDisc_cases`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N}

/-- The three cases of a class that vanishes off the discs of index zero but not on the piece. -/
theorem Frame.zeroDisc_cases (F : Frame O P) {g : N → Circle} (hg : ContinuousOn g P.side)
    (hne : ¬ HasLiftOn g P.side)
    (hl : HasLiftOn g (P.side \ ⋃₀ (F.freeDiscs \ F.posDiscs))) :
    (∃ P' : Piece N, IsCancellation P P' ∧
      ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) ∨
    (∃ D ∈ F.freeDiscs \ F.posDiscs, Disjoint D P.filled ∧ ∃ φ : N → ℂ, P.IsSheet φ ∧
      P.sheet φ = D ∧ P.rim φ = D ∩ P.edge ∧ (∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1) ∧
      P.MeetsEdge φ ∧ P.HasBandRim φ ∧ ¬ IsNullSheet P φ) ∨
    (∃ (B : Finset (Set N)) (ψ : Set N → N → ℂ), ↑B ⊆ F.bands ∧ B.Nonempty ∧
      (∀ D ∈ B, ∃ Q : Piece N, Q.height = P.height ∧ Q.sign = P.sign ∧ Q.IsSheet (ψ D) ∧
        Q.sheet (ψ D) = D) ∧
      (∃ m : Set N → ℤ, HasLiftOn (fun x => g x * ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side) ∧
      ∀ m : Set N → ℤ, HasLiftOn (fun x => ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side →
        ∀ D ∈ B, m D = 0) := by
  classical
  obtain ⟨ψ, hψ⟩ := F.exists_flat_discSheets
  obtain ⟨B, hBZ, hBne, ⟨m₀, hm₀⟩, hind⟩ := F.exists_independent_discs (sdiff_subset :
    F.freeDiscs \ F.posDiscs ⊆ F.freeDiscs) ψ (fun D hD => (hψ D hD).1) hg hne hl
  by_cases hband : ∀ D ∈ B, D ∩ P.sutures ⊆ P.filled
  · have hBb : (B : Set (Set N)) ⊆ F.bands := fun D hD => ⟨hBZ hD, hband D hD⟩
    exact .inr (.inr ⟨B, ψ, hBb, hBne, fun D hD => (hψ D (hBZ hD).1).1, ⟨m₀, hm₀⟩, hind⟩)
  push Not at hband
  obtain ⟨D, hD, hsub⟩ := hband
  obtain ⟨b, hb, hbf⟩ := not_subset.1 hsub
  by_cases hmixed : (D ∩ P.filled).Nonempty
  · obtain ⟨a, ha⟩ := hmixed
    exact .inl (F.exists_cancellation_measureLT (hBZ hD) ha ⟨hb, hbf⟩)
  have hdis : Disjoint D P.filled :=
    disjoint_left.2 fun y hy hyF => hmixed ⟨y, hy, hyF⟩
  obtain ⟨hsheet, he, hrim, hflat, hmeets, hbr⟩ := (hψ D (hBZ hD).1).2 hdis
  refine .inr (.inl ⟨D, hBZ hD, hdis, ψ D, hsheet, he, hrim, hflat, hmeets, hbr, fun hnull => ?_⟩)
  have hlift := hsheet.isNullSheet_iff.1 hnull
  have h1 := hind (fun E => if E = D then 1 else 0)
    (hlift.congr fun x _ => ?_) D hD
  · simp at h1
  · rw [Finset.prod_eq_single_of_mem D hD fun E _ hE => by rw [if_neg hE, zpow_zero], if_pos rfl,
      zpow_one]

end Canon.Sutured

end
