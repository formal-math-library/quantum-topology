/-
Integral duality on every open subset of an oriented manifold.
-/
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.Duality.OpenInduction
import Canon.Lemmas.MixedLemmas.Duality.ConvexPiece
import Canon.Lemmas.MixedLemmas.Duality.Union

/-!
# Integral duality on open sets

Integral duality passes to directed unions of open sets, so it holds on every open subset of an
oriented manifold.

## Main results

* `MixedLemmas.Duality.hasDuality_of_isOpen`.
-/

open AlgebraicTopology Set

noncomputable section

namespace MixedLemmas.Duality

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **Integral duality on a directed union** of open sets. -/
theorem HasDuality.sUnion {S : Set (Set M)} (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S)
    (hopen : ∀ U ∈ S, IsOpen U) (h : ∀ U ∈ S, HasDuality O U) : HasDuality O (⋃₀ S) where
  exists_isDual hpq z hz hdz := by
    obtain ⟨U, hU, hzU⟩ := exists_mem_singularChainsIn_of_directedOn hne hdir hopen hz
    exact ((h U hU).exists_isDual hpq z hzU hdz).imp fun _ h => h.mono (subset_sUnion_of_mem hU)
  isCompactCoboundary hpq α := by
    rintro ⟨K, hK, hKS, hα, μ, hμ, hμK, w, hw, hwα⟩
    obtain ⟨U₁, h₁, hKU⟩ := exists_subset_of_isCompact_of_directedOn hK hne hdir hopen hKS
    obtain ⟨U₂, h₂, hμU⟩ := exists_mem_singularChainsIn_of_directedOn hne hdir hopen hμ
    obtain ⟨U₃, h₃, hwU⟩ := exists_mem_singularChainsIn_of_directedOn hne hdir hopen hw
    obtain ⟨V, hV, h₁V, h₂V⟩ := hdir U₁ h₁ U₂ h₂
    obtain ⟨W, hW, hVW, h₃W⟩ := hdir V hV U₃ h₃
    exact ((h W hW).isCompactCoboundary hpq ⟨K, hK, hKU.trans (h₁V.trans hVW), hα, μ,
      singularChainsIn_mono (h₂V.trans hVW) _ hμU, hμK, w, singularChainsIn_mono h₃W _ hwU,
      hwα⟩).mono (subset_sUnion_of_mem hW)
  isCompactCoboundary_of_lt hq K α hK hKS hα := by
    obtain ⟨U, hU, hKU⟩ := exists_subset_of_isCompact_of_directedOn hK hne hdir hopen hKS
    exact ((h U hU).isCompactCoboundary_of_lt hq hK hKU hα).mono (subset_sUnion_of_mem hU)

/-- **Integral duality on every open subset** of an oriented manifold. -/
theorem hasDuality_of_isOpen [T2Space M] (hO : IsOrientation O) (hn : n ≠ 0) {U : Set M}
    (hU : IsOpen U) : HasDuality O U :=
  IsOpen.induction_of_charts (𝒜 := univ) (P := HasDuality O)
    (fun x => (hO x).imp fun _ he => ⟨mem_univ _, he.1⟩)
    (hasDuality_of_isOpenEmbedding hO hn isOpen_empty (f := fun _ => 0) (.of_isEmpty _) (by
      rw [image_empty]
      exact convex_empty))
    (fun _ _ _ hU hUe hUc => hasDuality_of_convex_chart hO hn hU hUe hUc)
    (fun _ _ hU hV dU dV dI => dU.union hO hU hV dV dI)
    (fun _ hne hdir hopen h => .sUnion hne hdir hopen h) hU

end MixedLemmas.Duality
