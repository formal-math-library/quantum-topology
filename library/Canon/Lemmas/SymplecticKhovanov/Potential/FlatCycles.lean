/-
Relative vanishing cycles for the potential of a Hermitian vector space.
-/
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatLines
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.VanishingCycle

/-!
# Relative vanishing cycles for the flat potential

For the potential `‖y‖² / 4` of a Hermitian vector space relative vanishing cycles are those of the
Hermitian metric.

## Main result

* `KahlerPotential.isRelativeVanishingCycle_flat_iff`.
-/

open EmbeddedKahler Set

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Set E} {K L : Set E} {s₀ : ℝ}

/-- On a smooth family the points that vanish for the flat potential are those of the Hermitian
metric. -/
theorem vanishingSet_flat
    (h : ∀ s ∈ Ico s₀ 1, ∀ y ∈ F s, ∃ J, s ∈ J ∧ IsSmoothFamilyAt F J s y) :
    vanishingSet (fun y => ‖y‖ ^ 2 / 4) F K s₀ = EmbeddedKahler.vanishingSet F K s₀ :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => isTransportLine_flat_iff h

/-- **Relative vanishing cycles for the flat potential** are those of the Hermitian metric, at the
times so near to the last one that no point is lost. -/
theorem isRelativeVanishingCycle_flat_iff :
    IsRelativeVanishingCycle (fun y => ‖y‖ ^ 2 / 4) F K s₀ L ↔
      EmbeddedKahler.IsRelativeVanishingCycle F K s₀ L ∧
        ∀ s ∈ Ico s₀ 1, ∀ y ∈ EmbeddedKahler.vanishingSet F K s,
          ∃ u : ℝ → E, u s = y ∧ EmbeddedKahler.IsTransportLine F 0 u (Ico s₀ 1) := by
  have h (hF : ∀ s ∈ Ico s₀ 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Ico s₀ 1) s y) (s : ℝ)
      (hs : s ∈ Ico s₀ 1) : ∀ r ∈ Ico s 1, ∀ y ∈ F r, ∃ J, r ∈ J ∧ IsSmoothFamilyAt F J r y :=
    fun r hr y hy => ⟨Ico s₀ 1, ⟨hs.1.trans hr.1, hr.2⟩, hF r ⟨hs.1.trans hr.1, hr.2⟩ y hy⟩
  constructor
  · intro hL
    have h0 := h hL.isSmoothFamilyAt
    refine ⟨⟨hL.lt_one, hL.isSmoothFamilyAt, hL.isCompact, hL.isCriticalAt,
      hL.eq_vanishingSet.trans (vanishingSet_flat (h0 s₀ ⟨le_rfl, hL.lt_one⟩))⟩,
      fun s hs y hy => ?_⟩
    obtain ⟨u, hu, hl⟩ :=
      hL.exists_isTransportLine s hs y ((vanishingSet_flat (h0 s hs)).symm ▸ hy)
    exact ⟨u, hu, (isTransportLine_flat_iff (h0 s₀ ⟨le_rfl, hL.lt_one⟩)).1 hl⟩
  · rintro ⟨hL, hl⟩
    have h0 := h hL.isSmoothFamilyAt
    refine ⟨isKahlerPotential_flat, hL.lt_one, hL.isSmoothFamilyAt, hL.isCompact,
      hL.isCriticalAt, fun s hs y hy => ?_,
      hL.eq_vanishingSet.trans (vanishingSet_flat (h0 s₀ ⟨le_rfl, hL.lt_one⟩)).symm⟩
    obtain ⟨u, hu, h1⟩ := hl s hs y (vanishingSet_flat (h0 s hs) ▸ hy)
    exact ⟨u, hu, (isTransportLine_flat_iff (h0 s₀ ⟨le_rfl, hL.lt_one⟩)).2 h1⟩

end KahlerPotential
