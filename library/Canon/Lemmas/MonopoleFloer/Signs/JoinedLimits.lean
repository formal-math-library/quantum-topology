/-
Limits of operators over the cylinder which are connected by a segment.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MovedOperators

/-!
# Limits which are connected by a segment

Two limits of operators over the cylinder are connected by a segment, if the terms of order zero in
between give invertible operators.  Such a segment has a sign, and gauge transformations keep it.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.AreJoined`: limits which are connected by a segment.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathSign.exists_areJoined`: the sign of a segment.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathSign.eq_of_areJoined`: **the signs of operators**
  whose limits are joined.
-/

open scoped BoundedContinuousFunction Topology
open Set Filter MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- An isometry which carries two operators carries the segment between them. -/
private theorem carriesTerm_segment {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm A U b b') (h' : CarriesTerm A U c c') (z : ℝ) :
    CarriesTerm A U ((1 - z) • b + z • c) ((1 - z) • b' + z • c') := fun v => by
  have h1 (x y r : Completion S) : (1 - z) • x + z • y + r = (1 - z) • (x + r) + z • (y + r) := by
    module
  rw [add_apply, smul_apply, smul_apply, h1, h, h', add_apply, smul_apply, smul_apply, h1]
  exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- Gauge transformations act on terms by affine maps. -/
private theorem turnTerm_segment (g : D.turns) (β β' : D.ZeroTerm) (z : ℝ) :
    turnTerm g ((1 - z) • β + z • β') = (1 - z) • turnTerm g β + z • turnTerm g β' :=
  (carriesTerm_turnTerm g _).eq
    (carriesTerm_segment (carriesTerm_turnTerm g β) (carriesTerm_turnTerm g β') z)

/-- The limits `S` and `T` are joined by a segment whose sign is `ε`. -/
def AreJoined (e : D.LimitPath → ℤ) (S T : D.PlacedTerm) (ε : ℤ) : Prop :=
  ∃ p : D.LimitPath, p.1 0 = .inl S ∧ p.1 1 = .inl T ∧
    (∀ z, (p.1 z).term = (1 - z : ℝ) • S.1.2 + (z : ℝ) • T.1.2) ∧ e p = ε

namespace IsPathSign

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {e : D.LimitPath → ℤ} (he : IsPathSign ρ e) {S T S' T' : D.PlacedTerm} {ε δ : ℤ}

include he

open Classical in
/-- **The sign of a segment.** -/
theorem exists_areJoined (h : ∀ z ∈ Icc (0 : ℝ) 1,
      (D.line (.const ℝ ((1 - z) • S.1.2 + z • T.1.2))).IsInvertible) :
    ∃ ε, ε * ε = 1 ∧ AreJoined e S T ε := by
  let p (z : unitInterval) : D.Limit := if z = 0 then .inl S else if z = 1 then .inl T else
    .inl ⟨(S.1.1, (1 - z : ℝ) • S.1.2 + (z : ℝ) • T.1.2), S.2.1, h z z.2⟩
  have h0 : p 0 = .inl S := if_pos rfl
  have h1 : p 1 = .inl T := (if_neg one_ne_zero).trans (if_pos rfl)
  have h2 (z : unitInterval) : (p z).term = (1 - z : ℝ) • S.1.2 + (z : ℝ) • T.1.2 := by
    by_cases hz : z = 0
    · subst hz
      rw [h0]
      simp [Limit.term]
    by_cases hz' : z = 1
    · subst hz'
      rw [h1]
      simp [Limit.term]
    · simp only [p, if_neg hz, if_neg hz']
      rfl
  have h3 : Continuous fun z => (p z).term := by
    simp only [h2]
    fun_prop
  exact ⟨_, he.mul_self ⟨p, h3⟩, ⟨p, h3⟩, h0, h1, h2, rfl⟩

/-- Gauge transformations keep segments. -/
theorem areJoined_smul (h : AreJoined e S T ε) (g : D.turns) : AreJoined e (g • S) (g • T) ε := by
  obtain ⟨p, h0, h1, h2, rfl⟩ := h
  refine ⟨g • p, congrArg (g • ·) h0, congrArg (g • ·) h1, fun z => ?_, he.smul g p⟩
  refine (Limit.term_smul g (p.1 z)).trans ?_
  rw [h2, turnTerm_segment]
  rfl

/-- **The signs of operators** whose limits are joined. -/
theorem eq_of_areJoined (hS : AreJoined e S S' ε) (hT : AreJoined e T T' δ)
    {b b' : ℝ →ᵇ D.ZeroTerm} (h₁ : Tendsto b atTop (𝓝 S.1.2)) (h₁' : Tendsto b' atTop (𝓝 S'.1.2))
    (h₀ : Tendsto b atBot (𝓝 T.1.2)) (h₀' : Tendsto b' atBot (𝓝 T'.1.2)) {k : ℕ}
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} (hi : (withForms (D.line b) ℓ).IsInvertible)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v, D.line ((1 - z) • b + z • b') v = 0 → ℓ v = 0 → v = 0) :
    (withForms (D.line b') ℓ).IsInvertible ∧ ρ (.inl S') (.inl T') (withForms (D.line b') ℓ) =
      ε * δ * ρ (.inl S) (.inl T) (withForms (D.line b) ℓ) := by
  obtain ⟨p, hp0, hp1, hp, rfl⟩ := hS
  obtain ⟨q, hq0, hq1, hq, rfl⟩ := hT
  have h1 := he.eq_of_segment (p := p) (q := q) (b := b) (b' := b')
    (fun z => hp z ▸ (h₁.const_smul _).add (h₁'.const_smul _))
    (fun z => hq z ▸ (h₀.const_smul _).add (h₀'.const_smul _)) hi h
  rwa [hp0, hp1, hq0, hq1] at h1

end IsPathSign

end FurtherProofs.MonopoleKnot.SliceDatum
