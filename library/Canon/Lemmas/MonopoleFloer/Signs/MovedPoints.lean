/-
The limits at critical points of the blow-up after small weights.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators

/-!
# Limits after small weights

The operators of critical points of the blow-up stay invertible after a small weight.  So signs over
the cylinder in normal form are continued to operators with a weight.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.PointLabel.moved η z`: the limits after the weight
  `z * η`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_moved_eq`: the limits stay invertible.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_orientsMoving_point`: **the normal form is
  continued**.
-/

open scoped BoundedContinuousFunction Topology
open Set Filter Module MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Multiples of the identity are carried along. -/
private theorem carriesTerm_sub_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {β β' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm T U β β') (δ : ℝ) :
    CarriesTerm T U (β - δ • .id ℝ _) (β' - δ • .id ℝ _) := fun u => by
  change β' (U u) - δ • (U u : Completion S) + T (U u) =
    completionCongr U (β u - δ • (u : Completion S) + T u)
  rw [sub_add_eq_add_sub, h u, sub_add_eq_add_sub, map_sub, map_smul, completionCongr_coe]

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

open Classical in
/-- The limits after the weight `z * η`.  Critical points move if this goes through invertible
operators. -/
def PointLabel.moved (η : ℝ) (z : unitInterval) : D.PointLabel → D.ZeroTerm
  | .inl c =>
    if ∀ z : unitInterval,
        (D.line (.const ℝ (D.pointTerm c.1 - ((z : ℝ) * η) • .id ℝ _))).IsInvertible then
      D.pointTerm c.1 - ((z : ℝ) * η) • .id ℝ _
    else D.pointTerm c.1
  | .inr β => β.1

private theorem forall_isInvertible_smul {c : D.Point} {η : ℝ} (h : ∀ z : unitInterval,
      (D.line (.const ℝ (D.pointTerm c.1 - ((z : ℝ) * η) • .id ℝ _))).IsInvertible) (g : D.turns)
    (z : unitInterval) :
    (D.line (.const ℝ (D.pointTerm (g • c).1 - ((z : ℝ) * η) • .id ℝ _))).IsInvertible :=
  isInvertible_line_of_carriesTerm g
    (carriesTerm_sub_smul (carriesTerm_smul_point g (.inl c)) _) (h z)

/-- **Gauge transformations carry the limits along.** -/
private theorem carriesTerm_moved (g : D.turns) (η : ℝ) (z : unitInterval) (s : D.PointLabel) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) (s.moved η z)
      ((g • s).moved η z) := by
  match s with
  | .inl c =>
    have h0 : g • (.inl c : D.PointLabel) = .inl (g • c) := rfl
    rw [h0, PointLabel.moved, PointLabel.moved]
    by_cases h : ∀ z : unitInterval,
      (D.line (.const ℝ (D.pointTerm c.1 - ((z : ℝ) * η) • .id ℝ _))).IsInvertible
    · rw [if_pos h, if_pos (forall_isInvertible_smul h g)]
      exact carriesTerm_sub_smul (carriesTerm_smul_point g (.inl c)) _
    · rw [if_neg h, if_neg fun h1 => h (inv_smul_smul g c ▸ forall_isInvertible_smul h1 g⁻¹)]
      exact carriesTerm_smul_point g (.inl c)
  | .inr β => exact carriesTerm_smul_point g (.inr β)

private theorem continuous_moved (η : ℝ) (s : D.PointLabel) : Continuous fun z => s.moved η z := by
  match s with
  | .inl c =>
    simp only [PointLabel.moved]
    split_ifs
    · exact continuous_const.sub ((continuous_subtype_val.mul_const η).smul continuous_const)
    · exact continuous_const
  | .inr β => exact continuous_const

private theorem moved_zero (η : ℝ) (s : D.PointLabel) : s.moved η 0 = s.term := by
  match s with
  | .inl c =>
    simp only [PointLabel.moved, Icc.coe_zero, zero_mul, zero_smul, sub_zero, ite_self]
    rfl
  | .inr β => rfl

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hD

/-- **The limits stay invertible** for small weights. -/
theorem eventually_moved_eq (c : D.Point) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z : unitInterval,
    PointLabel.moved η z (.inl c) = D.pointTerm c.1 - ((z : ℝ) * η) • .id ℝ _ := by
  obtain ⟨r, hr, h⟩ := exists_isInvertible_line_sub hD c
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη z
  refine if_pos fun z => h _ ?_
  rw [abs_mul, abs_of_nonneg z.2.1, abs_of_pos hη.1]
  exact (mul_le_of_le_one_left hη.1.le z.2.2).trans hη.2.le

/-- All limits are invertible. -/
theorem isInvertible_line_moved (η : ℝ) (z : unitInterval) (s : D.PointLabel) :
    (D.line (.const ℝ (s.moved η z))).IsInvertible := by
  match s with
  | .inl c =>
    rw [PointLabel.moved]
    split_ifs with h
    exacts [h z, isInvertible_line_point hD (.inl c)]
  | .inr β => exact β.2.2

private theorem exists_orientsMoving_of_eq {β₀ : D.PointLabel → D.ZeroTerm} {η : ℝ}
    (h0 : β₀ = fun s => s.moved η 0) {ρ τ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (β₀ s) (β₀ t)) D.jetTurns D.lpTurns
        (range .inr) τ ρ) :
    ∃ ς : unitInterval → D.PointLabel → D.PointLabel →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved η z) (t.moved η z))
          D.jetTurns D.lpTurns (range .inr) τ (ς z)) ∧
      (∀ s t : D.PointLabel,
        IsMultiple 1 (D.lines (-1) (by norm_num) (β₀ s) (β₀ t)) (ρ s t) (ς 0 s t)) ∧
      ∀ s t : D.PointLabel, ∃ K, OrientsMoving K
        (fun z => D.lines (-1) (by norm_num) (s.moved η z) (t.moved η z)) fun z => ς z s t := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  subst h0
  have h1 := IsNormalLine.exists_lineOperators (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) (hF' := D.isIdentification_pairs)
    (β := fun z (s : D.PointLabel) => s.moved η z) (z₀ := 0) hρ
  exact h1 (continuous_moved η) (fun z s => isInvertible_line_moved hD η z s)
    (fun z => isLineAction (-1) (by norm_num) fun g t => carriesTerm_moved g η z t)
    (by rintro z _ ⟨β, rfl⟩; rfl)

/-- **The normal form is continued** to small weights. -/
theorem exists_orientsMoving_point {ρ τ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.PointLabel => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
      (range .inr) τ ρ) (η : ℝ) :
    ∃ ς : unitInterval → D.PointLabel → D.PointLabel →
        BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume),
      (∀ z, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun s t : D.PointLabel => D.lines (-1) (by norm_num) (s.moved η z) (t.moved η z))
          D.jetTurns D.lpTurns (range .inr) τ (ς z)) ∧
      (∀ s t : D.PointLabel,
        IsMultiple 1 (D.lines (-1) (by norm_num) s.term t.term) (ρ s t) (ς 0 s t)) ∧
      ∀ s t : D.PointLabel, ∃ K, OrientsMoving K
        (fun z => D.lines (-1) (by norm_num) (s.moved η z) (t.moved η z)) fun z => ς z s t :=
  exists_orientsMoving_of_eq hD (funext fun s => (moved_zero η s).symm) hρ

end SliceDatum

end FurtherProofs.MonopoleKnot
