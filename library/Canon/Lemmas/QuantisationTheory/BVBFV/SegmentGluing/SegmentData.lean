/-
The torsion factor, the state and the classes of the mixed segment.
-/
import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.Pairing

/-!
# The minimal data of the mixed segment

The segment with `A` at the left has no classes: its torsion factor is one, its series is that of
Feynman graphs and the zero map is a compatible identification when two segments are glued.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.isTorsionFactor_segment_iff`
* `QuantisationTheory.BVBFV.SegmentGluing.state_segment`
* `QuantisationTheory.BVBFV.SegmentGluing.isCompatibleIdentification_zero`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

/-- The torsion factor of the mixed segment is one. -/
theorem isTorsionFactor_segment_iff {gf : GaugeFixing (interval leftEnd)} (c : ResidualBases gf)
    {κ : LaurentSeries ℂ} : (ResidualSpace.ofBases c).IsTorsionFactor Unit κ ↔ κ = 1 := by
  rw [isTorsionFactor_ofBases_iff, Fintype.card_unit]
  have hone : ∀ t : ℝ, t = 1 → HahnSeries.single
      (((1 : ℕ) : ℤ) * torsionOrder (0 + 1) IntervalEdge.bettiOne)
      ((phase (0 + 1) 1 IntervalEdge.bettiOne * (t : ℂ)) ^ 1) = (1 : LaurentSeries ℂ) := by
    rintro t rfl
    simp [torsionOrder, phase, phaseExponent, IntervalEdge.bettiOne, HahnSeries.single_zero_one]
  refine ⟨?_, fun h => ⟨IntervalEdge.bettiOne, IntervalWitness.acyclicClasses, 1, fun p =>
    ⟨?_, fun j => j.elim0⟩, IntervalWitness.isRelativeTorsion_acyclic,
    h.trans (hone 1 rfl).symm⟩⟩
  · rintro ⟨k, b, t, -, ht, rfl⟩
    obtain rfl : k = IntervalEdge.bettiOne := funext fun p => by
      simpa using Fintype.card_congr ((b p).indexEquiv (IntervalWitness.acyclicClasses p))
    obtain rfl : b = IntervalWitness.acyclicClasses :=
      funext fun p => Basis.eq_of_apply_eq fun j => j.elim0
    exact hone t (ht.unique IntervalWitness.isRelativeTorsion_acyclic)
  · exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr
      ((IntervalWitness.acyclicClasses p).indexEquiv (c.basisA p)))).trans (Fintype.card_fin _)

variable (c₀ : ResidualBases mixedGauge)

/-- The series of the segment on its minimal residual fields. -/
theorem state_segment {inst : DecidableEq Unit} :
    @ResidualSpace.state 0 (interval leftEnd) Unit (FreeModel.freeFamily 0 Unit _)
      (ResidualSpace.ofBases c₀) _ inst = segmentState c₀ := by
  have : IsEmpty c₀.gaugeData.Res := isEmpty_res c₀
  have h : @ResidualSpace.residualAction 0 (interval leftEnd) Unit (ResidualSpace.ofBases c₀)
      inst = 0 := by
    funext l
    match l with
    | [⟨Sum.inl (_, _, r), _⟩, _] => exact isEmptyElim (α := c₀.gaugeData.Res) r
    | [] => rfl
    | [_] => simp [ResidualSpace.residualAction]
    | [⟨Sum.inr _, _⟩, _] => simp [ResidualSpace.residualAction]
    | _ :: _ :: _ :: _ => simp [ResidualSpace.residualAction]
  rw [ResidualSpace.state, h, IntervalWitness.exp_zero, one_mul']
  rfl

/-- The classes of the mixed segment vanish. -/
theorem subsingleton_residualFields (g : ℤ) : Subsingleton (ResidualFields (interval leftEnd) g) :=
  ⟨fun _ _ => Prod.ext (funext fun k => @Subsingleton.elim _ (subsingleton_left k.1).1 _ _)
    (funext fun k => @Subsingleton.elim _ (subsingleton_left k.1).2 _ _)⟩

/-- The zero map is a compatible identification. -/
theorem isCompatibleIdentification_zero
    (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval leftEnd))
    (b₁ b₂ b : ∀ g h, ResidualFields (interval leftEnd) g →ₗ[ℝ]
      ResidualFields (interval leftEnd) h →ₗ[ℝ] ℝ) :
    IsCompatibleIdentification G b₁ b₂ b fun _ => 0 := by
  refine ⟨fun g h v _ => ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
    fun p α α₁ _ => ⟨@Subsingleton.elim _ (subsingleton_left p).1 _ _, fun _ => ?_⟩,
    fun q β β₂ _ => ⟨@Subsingleton.elim _ (subsingleton_left q).2 _ _, fun _ => ?_⟩⟩
  · rw [show v = 0 from @Subsingleton.elim _ (subsingleton_residualFields g) _ _]
    simp [pairForm]
  · exact ⟨0, 0, (Manifold.pullback_zero ..), (Manifold.pullback_zero ..).symm,
      @Subsingleton.elim _ (subsingleton_left p).1 _ _,
      @Subsingleton.elim _ (subsingleton_left p).1 _ _⟩
  · exact ⟨0, 0, (Manifold.pullback_zero ..), (Manifold.pullback_zero ..).symm,
      @Subsingleton.elim _ (subsingleton_left q).2 _ _,
      @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩

end QuantisationTheory.BVBFV.SegmentGluing

end
