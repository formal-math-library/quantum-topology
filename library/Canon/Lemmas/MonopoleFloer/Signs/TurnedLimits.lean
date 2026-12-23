/-
Signs over the cylinder when constants turn a critical point.
-/
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Reducible.LineTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingOrbits

/-!
# Critical points which are turned by constants

Constant gauge transformations turn the spinor of a critical point of the blow-up, and its operator
depends continuously on the angle.  So signs over the cylinder in normal form do not jump if the
late limit is turned and the early one is not.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPointLine.exists_orientsMoving`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The operator of a critical point depends continuously on the angle. -/
private theorem continuous_pointTerm {g : ℝ → D.turns} (hg : ∀ θ p, (g θ).1 p = Circle.exp θ)
    (y : D.Point) : Continuous fun θ => D.pointTerm (g θ • y).1 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  refine continuous_iff_seqContinuous.2 fun x θ hx => ?_
  choose B hB using fun θ => MonopoleFloer.exists_isPointTerm hn D.contMDiff_field D.field_ne_zero
    D.isTame (g θ • y).2.1
  have h1 : TendsToPair D.frame (fun n => (g (x n) • y).1) (g θ • y).1 := by
    refine ⟨fun m => squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => fieldNorm_mono (m.le_add_right 2) _) ?_, tendsto_const_nhds⟩
    have h2 := tendsToPair_const (he := D.isLocalFrameOn) (g θ • y).2.1.1
    have h3 : Continuous fun t => (Circle.exp (t - θ) : ℂ) := by fun_prop
    refine (tendsto_gaugeField_const (he := D.isLocalFrameOn) (u := D.field) hn (g θ • y).2.1.1
      le_add_self (fun _ => (g θ • y).2.1.1) (h2.tendsto_fieldNorm (m + 2))
      (fun n => Circle.norm_coe _) ((h3.tendsto' θ 1 (by simp)).comp hx)).congr fun n => ?_
    have h4 : g (x n) • y = (g (x n) * (g θ)⁻¹) • g θ • y := by rw [mul_smul, inv_smul_smul]
    have h5 : (fun p => ((g (x n) * (g θ)⁻¹).1 p : ℂ)) = fun _ => (Circle.exp (x n - θ) : ℂ) :=
      funext fun p => by simp [hg, Circle.exp_sub, div_eq_mul_inv]
    rw [h4, Point.coe_smul _ (g θ • y), h5]
    rfl
  have h2 := tendsto_of_isPointTerm D.contMDiff_field D.field_ne_zero D.isTame (g θ • y).2.1
    (.of_forall fun n => (g (x n) • y).2.1) h1 (.of_forall fun n => hB (x n)) (hB θ)
  have h3 (θ : ℝ) : D.pointTerm (g θ • y).1 = termCongr D.sectionEquiv (B θ) :=
    (isPointTerm_pointTerm _).eq (isPointTerm_termCongr (hB θ))
  simp only [Function.comp_def, h3]
  exact ((termCongr D.sectionEquiv).continuous.tendsto _).comp h2

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hD

/-- **The signs of operators over the cylinder do not jump** if the late limit is turned by
constants. -/
theorem IsPointLine.exists_orientsMoving {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) (x y : D.Point) {g : ℝ → D.turns}
    (hg : ∀ θ p, (g θ).1 p = Circle.exp θ) :
    ∃ K, OrientsMoving K (fun θ => D.lines (-1) (by norm_num) (D.pointTerm (g θ • y).1)
      (D.pointTerm x.1)) fun θ => ρ (.inl (g θ • y)) (.inl x) := by
  have h := IsNormalLine.exists_lineOperators_smul (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) (hF' := D.isIdentification_pairs)
    (β := PointLabel.term) (g := g) (s := .inl y) hρ
  exact h (isInvertible_line_point hD) (isLineAction (-1) (by norm_num) carriesTerm_smul_point)
    (fun θ φ => Subtype.ext (funext fun p => by simp [hg, Circle.exp_add]))
    (continuous_pointTerm hg y) (.inl x)

end FurtherProofs.MonopoleKnot.SliceDatum
