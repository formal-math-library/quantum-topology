/-
Operators over the cylinder which cross zero in the direction normal to the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.ConstantRate
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms

/-!
# Crossings

At a boundary unstable critical point the rate in the direction normal to the boundary is negative.
If it is raised to a positive number, the operator over the cylinder gets a kernel of dimension one.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.raised`: a critical point with a positive rate.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCrossingSign`: the sign of these operators.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.carriesTerm_add_normalTerm`,
  `FurtherProofs.MonopoleKnot.SliceDatum.raised_smul`: gauge transformations carry these operators
  along.
-/

open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace
open Filter MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

section Terms

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] S}

private theorem inner_smul_eq (w v : S) :
    ⟪U w, U v⟫ • (U w : Completion S) = completionCongr U (⟪w, v⟫ • (w : Completion S)) := by
  rw [LinearIsometryEquiv.inner_map_map, map_smul, completionCongr_coe]

private theorem carriesTerm_add_smul {A : Module.End ℝ S}
    {b b' P P' : Completion S →L[ℝ] Completion S} (h : CarriesTerm A U b b')
    (hP : ∀ v : S, P' (U v) = completionCongr U (P v)) (m : ℝ) :
    CarriesTerm A U (b + m • P) (b' + m • P') := fun v => by
  rw [add_apply, add_apply, smul_apply, smul_apply, hP, add_right_comm, h, ← map_smul, ← map_add,
    add_right_comm]

end Terms

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The direction normal to the boundary at a gauge transform. -/
private theorem normalTerm_smul (g : D.turns) (x : D.Point) (h0 : x.1.radius = 0)
    (v : SmoothSection D.pairs) : D.normalTerm (g • x).1 (D.turnSection g v) =
      completionCongr (D.turnSection g) (D.normalTerm x.1 v) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨w, hw, -, h1, -⟩ := exists_normal_fields x h0
  obtain ⟨w', hw', -, h2, -⟩ := exists_normal_fields (g • x) h0
  have h3 : D.sectionEquiv w' = D.turnSection g (D.sectionEquiv w) := by
    rw [← sectionEquiv_turnFields (hn := hn) g w]
    refine congrArg D.sectionEquiv (FrameFields.ext' ?_)
    rw [hw', coe_turnFields, hw, LinearEquiv.symm_apply_apply]
    rfl
  rw [h3] at h2
  exact (h2 _).trans ((inner_smul_eq _ _).trans (congrArg _ (h1 v).symm))

/-- **Gauge transformations carry the linearised equation along**, also if the direction normal to
the boundary gets another rate. -/
theorem carriesTerm_add_normalTerm (g : D.turns) (x : D.Point) (h0 : x.1.radius = 0) (m : ℝ) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g)
      (D.pointTerm x.1 + m • D.normalTerm x.1)
      (D.pointTerm (g • x).1 + m • D.normalTerm (g • x).1) :=
  carriesTerm_add_smul (carriesTerm_smul_point g (.inl x)) (normalTerm_smul g x h0) m

/-- Gauge transformations keep the rate of a critical point. -/
theorem rate_smul (g : D.turns) (x : D.Point) :
    rate D.isLocalFrameOn D.field D.perturbation (g • x).1 =
      rate D.isLocalFrameOn D.field D.perturbation x.1 :=
  rate_gauge D.contMDiff_field D.field_ne_zero D.isTame (coe_mem_gaugeGroup g) x.2.1.1

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

/-- The critical point `x` on the boundary, with the rate in the normal direction changed to one. -/
def raised (x : D.Point) (h0 : x.1.radius = 0) : D.PlacedTerm :=
  ⟨(x.1, D.pointTerm x.1 +
    (1 - rate D.isLocalFrameOn D.field D.perturbation x.1) • D.normalTerm x.1),
    (placed hD x).2.1, isInvertible_line_add_normalTerm hD x h0 (by simp)⟩

theorem raised_smul (g : D.turns) (x : D.Point) (h0 : x.1.radius = 0) :
    raised hD (g • x) h0 = g • raised hD x h0 := by
  refine Subtype.ext (Prod.ext rfl ((congrArg (fun r : ℝ =>
    D.pointTerm (g • x).1 + (1 - r) • D.normalTerm (g • x).1) (rate_smul g x)).trans ?_))
  exact (carriesTerm_add_normalTerm g x h0 _).eq (carriesTerm_turnTerm g _)

/-- The operators over the cylinder which raise the rate in the normal direction at `x` to one have
the sign `κ`, if their kernel is oriented inwards. -/
def IsCrossingSign (ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume))
    (x : D.Point) (h0 : x.1.radius = 0) (κ : ℤ) : Prop :=
  ∀ {f χ : ℝ → ℝ} {c : ℝ →ᵇ D.ZeroTerm} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ}, Continuous f →
    (∀ᶠ t in atBot, f t = 0) →
    (∀ᶠ t in atTop, f t = 1 - rate D.isLocalFrameOn D.field D.perturbation x.1) →
    (∀ t, c t = D.pointTerm x.1 + f t • D.normalTerm x.1) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, 0 ≤ χ t) → χ ≠ 0 →
    (∀ v i, ℓ v i = ⟪D.pathLp fun t => (0, (0, fun y => χ t • x.1.spinor y)),
      D.spinc.pairs.jetValue v⟫) →
    (withForms (D.line c) ℓ).IsInvertible ∧
      ρ (.inl (raised hD x h0)) (.inl (placed hD x)) (withForms (D.line c) ℓ) = κ

end FurtherProofs.MonopoleKnot.SliceDatum
