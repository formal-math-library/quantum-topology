/-
The linearised monopole equations over a cylinder as operators on paths, and their signs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PathSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CylinderSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveConditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlicePaths

/-!
# The linearised monopole equations on paths

Square integrable fields over a cylinder are paths of triples over its slice.  Let `R` be the
inverse of the linearised monopole equations with one constant term.  Then the equations with other
terms become operators `1 + b R` on such paths, and coherent signs of the equations are coherent
signs of these operators.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.paths`: fields over a cylinder as paths, isometrically.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine β ρ τ`: the signs `τ` on paths belong to the
  signs `ρ` of the equations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.greenOperator_green`: **the equations** on paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.exists_isPathLine`: **their signs** on paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.eq_velocityOperator`: **trajectories** of
  index one.
-/

open scoped BoundedContinuousFunction RealInnerProductSpace
open MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Operators with further unknowns and equations in other terms. -/
private theorem borderedBy_apply_eq {X F P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (Φ : F ≃ₗᵢ[ℝ] P) {L j : X →L[ℝ] F} {T R : P →L[ℝ] P} {x : P} {J : X} (hT : T x = Φ (L J))
    (hR : R x = Φ (j J)) {p q : ℕ} (u : Fin p → F) (w : Fin q → F) (M : Matrix (Fin q) (Fin p) ℝ)
    (c : Fin p → ℝ) : borderedBy T (fun i => Φ (u i)) (fun k => innerSL ℝ (Φ (w k)) ∘L R) M (x, c) =
      (Φ (borderedBy L u (fun k => innerSL ℝ (w k) ∘L j) M (J, c)).1,
        (borderedBy L u (fun k => innerSL ℝ (w k) ∘L j) M (J, c)).2) := by
  simp [borderedBy_apply, hT, hR]

/-- Further equations without further unknowns. -/
private theorem borderedBy_eq_withForms {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {q : ℕ} (u : Fin 0 → F)
    (w : Fin q → E →L[ℝ] ℝ) : borderedBy L u w 0 = withForms L (.pi w) :=
  ContinuousLinearMap.ext fun x => by simp [borderedBy_apply, withForms]

namespace SliceDatum

variable (D : SliceDatum)

/-- Square integrable fields over the cylinder as paths of triples over the slice, isometrically. -/
def paths : Lp PairSpace 2 D.metric.cylinder.volume ≃ₗᵢ[ℝ]
    SquarePaths (Completion (SmoothSection D.pairs)) where
  toLinearEquiv := D.valuePaths.toLinearEquiv
  norm_map' f := by
    have h1 : ‖D.pairLp f‖ = ‖f‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg _ (eLpNorm_congr_norm_ae ?_)
      filter_upwards [coeFn_pairLp f] with p hp
      rw [hp, slicePair.norm_map]
    exact (LinearIsometryEquiv.norm_map D.pairs.sliceEquiv (D.pairLp f)).trans h1

variable {D}

theorem valuePaths_eq_paths (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.valuePaths f = D.paths f := rfl

theorem paths_apply (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    D.paths f = D.pairs.sliceEquiv (D.pairLp f) := congrArg D.pairs.sliceEquiv rfl

variable {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)

include hβ

theorem isGreen_green : IsGreen (D.green β) :=
  MetricBundle.isGreen_lineGreen (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    D.isIdentification_pairs hβ

theorem green_paths (J : D.spinc.pairs.jets) : D.green β (D.paths (D.line (.const ℝ β) J)) =
    D.paths (D.spinc.pairs.jetValue J) := by
  have h1 := MetricBundle.lineGreen_valuePaths (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (e := slicePair.symm.toContinuousLinearEquiv)
    (β := β) hβ J
  rw [← valuePaths_eq_paths]
  exact h1

/-- **The linearised monopole equations** on paths. -/
theorem greenOperator_green (b : ℝ →ᵇ D.ZeroTerm) (J : D.spinc.pairs.jets) :
    greenOperator (D.green β) (b - .const ℝ β) (D.paths (D.line (.const ℝ β) J)) =
      D.paths (D.line b J) := by
  have h1 := MetricBundle.greenOperator_lineGreen (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (e := slicePair.symm.toContinuousLinearEquiv)
    (β := β) hβ b J
  rw [← valuePaths_eq_paths (D.line (.const ℝ β) J)]
  exact h1.trans (valuePaths_eq_paths (D.line b J))

omit hβ

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

variable (β ρ τ) in
/-- The coherent signs `τ` of operators on paths are the signs `ρ` of the linearised equations. -/
structure IsPathLine : Prop where
  isGreenLine : IsGreenLine (H := Completion (SmoothSection D.pairs)) (σ := -1) (by norm_num)
    (D.green β) (fun s => s.term - β) τ
  apply_eq {s t : D.Limit} {p q : ℕ}
    {S : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    {S' : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)} :
    corner S ∈ D.lines (-1) (by norm_num) s.term t.term → S.IsInvertible →
      (∀ J c, S' (D.paths (D.line (.const ℝ β) J), c) = (D.paths (S (J, c)).1, (S (J, c)).2)) →
        S'.IsInvertible ∧ τ s t S' = ρ s t S

include hβ in
/-- **Signs of the linearised equations** as signs of operators on paths. -/
theorem IsLimitLine.exists_isPathLine (hρ : D.IsLimitLine ρ) : ∃ τ, IsPathLine β ρ τ := by
  have h := MetricBundle.exists_isGreenLine (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (e := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs (β := β)
    (b := (Limit.term : D.Limit → D.ZeroTerm)) (σ := ρ)
  have h1 := h hβ Limit.isInvertible_line
    (hρ.isSignedLine fun r s t => .of_forall fun a => isGlueing_limits a.1 r s t)
  exact h1.elim fun τ h => ⟨τ, h.1, fun hS hi hS' => h.2 hS hi hS'⟩

include hβ in
/-- Signs of equations with further unknowns and equations. -/
theorem IsPathLine.eq_borderedBy (h : IsPathLine β ρ τ) {s t : D.Limit} {b : ℝ →ᵇ D.ZeroTerm}
    (hb : D.line b ∈ D.lines (-1) (by norm_num) s.term t.term) {p q : ℕ}
    {u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
    {w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume} {M : Matrix (Fin q) (Fin p) ℝ}
    (hi : (borderedBy (D.line b) u (fun k => innerSL ℝ (w k) ∘L D.spinc.pairs.jetValue)
      M).IsInvertible)
    {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
    (hS : S = borderedBy (greenOperator (D.green β) (b - .const ℝ β)) (fun i => D.paths (u i))
      (fun k => innerSL ℝ (D.paths (w k)) ∘L D.green β) M) :
    S.IsInvertible ∧ τ s t S =
      ρ s t (borderedBy (D.line b) u (fun k => innerSL ℝ (w k) ∘L D.spinc.pairs.jetValue) M) := by
  refine h.apply_eq ((congrArg (· ∈ _) (corner_borderedBy _ _ _ _)).mpr hb) hi fun J c => ?_
  rw [hS]
  exact borderedBy_apply_eq (P := SquarePaths (Completion (SmoothSection D.pairs))) D.paths
    (greenOperator_green hβ b J) (green_paths hβ J) u w M c

include hβ in
/-- **The sign of a trajectory of index one** by an equation on paths which is positive on the
velocity. -/
theorem IsPathLine.eq_velocityOperator (h : IsPathLine β ρ τ) (hρ : D.IsLimitLine ρ)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hD : D.HasRegularLines)
    (hx : D.IsGenerator x) (hy : D.IsGenerator y) (h1 : D.flow x y = 1) {t₀ : ℝ}
    (ht₀ : timeDeriv 1 z t₀ ≠ 0) {K : D.spinc.pairs.jets}
    (hK : D.spinc.pairs.IsJet K.1 (D.pathEquiv (0, timeDeriv 1 z))) {s t : D.Limit}
    {b : ℝ →ᵇ D.ZeroTerm} (hb : D.line b = D.operator (D.pathEquiv (0, z)))
    (hst : D.line b ∈ D.lines (-1) (by norm_num) s.term t.term)
    {u : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume}
    {w : Fin 1 → Lp PairSpace 2 D.metric.cylinder.volume}
    (hw : 0 < ⟪w 0, D.spinc.pairs.jetValue K⟫)
    {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin 0 → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin 1 → ℝ)}
    (hS : S = borderedBy (greenOperator (D.green β) (b - .const ℝ β)) (fun i => D.paths (u i))
      (fun k => innerSL ℝ (D.paths (w k)) ∘L D.green β) 0) :
    S.IsInvertible ∧ τ s t S = ρ s t (D.velocityOperator hz.smooth t₀) := by
  have h2 := borderedBy_eq_withForms (D.line b) u
    fun k => innerSL ℝ (w k) ∘L D.spinc.pairs.jetValue
  have h3 := isInvertible_withForms_of_pos hz hD hx hy h1 ht₀ hK
    (ℓ := .pi fun k => innerSL ℝ (w k) ∘L D.spinc.pairs.jetValue) hw
  have h4 := withForms_eq_velocityOperator hz hD hx hy h1 ht₀ hK
    (ℓ := .pi fun k => innerSL ℝ (w k) ∘L D.spinc.pairs.jetValue) hw (hρ.orients s t) (hb ▸ hst)
  rw [← hb, ← h2] at h3 h4
  rw [← h4]
  exact h.eq_borderedBy hβ hst h3 hS

end SliceDatum

end FurtherProofs.MonopoleKnot
