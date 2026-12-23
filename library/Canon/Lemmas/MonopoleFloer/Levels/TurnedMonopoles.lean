/-
The linearised monopole equations at moving monopoles, after a part of a turn of the one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SymmetricLimits
import Canon.Lemmas.MonopoleFloer.Levels.TermFields
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns

/-!
# Turned equations at moving monopoles

Monopoles move along a way of data.  Then the parts of order zero of the linearised equations at
these monopoles are a continuous family of fields of linear maps.  This is also true if the
one-forms turn.  The turned equations stay symmetric, and they have unique solutions.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_term_eq`: the limits of moving monopoles.
* `FurtherProofs.MonopoleKnot.DataPath.exists_turnedPaths`: **turned equations.**
-/

open ContinuousLinearMap (adjoint)
open Manifold MonopoleFloer SeibergWitten SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Manifold
open private sliceTerm_sub_apply from Canon.Lemmas.MonopoleFloer.Levels.TermFields
open private isInvertible_unitaryLimit isTurn_neg isTurn_turnEnd norm_turnEnd from
  Canon.Lemmas.MonopoleFloer.Levels.TurnedFields
open private greenOperator_neg_neg from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The operators which lead from a limit to another one, backwards. -/
private theorem isInvertible_neg_greenOperator {D : SliceDatum} (t x : D.Limit) :
    (greenOperator (-D.green t.term) (.const ℝ (t.term - x.term))).IsInvertible := by
  have h1 := MetricBundle.isInvertible_greenOperator
    (Ψ := D.metric.cylinderEnd 1 (by norm_num)) t.isInvertible_line x.isInvertible_line
  have h2 := greenOperator_neg_neg (H := Completion (SmoothSection D.pairs)) (D.green t.term)
    (.const ℝ (x.term - t.term))
  have h3 : -BoundedContinuousFunction.const ℝ (x.term - t.term) = .const ℝ (t.term - x.term) :=
    BoundedContinuousFunction.ext fun _ => neg_sub _ _
  rw [h3] at h2
  rw [h2]
  exact h1

section Turn

variable {D : SliceDatum} {v w : D.Slice → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c) (h : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
  (t : D.Limit) {T T' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {r : unitInterval}
include hv hw hc h t

/-- **Turned equations** have unique solutions, also backwards. -/
private theorem isInvertible_neg_turnedPart (x : D.Limit) (hx : x.term = D.fieldTerm T)
    (hT : ∀ y, T' y = D.turnedPart v w T r y) :
    (greenOperator (-D.green t.term) (.const ℝ (t.term - D.fieldTerm T'))).IsInvertible := by
  have h0 := isInvertible_neg_greenOperator t x
  rw [hx] at h0
  have h1 := isInvertible_unitaryLimit
    (isTurn_neg (isTurn_turnEnd hv hw hc h t.isInvertible_line r))
    (norm_turnEnd (β := t.term) hv hw hc h r) h0
  rwa [SliceDatum.unitaryLimit_turnEnd hv hw hc h hT] at h1

/-- **Turned equations** at monopoles are symmetric. -/
private theorem adjoint_turnedPart_eq (ht : t.term.toLinearMap.IsSymmetric)
    {m : D.Slice → Fin 3 → ℝ} {z : MonopoleFloer.Field D.Slice} {x : D.Limit}
    (hz : D.IsLimitAt m z x) (hx : x.term = D.fieldTerm T)
    (hT : ∀ y, T' y = D.turnedPart v w T r y) : adjoint (D.fieldTerm T') = D.fieldTerm T' := by
  have h1 : adjoint t.term = t.term :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 ht).adjoint_eq
  have h2 : adjoint (D.fieldTerm T) = D.fieldTerm T := by
    obtain ⟨h, hy, s, hs, rfl⟩ := hz
    have h2 : D.fieldTerm T = (D.perturb h).limitTerm hy := hx.symm.trans (congrArg Prod.snd hs)
    rw [h2]
    exact (D.perturb h).adjoint_limitTerm hy
  have h3 := SliceDatum.adjoint_turnedPart hv hw hc h t.isInvertible_line hT ht
    (by rw [map_sub, h1, h2])
  rw [map_sub, h1] at h3
  exact sub_right_injective h3

end Turn

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

section Terms

variable {W : Type*} [TopologicalSpace W] {γ : W → V} {m : W → Y → Fin 3 → ℝ}
  {z : W → MonopoleFloer.Field Y}
  (hz : Continuous fun p : W × Y => ((z p.1).1 p.2, (z p.1).2 p.2))
  {x : ∀ a, (P.datum (γ a)).Limit} (hx : ∀ a, (P.datum (γ a)).IsLimitAt (m a) (z a) (x a))
include hz hx

/-- **The limits of moving monopoles** are a continuous family of fields of linear maps. -/
theorem exists_term_eq : ∃ T : C(W, C(Y, SpinorPair →L[ℝ] SpinorPair)),
    (∀ a, (x a).term = (P.datum (γ a)).fieldTerm (T a)) ∧
    ∀ a y p, T a y p = fieldTerm 1 (SeibergWitten.direction (P.isLocalFrameOn (γ a))
      (P.datum (γ a)).field y) (imQ ((z a).1 y)) ((z a).2 y) p := by
  let T (q : W × Y) : SpinorPair →L[ℝ] SpinorPair :=
    sliceTerm (P.datum (γ q.1)).field (z q.1) (P.isLocalFrameOn (γ q.1)) q.2 -
      sliceTerm (P.datum (γ q.1)).field 0 (P.isLocalFrameOn (γ q.1)) q.2
  have h1 (a y p) : T (a, y) p = fieldTerm 1 (SeibergWitten.direction (P.isLocalFrameOn (γ a))
      (P.datum (γ a)).field y) (imQ ((z a).1 y)) ((z a).2 y) p := sliceTerm_sub_apply y p
  have h2 : Continuous fun y => (√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y :=
    (SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
      (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero).continuous.congr (P.direction_datum 0)
  have h3 : Continuous T := continuous_clm_apply.2 fun p => by
    have h3 := (contDiff_fieldTerm 1).continuous.comp ((h2.comp continuous_snd).prodMk
      ((imQCLM.continuous.comp (continuous_fst.comp hz)).prodMk
        ((continuous_snd.comp hz).prodMk (continuous_const (y := p)))))
    refine h3.congr fun q => ((h1 q.1 q.2 p).trans ?_).symm
    rw [P.direction_datum]
    rfl
  refine ⟨ContinuousMap.curry ⟨T, h3⟩, fun a => ?_, h1⟩
  obtain ⟨h4, hy, t, ht, h5⟩ := hx a
  rw [h5]
  exact (congrArg Prod.snd ht).trans (SliceDatum.limitTerm_eq_fieldTerm
    (D := (P.datum (γ a)).perturb h4) (a := (m a, 0)) rfl hy (h1 a))

end Terms

/-- **Turned equations at moving monopoles.** The one-forms turn from `v` towards `w`. The parts of
order zero are continuous, they are symmetric, and the equations have unique solutions. -/
theorem exists_turnedPaths {γ : unitInterval → V} (hγ : Continuous γ) {v w : V → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => v p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => w p.1 p.2) {c : ℝ}
    (hc : 0 < c) (h : ∀ a y, c ≤ 1 + w (γ a) y ⬝ᵥ v (γ a) y) {m : unitInterval → Y → Fin 3 → ℝ}
    {z : unitInterval → MonopoleFloer.Field Y}
    (hz : Continuous fun p : unitInterval × Y => ((z p.1).1 p.2, (z p.1).2 p.2))
    {x t : ∀ a, (P.datum (γ a)).Limit} (hx : ∀ a, (P.datum (γ a)).IsLimitAt (m a) (z a) (x a))
    (ht : ∀ a, (t a).term.toLinearMap.IsSymmetric) :
    ∃ (T₀ T₁ : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)) (T : ∀ a, Path (T₀ a) (T₁ a)),
      (Continuous fun p : unitInterval × unitInterval => T p.1 p.2) ∧
      (∀ a, (x a).term = (P.datum (γ a)).fieldTerm (T₀ a)) ∧
      (∀ a y p, T₀ a y p = fieldTerm 1 (SeibergWitten.direction (P.isLocalFrameOn (γ a))
        (P.datum (γ a)).field y) (imQ ((z a).1 y)) ((z a).2 y) p) ∧
      (∀ a r y, T a r y = (P.datum (γ a)).turnedPart (v (γ a)) (w (γ a)) (T₀ a) r y) ∧
      (∀ a r, adjoint ((P.datum (γ a)).fieldTerm (T a r)) = (P.datum (γ a)).fieldTerm (T a r)) ∧
      ∀ a r, (greenOperator (-(P.datum (γ a)).green (t a).term)
        (.const ℝ ((t a).term - (P.datum (γ a)).fieldTerm (T a r)))).IsInvertible := by
  refine (P.exists_term_eq hz hx).elim fun S ⟨h1, h2⟩ => (P.exists_turnedPart hγ hv hw
    (fun a y => hc.trans_le (h a y)) S).elim fun S' h3 => ?_
  have h4 (a) : S' (a, 0) = S a := ContinuousMap.ext fun y => (h3 a 0 y).trans
    (P.turnedPart_zero (γ a) (v (γ a)) (w (γ a)) (S a) y)
  have h5 {f : V → Y → Fin 3 → ℝ}
      (hf : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => f p.1 p.2) (a : V) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (f a) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun a => S a, fun a => S' (a, 1), fun a => ⟨⟨fun r => S' (a, r), by fun_prop⟩, h4 a, rfl⟩,
    S'.continuous, h1, h2, fun a => h3 a, fun a r => ?_, fun a r => ?_⟩
  · exact adjoint_turnedPart_eq (h5 hv (γ a)) (h5 hw (γ a)) hc (h a) (t a) (ht a) (hx a) (h1 a)
      (h3 a r)
  · exact isInvertible_neg_turnedPart (h5 hv (γ a)) (h5 hw (γ a)) hc (h a) (t a) (x a) (h1 a)
      (h3 a r)

end DataPath

end FurtherProofs.MonopoleKnot
