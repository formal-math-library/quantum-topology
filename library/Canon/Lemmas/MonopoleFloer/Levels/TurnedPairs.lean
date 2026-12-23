/-
The linearised monopole equations at any pair over a slice, after a turn of the one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SymmetricLimits
import Canon.Lemmas.MonopoleFloer.Levels.TermFields
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies

/-!
# Turned equations at any pair

The linearised monopole equations at a pair over a slice are given by a field of linear maps.  This
is also true after a turn of the one-forms, and for pairs which are not monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isPairOperator_turnedPart`
-/

open Manifold MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set
open ContinuousLinearMap (adjoint)
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {s : V}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The turned equations at any pair** `y` are given by a field of linear maps. -/
theorem exists_isPairOperator_turnedPart
    (ho : AreOpposite e (P.frame s) u (P.datum s).field 0 0) {β : (P.datum s).ZeroTerm}
    (hβ : ((P.datum s).line (.const ℝ β)).IsInvertible) (hβs : β.toLinearMap.IsSymmetric)
    {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c) (h : ∀ q, c ≤ 1 + w q ⬝ᵥ v q)
    (r : unitInterval) {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) :
    ∃ T T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
      (∀ q p, T q p = fieldTerm 1 (SeibergWitten.direction (P.isLocalFrameOn s)
        (P.datum s).field q) (imQ ((oppositeField y).1 q)) ((oppositeField y).2 q) p) ∧
      (∀ q, T' q = (P.datum s).turnedPart v w T r q) ∧
      adjoint (β - (P.datum s).fieldTerm T') = β - (P.datum s).fieldTerm T' ∧
      IsPairOperator he u (fun V => (P.datum s).oppositePath 1 (turnBack (fun _ => v) w r V))
        (oppositeOperator ((P.datum s).green β)) (.const ℝ (β - (P.datum s).fieldTerm T'))
          (fun _ q => imQ (y.1 q)) fun _ => y.2 := by
  have hy' : IsSmoothField (oppositeField y) := ⟨hy.1.neg, hy.2⟩
  obtain ⟨T, h1, h2⟩ := P.exists_limitTerm_eq hy'
  obtain ⟨S, hS⟩ := P.exists_turnedPart (X := Unit) (γ := fun _ => s) continuous_const
    (v := fun _ => v) (w := fun _ => w) (hv.comp contMDiff_snd) (hw.comp contMDiff_snd)
    (fun _ y => hc.trans_le (h y)) (.const _ T)
  have hT' (q : Y) : S ((), r) q = (P.datum s).turnedPart v w T r q := hS () r q
  have h3 : adjoint ((P.datum s).fieldTerm T) = (P.datum s).fieldTerm T :=
    h1 s ▸ (P.datum s).adjoint_limitTerm hy'
  have h4 (t : ℝ) : gaugeField (P.isLocalFrameOn s) (P.datum s).field 1
      (reverseField (fun _ => y) t) = oppositeField y := gaugeField_one _
  have h5 : IsSmoothFamily fun t => gaugeField (P.isLocalFrameOn s) (P.datum s).field 1
      (reverseField (fun _ => y) t) := by
    simp only [h4]
    exact ⟨hy'.1.comp contMDiff_snd, hy'.2.comp contMDiff_snd⟩
  have h6 {x₁ : MonopoleFloer.Field Y} (h : x₁ = oppositeField y) (hx₁ : IsSmoothField x₁) :
      (P.datum s).limitTerm hx₁ = (P.datum s).fieldTerm T := by
    subst h
    exact h1 s
  have h7 : IsPairOperator he u ((P.datum s).oppositePath 1)
      (oppositeOperator ((P.datum s).green β)) (.const ℝ (β - (P.datum s).fieldTerm T))
        (fun _ q => imQ (y.1 q)) fun _ => y.2 := by
    refine SliceDatum.isPairOperator_opposite (D := P.datum s) (he := he)
      ⟨contMDiff_const, fun _ => norm_one⟩ ho (z := fun _ => y)
      ⟨hy.1.comp contMDiff_snd, hy.2.comp contMDiff_snd⟩ h5 rfl hβ fun t => ?_
    exact congrArg (β - ·) (h6 (h4 (-t)) _).symm
  have h8 : adjoint (β - (P.datum s).fieldTerm T) = β - (P.datum s).fieldTerm T :=
    (map_sub _ _ _).trans (congrArg₂ (· - ·)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hβs).adjoint_eq h3)
  refine ⟨T, S ((), r), h2 s, hT',
    SliceDatum.adjoint_turnedPart (D := P.datum s) hv hw hc h hβ hT' hβs h8,
    SliceDatum.isPairOperator_turnedPart (D := P.datum s) hv hw hc h hβ hT'
      ⟨contMDiff_const, fun _ => norm_one⟩ h7 fun t V hV => ?_⟩
  have hu : u = fun y => -(P.datum s).field y := ho.symm.field
  exact IsTestField.pathHessian (he := he) (hu ▸ (P.datum s).contMDiff_field.neg_section)
    (fun y => hu ▸ neg_ne_zero.2 ((P.datum s).field_ne_zero y)) (A := fun _ q => imQ (y.1 q))
    (φ := fun _ => y.2) (imQCLM.contMDiff.comp (hy.1.comp contMDiff_snd))
      (hy.2.comp contMDiff_snd) hV t

end FurtherProofs.MonopoleKnot.DataPath
