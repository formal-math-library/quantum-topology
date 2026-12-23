/-
The linearised monopole equations at the limit of a monopole.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TermFields
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFields
import Canon.Lemmas.MonopoleFloer.Signs.LimitDegrees

/-!
# The equations at the limit of a monopole

The limit of a monopole for a one-form is the part of order zero of the linearised monopole
equations.  So the opposite operators are given by these equations, also after a part of a turn of
the one-forms.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.exists_term_eq`: the field of linear maps.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.isPairOperator_turnedPart`: **turned
  equations.**
-/

open MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold
open private sliceTerm_sub_apply from Canon.Lemmas.MonopoleFloer.Levels.TermFields

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {a : MonopoleFloer.Field D.Slice} (ha : D.perturbation = fun _ => a)
  {m : D.Slice → Fin 3 → ℝ} {x : D.Limit}
include ha

/-- **The limit of a monopole** is a field of linear maps. -/
theorem IsLimitAt.exists_term_eq {y : MonopoleFloer.Field D.Slice} (hx : D.IsLimitAt m y x) :
    ∃ (hy : IsSmoothField y) (T : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)),
      x.term = D.fieldTerm T ∧ D.limitTerm hy = D.fieldTerm T := by
  obtain ⟨h1, hy, t, ht, rfl⟩ := hx
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  let T : C(D.Slice, SpinorPair →L[ℝ] SpinorPair) :=
    ⟨fun q => sliceTerm D.field y D.isLocalFrameOn q - sliceTerm D.field 0 D.isLocalFrameOn q,
      ((VortexLine.contMDiff_sliceTerm_of_direction hn hy).sub
        (VortexLine.contMDiff_sliceTerm_of_direction hn
          ⟨contMDiff_const, contMDiff_const⟩)).continuous⟩
  refine ⟨hy, T, ?_, limitTerm_eq_fieldTerm ha hy sliceTerm_sub_apply⟩
  exact (congrArg Prod.snd ht).trans
    (limitTerm_eq_fieldTerm (D := D.perturb h1) (a := (m, 0)) rfl hy sliceTerm_sub_apply)

omit ha in
/-- Monopoles with a limit are smooth. -/
private theorem IsLimitAt.isSmoothField {y : MonopoleFloer.Field D.Slice}
    (hx : D.IsLimitAt m (reverseField (fun _ => y) 0) x) : IsSmoothField y := by
  obtain ⟨-, hy, -⟩ := hx
  have h1 : IsSmoothField (oppositeField (reverseField (fun _ => y) 0)) := ⟨hy.1.neg, hy.2⟩
  rwa [reverseField, oppositeField_oppositeField] at h1

variable {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
  {y : MonopoleFloer.Field D.Slice} (hx : D.IsLimitAt m (reverseField (fun _ => y) 0) x)
include ho hβ hx

/-- **The linearised equations** at the limit of a monopole. -/
theorem IsLimitAt.isPairOperator : IsPairOperator he u (D.oppositePath 1)
    (oppositeOperator (D.green β)) (.const ℝ (β - x.term)) (fun _ q => imQ (y.1 q))
      fun _ => y.2 := by
  obtain ⟨hy, T, h1, h2⟩ := hx.exists_term_eq ha
  have h3 := hx.isSmoothField
  have h4 (t : ℝ) : gaugeField D.isLocalFrameOn D.field 1 (reverseField (fun _ => y) t) =
    reverseField (fun _ => y) 0 := gaugeField_one _
  have h5 {x₁ : MonopoleFloer.Field D.Slice} (h : x₁ = reverseField (fun _ => y) 0)
      (hx₁ : IsSmoothField x₁) : D.limitTerm hx₁ = D.fieldTerm T := by
    subst h
    exact h2
  have h6 : IsSmoothFamily fun t =>
      gaugeField D.isLocalFrameOn D.field 1 (reverseField (fun _ => y) t) := by
    simp only [h4]
    exact ⟨hy.1.comp contMDiff_snd, hy.2.comp contMDiff_snd⟩
  refine isPairOperator_opposite (he := he) ⟨contMDiff_const, fun _ => norm_one⟩ ho
    (z := fun _ => y) ⟨h3.1.comp contMDiff_snd, h3.2.comp contMDiff_snd⟩ h6 ha hβ fun t => ?_
  rw [h5 (h4 (-t)), ← h1]
  rfl

/-- **The linearised equations** at the limit of a monopole, after a part `r` of the turn of the
one-forms from `v` to `w`. -/
theorem IsLimitAt.isPairOperator_turnedPart {v w : D.Slice → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (h : ∀ q, c ≤ 1 + w q ⬝ᵥ v q) {T T' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hT : x.term = D.fieldTerm T) {r : unitInterval} (hT' : ∀ q, T' q = D.turnedPart v w T r q) :
    IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w r V))
      (oppositeOperator (D.green β)) (.const ℝ (β - D.fieldTerm T')) (fun _ q => imQ (y.1 q))
        fun _ => y.2 := by
  have h1 := hx.isPairOperator ha ho hβ (he := he)
  rw [hT] at h1
  refine SliceDatum.isPairOperator_turnedPart hv hw hc h hβ hT' ⟨contMDiff_const, fun _ => norm_one⟩
    h1 fun s V hV => ?_
  have hu : u = fun y => -D.field y := ho.symm.field
  exact IsTestField.pathHessian (he := he) (hu ▸ D.contMDiff_field.neg_section)
    (fun y => hu ▸ neg_ne_zero.2 (D.field_ne_zero y)) (A := fun _ q => imQ (y.1 q))
    (φ := fun _ => y.2) (imQCLM.contMDiff.comp (hx.isSmoothField.1.comp contMDiff_snd))
      (hx.isSmoothField.2.comp contMDiff_snd) hV s

end FurtherProofs.MonopoleKnot.SliceDatum
