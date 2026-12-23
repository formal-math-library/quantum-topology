/-
Official equivalences between data with labels, along a path of one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.NearChanges
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations

/-!
# Official equivalences

Continuation maps of short steps along a path of one-forms compare the complexes of data with
labels.  We look at their composites, as far as they are equivalences that respect the clusters.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsStepMap`: the continuation map of a short step.
* `FurtherProofs.MonopoleKnot.DataPath.IsOfficial`: composites of equivalences given by such maps.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsOfficial.isEquiv`
-/

open Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation (IsMapOf)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y) (s : ℝ)
  {ξ ξ' : Y → Fin 3 → ℝ}
  (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ')
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The map `F` is the continuation map of a step along the path of the exact one-forms with the
primitives `ξ + t • ξ'`.  All data are near those at the time `t`, up to `ρ`. -/
def IsStepMap (t ρ : ℝ) (X X' : (P.datum s).LabelledDatum lab a)
    (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  ∃ u u', |u - t| ≤ ρ ∧ |u' - t| ≤ ρ ∧
    (P.exactLine s hξ hξ').IsNearChange ρ (P.onLine hξ hξ' u X.toChange) ∧
    (P.exactLine s hξ hξ').IsNearChange ρ (P.onLine hξ hξ' u' X'.toChange) ∧
    let V := ((P.exactLine s hξ hξ').toLine (.step u u')).change (P.onLine hξ hξ' u X.toChange)
      (P.onLine hξ hξ' u' X'.toChange)
    IsMapOf (N := X.counted) (N' := X'.counted) V.ends (V.equation 1)
      {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ} F

open Classical in
/-- **Official equivalences** are composites of continuation maps for short steps and of maps that
change the allowed pairs only.  Near the time `t` the steps are shorter than `ρ t`. -/
inductive IsOfficial (ρ : ℝ → ℝ) : ∀ X X' : (P.datum s).LabelledDatum lab a,
    ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) → Prop
  | step {X X' F} (h : X.IsEquiv X' F) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hF : P.IsStepMap s hξ hξ' t (ρ t) X X' F) : IsOfficial ρ X X' F
  | restrict {X X' F} (h : X.IsEquiv X' F) (hX : X.IsVariant X')
    (hF : ∀ g g', F (single g 1) g' =
      if ∃ x, g.IsRepresentedBy x ∧ g'.IsRepresentedBy x then 1 else 0) : IsOfficial ρ X X' F
  | comp {X X' X'' F F'} (hF : IsOfficial ρ X X' F) (hF' : IsOfficial ρ X' X'' F') :
    IsOfficial ρ X X'' (F' ∘ₗ F)

variable {P s hξ hξ'}

theorem IsOfficial.isEquiv {ρ : ℝ → ℝ} {X X' : (P.datum s).LabelledDatum lab a} {F}
    (h : P.IsOfficial s hξ hξ' ρ X X' F) : X.IsEquiv X' F := by
  induction h with
  | step h => exact h
  | restrict h => exact h
  | comp _ _ h h' => exact h'.comp h

end FurtherProofs.MonopoleKnot.DataPath
