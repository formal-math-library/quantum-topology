/-
The sign of a generator at each monopole with its label.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns
import Canon.Lemmas.MonopoleFloer.Signs.TurnedEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine

/-!
# Signs of generators at single monopoles

Let an exact one-form have only one monopole with a label, up to gauge.  The generator with this
label, for data near the one-form, has a sign, seen from some monopole.  It is the sign seen from
each monopole with the label, for it does not change along gauge transforms.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasSign.exists_hasEndSign`
-/

open MeasureTheory MonopoleFloer Set SeibergWitten.VortexSurface

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasSign

open InstantonKnot

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X : D.LabelledDatum lab a}
  {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {κ : D.LimitPath → ℤ} {r : ℝ} {g : X.toChange.datum.CriticalClass} {μ : ℤ}

/-- Larger neighbourhoods of the monopole. -/
theorem mono {r' : ℝ} {v : D.Slice → Fin 3 → ℝ} (h : X.HasSign ρ κ r v g μ) (hr : r ≤ r') :
    X.HasSign ρ κ r' v g μ :=
  let ⟨x, s, e, h1, h2, h3, h4, h5⟩ := h
  ⟨x, s, e, h1, h2, h3, h4, h5.mono hr⟩

/-- **The sign of a generator** may be read at each monopole with its label. -/
theorem exists_hasEndSign (hκ : IsPathSign ρ κ) {ξ : D.Slice → Fin 3 → ℝ}
    (h : X.HasSign ρ κ r (exactForm D.isLocalFrameOn ξ) g μ) {l : GradedLabel A}
    {x : MonopoleFloer.Field D.Slice} (hx : D.IsOnlyPair lab l ξ x) (hg : X.label g = l.label) :
    ∃ s, D.IsLimitAt (exactForm D.isLocalFrameOn ξ) x s ∧ ∃ e,
      X.toChange.IsLimitSign X.isRegular.hasRegularLines ρ X.counted.normalSigns.line e ∧
      X.toChange.HasEndSign X.isRegular.hasRegularLines κ e r s g μ := by
  obtain ⟨y, s, e, ⟨d, hy⟩, hys, hs, he, h⟩ := h
  obtain ⟨γ, hγ, rfl⟩ := hx.exists_eq hys hy hg
  let g : D.turns := ⟨fun y => ⟨γ y, mem_sphere_zero_iff_norm.2 (hγ.2 y)⟩, hγ.1⟩
  exact ⟨g • s, hs.smul g, e, he, h.smul hκ he.smul g⟩

end FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasSign
