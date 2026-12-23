/-
Sequences of paths of perturbations that move at one place or at two places.
-/
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps

/-!
# Late paths that move at two places

The perturbations of late data tend to one-forms. So do the paths of perturbations between them. We
look at paths which tend to a moving one-form, and at paths which move at two places, far from each
other: near the time zero, and near a late time.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSequence`: paths that tend to a moving one-form.
* `FurtherProofs.MonopoleKnot.DataPath.IsPlaceSequence`: paths that move at two places.
* `FurtherProofs.MonopoleKnot.DataPath.twoPlaceForm`: one-forms that move at two places.
* `FurtherProofs.MonopoleKnot.DataPath.familyCorrection`: what a combination of two of them lacks
  to be such a one-form.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The perturbations `p n` lead from the data `X n` to `X' n`, and they tend to the moving one-form
`w`. -/
structure IsLineSequence (X X' : ℕ → (P.datum s).LabelledDatum lab a) (w : ℝ → Y → Fin 3 → ℝ)
    (S : ℝ) (p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop where
  tendsToForm_left : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w (-S))
  tendsToForm_right : (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w S)
  exists_eq : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ θ : ℕ → ℝ → Y → Fin 3 → ℝ, (∀ n, IsSmoothFunctionFamily (θ n) ∧ ∀ t, S ≤ |t| → θ n t = 0) ∧
      TendsToPath (P.datum s).frame univ (fun n t => (θ n t, 0)) 0 ∧ ∀ n t x,
        p n t x = linePerturbation w (θ n) S (X n).perturbation (X' n).perturbation t x

/-- The perturbations `p n` lead from the data `X n` to `X' n` and move at two places.  Near the
time `0` they tend to the moving one-form `w`, and near the late time `c n` to `w'`. -/
structure IsPlaceSequence (X X' : ℕ → (P.datum s).LabelledDatum lab a) (w w' : ℝ → Y → Fin 3 → ℝ)
    (S : ℝ) (c : ℕ → ℝ) (p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop where
  tendsToForm_left : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w (-S))
  tendsToForm_right :
    (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w S + w' S - w' (-S))
  isTameFamily : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    IsTameFamily (P.datum s).isLocalFrameOn (P.datum s).field ⊤ p
  isTameFamily_shift : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    IsTameFamily (P.datum s).isLocalFrameOn (P.datum s).field ⊤ fun n t => p n (t + c n)
  tendsto_atTop : Tendsto c atTop atTop
  eventually_le {ρ : ℝ} : 0 < ρ → letI : MeasurableSpace Y := borel Y
    ∀ᶠ n in atTop, ∀ t x, IsSmoothField x →
      fieldNorm (P.datum s).frame 0 (p n t x - (w t + w' (t - c n) - w' (-S), 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.datum s).frame) + 1)
  eq_left (n : ℕ) (t : ℝ) : t ≤ -S → p n t = (X n).perturbation
  eq_middle (n : ℕ) (t : ℝ) : S ≤ t → t ≤ c n - S → p n t = p n S
  isTame_middle (n : ℕ) : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n S)
  eq_right (n : ℕ) (t : ℝ) : c n + S ≤ t → p n t = (X' n).perturbation

/-- The one-forms of the line with the primitives `Ξ u`, and then, at the time `c`, of a step from
its late one-form to that of `Ξ u'`. -/
def twoPlaceForm (P : DataPath Y) (s : ℝ) (Ξ : ℝ → ℝ → Y → Fin 3 → ℝ) (S c u u' t : ℝ) :
    Y → Fin 3 → ℝ :=
  let w (u t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
  w u t + (w ((TimeLine.step u u').toFun (t - c)) S - w u S)

/-- These one-forms make the combination of the lines for `u` and `u'` a line of the family. -/
def familyCorrection (P : DataPath Y) (s : ℝ) (Ξ : ℝ → ℝ → Y → Fin 3 → ℝ) (S c u u' r t : ℝ) :
    Y → Fin 3 → ℝ :=
  twoPlaceForm P s Ξ S c (AffineMap.lineMap u u' r) u' t -
    AffineMap.lineMap (twoPlaceForm P s Ξ S c u u' t) (twoPlaceForm P s Ξ S c u' u' t) r

end FurtherProofs.MonopoleKnot.DataPath
