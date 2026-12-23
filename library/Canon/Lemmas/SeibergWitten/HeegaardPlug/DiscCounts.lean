/-
Complexes with labels that show the numbers of holomorphic discs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FunctionalSum
import Canon.Lemmas.MonopoleFloer.Levels.ShiftMap
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidDiscs

/-!
# Numbers of discs in monopole complexes

The generators of a monopole complex have labels `(x, k)`, where `x` is a generator of a Heegaard
diagram.  For some one-forms there is a single generator for each `k`.  Their complexes are
equivalent to that of another one-form, and they show the numbers of the diagram in it.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.AreSingle X x y`: single generators.
* `SeibergWitten.HeegaardPlug.HasDiscSums`: differentials that are sums over rigid discs.
* `SeibergWitten.HeegaardPlug.HasShifts`: actions that lead from `(x, k + 1)` to `(x, k)`.
* `SeibergWitten.HeegaardPlug.HasDiscCounts`: the numbers of the diagram in one complex.
* `SeibergWitten.HeegaardPlug.HasOfficialCounts`: the same for all near data.
-/

open Filter Finsupp FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum

variable {D : SliceDatum} {J : Type*} {A : J → ℝ}
  {lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) → Set (MonopoleFloer.Field D.Slice)} {a : ℝ}

/-- The generators `y k` of `X` have the labels `(x, k)` and inner degree zero, and no others have
these labels, if their action is at most `a`. -/
def AreSingle (X : D.LabelledDatum lab a) (x : J) (y : ℕ → X.toChange.datum.CriticalClass) : Prop :=
  ∀ k : ℕ, A x + k ≤ a → X.label (y k) = (x, k) ∧ X.degree (y k) = 0 ∧
    ∀ g, X.label g = (x, k) → g = y k

end FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {A : E.spinGenerators s → ℝ} {a : ℝ}

section

variable {D : SliceDatum} {lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) →
    Set (MonopoleFloer.Field D.Slice)} {R : Type*} [CommRing R] (or : E.Orientations)

/-- The numbers of the diagram are seen in the complex of `X₀`, through those of the data `X x` with
the single generators `y x k`.  The maps `K x` lead from `X x` to `X₀`, and the maps `P x` lead
back.  Seen in this way, the differential of `X₀` counts holomorphic discs.  The action on `X x`
leads from `y x (k + 1)` to `y x k`. -/
structure HasDiscCounts (X₀ : D.LabelledDatum lab a)
    (X : E.spinGenerators s → D.LabelledDatum lab a)
    (K : ∀ x, ((X x).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
      (X₀.toChange.datum.CriticalClass →₀ ℤ))
    (P : ∀ x, (X₀.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
      ((X x).toChange.datum.CriticalClass →₀ ℤ))
    (y : ∀ x, ℕ → (X x).toChange.datum.CriticalClass) (σ ε : E.spinGenerators s × ℕ → Rˣ) :
    Prop where
  isShiftMap (x : E.spinGenerators s) : IsShiftMap A a (X x).label (X x).degree (X x).action
  action_apply (x : E.spinGenerators s) (k : ℕ) (h : A x + (k + 1) ≤ a) :
    (((X x).action (single (y x (k + 1)) 1) (y x k) : ℤ) : R) = ε (x, k + 1) * ε (x, k)
  differential_apply (l m : E.spinGenerators s × ℕ) (hl : A l.1 + l.2 ≤ a) (hm : A m.1 + m.2 ≤ a) :
    ((P m.1 (K m.1 (single (y m.1 m.2) 1)) (y m.1 m.2) *
      P m.1 (X₀.counted.differential (K l.1 (single (y l.1 l.2) 1))) (y m.1 m.2) : ℤ) : R) =
        σ l * ε l * ε m * (discCount or s l.1 m.1 (l.2 - m.2) : ℤ)

end

variable [CompactSpace Y] [ConnectedSpace Y]

/-- For admissible perturbations near the one-form `v` there are data whose differential is a sum
over the rigid discs that end at `x`, as far as it leads to single generators with the labels
`(x, k)`. -/
def HasDiscSums (Q : DataPath Y) (r : ℝ) (x : E.spinGenerators s) (v : Y → Fin 3 → ℝ)
    (lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) →
      Set (MonopoleFloer.Field Y)) (a : ℝ) : Prop :=
  let D := Q.datum r
  ∀ q, D.TendsToForm q v →
    (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q i)) → ∀ᶠ i in atTop,
      ∃ X : D.LabelledDatum lab a, X.perturbation = q i ∧
        ∀ (k : ℕ) (l : E.spinGenerators s × ℕ) (t), A x + k < A l.1 + l.2 → A l.1 + l.2 ≤ a →
          X.label t = (x, k) → X.degree t = 0 → (∀ g, X.label g = (x, k) → g = t) →
            ∃ (_ : Fintype (RigidDisc l.1 x (l.2 - k))) (ε : RigidDisc l.1 x (l.2 - k) → ℤˣ)
            (ζ : RigidDisc l.1 x (l.2 - k) → (_ →₀ ℤ) →ₗ[ℤ] ℤ),
              IsFunctionalSum (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) X.label X.degree
                X.counted.differential l t ε ζ

/-- For admissible perturbations near the one-form `v` there are sections that define the action as
a map which leads from `(x, k + 1)` to `(x, k)`, for single generators with these labels. -/
def HasShifts (Q : DataPath Y) (r : ℝ) (x : E.spinGenerators s) (v : Y → Fin 3 → ℝ)
    (lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) →
      Set (MonopoleFloer.Field Y)) (a : ℝ) : Prop :=
  let D := Q.datum r
  ∀ q, D.TendsToForm q v →
    (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q i)) → ∀ᶠ i in atTop,
      ∃ (p : Y) (τ : BlownUp Y → ℂ), IsGenericSection D.isLocalFrameOn D.field (q i) p τ ∧
        ∀ X : D.LabelledDatum lab a, X.perturbation = q i → X.point = p → X.cut.1 = τ →
          IsShiftMap A a X.label X.degree X.action ∧ ∀ (k : ℕ) (g g'), A x + (k + 1) ≤ a →
            X.label g = (x, k + 1) → X.label g' = (x, k) → IsUnit (X.action (single g 1) g')

/-- The complexes of data near the one-forms `v x` and `v₀` show the numbers of the diagram in the
ring `R`, through equivalences between them, for suitable sections that define the actions and up to
signs `σ` of the degrees. -/
def HasOfficialCounts (or : E.Orientations) (R : Type*) [CommRing R] (Q : DataPath Y) (r : ℝ)
    (v₀ : Y → Fin 3 → ℝ) (v : E.spinGenerators s → Y → Fin 3 → ℝ) {N : ℕ}
    (d : E.spinGenerators s × ℕ → ZMod N)
    (lab : GradedLabel (fun l : E.spinGenerators s × ℕ => A l.1 + l.2) →
      Set (MonopoleFloer.Field Y)) (a : ℝ) : Prop :=
  let D := Q.datum r
  ∀ q₀ (q : E.spinGenerators s → ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y),
    D.TendsToForm q₀ v₀ → (∀ x, D.TendsToForm (q x) (v x)) →
    (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q₀ i)) →
    (∀ x i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q x i)) →
    ∀ᶠ i in atTop, ∃ (p : E.spinGenerators s → Y) (τ : E.spinGenerators s → BlownUp Y → ℂ),
      (∀ x, IsGenericSection D.isLocalFrameOn D.field (q x i) (p x) (τ x)) ∧
      ∀ (X₀ : D.LabelledDatum lab a) (X : E.spinGenerators s → D.LabelledDatum lab a),
        X₀.perturbation = q₀ i →
        (∀ x, (X x).perturbation = q x i ∧ (X x).point = p x ∧ (X x).cut.1 = τ x) →
        ∃ K P, (∀ x, (X x).IsEquiv X₀ (K x)) ∧ (∀ x, X₀.IsEquiv (X x) (P x)) ∧
          ∀ y, (∀ x, (X x).AreSingle x (y x)) →
            ∃ (σ : ZMod N → Rˣ) (ε : E.spinGenerators s × ℕ → Rˣ), Function.Periodic σ 2 ∧
              HasDiscCounts or X₀ X K P y (fun l => σ (d l)) ε

end SeibergWitten.HeegaardPlug
