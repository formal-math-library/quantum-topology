/-
Data of monopole Floer theory whose generators have labels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Nearby
import Canon.Lemmas.MonopoleFloer.Levels.SameClusters
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines

/-!
# Data with labels

Clusters of stationary pairs have labels.  The generators of regular data near these clusters have
labels, too, and so their complexes can be compared.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLevelled`: labels and levels of stationary pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.AreJoined`: trajectories between classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum`: regular data whose generators have
  labels.
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.IsVariant`: other allowed pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.IsEquiv`: equivalences of their complexes
  that respect the clusters.
-/

open Filter MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Λ : Type*} {A : Λ → ℝ}

/-- The levels of the stationary pairs of `D` are `κ` times the values, plus `b`.  The pairs of
level at most `a - ε` have labels, and the level of a pair with a label is its action, up to
`ε`. -/
structure IsLevelled (D : SliceDatum) (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))
    (κ b a ε : ℝ) : Prop where
  neg_two_le {x : MonopoleFloer.Field D.Slice} {k : ℤ} :
    IsStationary D.isLocalFrameOn D.field D.perturbation x → D.HasDegree x k →
      -2 ≤ κ * D.value x k + b
  exists_mem {x : MonopoleFloer.Field D.Slice} {k : ℤ} :
    IsStationary D.isLocalFrameOn D.field D.perturbation x → D.HasDegree x k →
      κ * D.value x k + b + ε ≤ a → ∃ m, x ∈ lab m
  abs_sub_le {x : MonopoleFloer.Field D.Slice} {k : ℤ} {m : GradedLabel A} :
    IsStationary D.isLocalFrameOn D.field D.perturbation x → D.HasDegree x k → x ∈ lab m →
      |κ * D.value x k + b - A m.label| ≤ ε

/-- A trajectory for a blend of the perturbations `q i` leads from the class `g` to the class `g'`.
The degree rises by `e`, and the energy is bounded by the fall of the value. -/
def Change.AreJoined {D : SliceDatum} (c c' : D.Change) {ι : Type*} [Fintype ι]
    (q : ι → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) (B : ℕ → ℝ) (n : ℕ) (ρ : ℝ)
    (e : ℤ) (g : c.datum.CriticalClass) (g' : c'.datum.CriticalClass) : Prop :=
  ∃ p z x y, IsBlend D.frame q B n ρ p ∧ IsFlowOn D.isLocalFrameOn D.field p univ z ∧
    TendsToField D.frame atBot z x ∧ TendsToField D.frame atTop z y ∧ g.IsRepresentedBy x ∧
    g'.IsRepresentedBy y ∧ (∀ k, c.datum.HasDegree x k → c'.datum.HasDegree y (k + e)) ∧
    ∀ s t, s ≤ t → ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 z τ) ^ 2 ≤
      5 * (c.datum.value x 0 - c'.datum.value y 0) + 2

/-- A regular change of the datum `D` whose generators have labels, with all choices that define its
complex.  Stationary pairs with labels of action at most `a` are allowed. -/
structure LabelledDatum (D : SliceDatum) (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))
    (a : ℝ) extends D.Change where
  isAdmissible : IsAdmissiblePerturbation D.isLocalFrameOn D.field perturbation
  isRegular : toChange.datum.IsRegular
  /-- The orientations of the trajectories. -/
  orientation : toChange.datum.OrientationData
  /-- The point where the action is defined. -/
  point : D.Slice
  /-- The section that defines the action. -/
  cut : {τ // IsGenericSection D.isLocalFrameOn D.field perturbation point τ}
  /-- The labels of the generators. -/
  label : toChange.datum.CriticalClass → Λ
  /-- The degrees of the generators in their clusters. -/
  degree : toChange.datum.CriticalClass → ℤ
  hasClusters : toChange.datum.HasClusters lab a label degree
  mem_allowed {x : MonopoleFloer.Field D.Slice} {m : GradedLabel A} :
    IsStationary D.isLocalFrameOn D.field perturbation x → x ∈ lab m → A m.label ≤ a → x ∈ allowed

namespace LabelledDatum

variable {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ}
  (X Y : D.LabelledDatum lab a)

/-- The datum with its orientations. -/
abbrev counted : CountedDatum := X.isRegular.counted X.orientation

/-- The action on the complex. -/
def action : Module.End ℤ (X.toChange.datum.CriticalClass →₀ ℤ) :=
  matrixEndomorphism fun a b => integralCut X.orientation X.cut a b

/-- The map `F` is an equivalence of the complexes of `X` and `Y` that respects the clusters and the
action. -/
abbrev IsEquiv (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
    (Y.toChange.datum.CriticalClass →₀ ℤ)) : Prop :=
  IsActionEquiv A a X.label X.degree Y.label Y.degree X.counted.differential X.action
    Y.counted.differential Y.action F

/-- The datum `X` where the pairs in `S` are allowed. -/
def withAllowed {S : Set (MonopoleFloer.Field D.Slice)}
    (hS : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ S → gaugeField D.isLocalFrameOn D.field g x ∈ S)
    (hr : SliceDatum.IsRegular
      (Change.datum { X.toChange with allowed := S, gaugeField_mem := hS })) {l deg}
    (hc : HasClusters (Change.datum { X.toChange with allowed := S, gaugeField_mem := hS }) lab a l
      deg)
    (hm : ∀ {x m}, IsStationary D.isLocalFrameOn D.field X.perturbation x → x ∈ lab m →
      A m.label ≤ a → x ∈ S) : D.LabelledDatum lab a where
  __ := X
  allowed := S
  gaugeField_mem := hS
  isRegular := hr
  label := l
  degree := deg
  hasClusters := hc
  mem_allowed := hm

/-- The data `X` and `Y` differ by their allowed pairs only. -/
def IsVariant : Prop :=
  ∃ (S : Set (MonopoleFloer.Field D.Slice)) (hS : _) (hr : _) (l : _) (deg : _) (hc : _) (hm : _),
    Y = X.withAllowed (S := S) (l := l) (deg := deg) hS hr hc hm

end LabelledDatum

end FurtherProofs.MonopoleKnot.SliceDatum
