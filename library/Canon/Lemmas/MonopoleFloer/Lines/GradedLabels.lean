/-
Clusters of monopoles with labels and degrees.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Lines.Labels
import Canon.Lemmas.MonopoleFloer.Push.Datum

/-!
# Clusters with labels and degrees

The monopoles for a path of one-forms may lie in clusters.  Each cluster has a label with an action
and a degree.  The levels of the monopoles are near the actions, and along trajectories the action
and the degree of the cluster fall together.  So the monopoles of near perturbations have a label,
and a degree within their cluster.

## Main definitions

* `MonopoleFloer.GradedLabel A`: labels with degrees.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasClusters D lab a l deg`: the labels and degrees of the
  critical classes of a datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling D lab w κ b a η E`: the clusters of a
  path of one-forms.
* `FurtherProofs.MonopoleKnot.SliceDatum.TendsToForm D q w`: perturbations that tend to a
  one-form.
-/

open FarTopology.InstantonClosed (symmOps)
open Filter Manifold MonopoleFloer Set Topology

noncomputable section

namespace MonopoleFloer

/-- A label and a degree of the pairs with this label. -/
@[ext]
structure GradedLabel {Λ : Type*} (A : Λ → ℝ) where
  /-- The label. -/
  label : Λ
  /-- The degree. -/
  degree : ℤ

/-- Smaller labels have a smaller action and a smaller degree. -/
instance {Λ : Type*} (A : Λ → ℝ) : PartialOrder (GradedLabel A) where
  le m l := m = l ∨ A m.label < A l.label ∧ m.degree < l.degree
  le_refl _ := .inl rfl
  le_trans := by
    rintro m l k (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr ⟨h.1.trans h'.1, h.2.trans h'.2⟩]
  le_antisymm := by
    rintro m l (rfl | h) (h' | h')
    exacts [rfl, rfl, h'.symm, (h.1.trans h'.1).false.elim]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Λ : Type*} {A : Λ → ℝ} (D : SliceDatum)
  (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))

/-- The critical classes of `D` have the labels `l` and the degrees `deg` in their clusters: classes
of action at most `a` have a representative with a label, and its degree is that of the label plus
that in the cluster. -/
structure HasClusters (a : ℝ) (l : D.CriticalClass → Λ) (deg : D.CriticalClass → ℤ) : Prop where
  exists_mem {c : D.CriticalClass} (hc : A (l c) ≤ a) :
    ∃ x, c.IsRepresentedBy x ∧ ∃ m, x ∈ lab m
  eq_of_mem {c : D.CriticalClass} {x : MonopoleFloer.Field D.Slice} {k : ℤ} {m : GradedLabel A}
    (hc : c.IsRepresentedBy x) (hk : D.HasDegree x k) (hx : x ∈ lab m) :
    l c = m.label ∧ deg c = k - m.degree

/-- The stationary pairs for the one-forms `w t` form clusters with the labels `lab`: the pairs of
level at most `a` have labels, and the level of a pair with a label is its action, up to `η`.  Here
the degree is that of any near operator.  Along trajectories of energy at most `E` the labels do not
rise. -/
structure IsClusterLabelling (w : ℝ → D.Slice → Fin 3 → ℝ) (κ : ℝ) (b : ℝ → ℝ) (a η E : ℝ) :
    Prop where
  isLabelling : IsLabelling D.isLocalFrameOn D.field lab
  gaugeField_mem {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {m : GradedLabel A}
    {x : MonopoleFloer.Field D.Slice} (hx : x ∈ lab m) (hx' : IsSmoothField x) {k l : ℤ}
    (hk : D.HasDegree x k) (hl : D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l) :
    gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩
  isTame (t : ℝ) : IsTame D.isLocalFrameOn D.field fun _ => (w t, 0)
  keepsLabels {t : ℝ} (ht : t ∈ Icc 0 1) (B : ℕ → ℝ) (n : ℕ) :
    KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w t, 0)) B n 0 E
  continuousOn : ContinuousOn b (Icc 0 1)
  neg_one_le {t : ℝ} (ht : t ∈ Icc 0 1) {x : MonopoleFloer.Field D.Slice} {T} {k : ℤ}
    (hx : IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x) (hT : T ∈ symmOps _)
    (hTx : ‖T - D.zeroPart x‖ ≤ 1) (hk : D.HasFlow T k) :
    -1 ≤ κ * (D.perturb (isTame t)).value x k + b t
  exists_mem {t : ℝ} (ht : t ∈ Icc 0 1) {x : MonopoleFloer.Field D.Slice} {T} {k : ℤ}
    (hx : IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x) (hT : T ∈ symmOps _)
    (hTx : ‖T - D.zeroPart x‖ ≤ 1) (hk : D.HasFlow T k)
    (ha : κ * (D.perturb (isTame t)).value x k + b t ≤ a) : ∃ m, x ∈ lab m
  abs_level_sub_le {t : ℝ} (ht : t ∈ Icc 0 1) {x : MonopoleFloer.Field D.Slice} {T} {k : ℤ}
    (hx : IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x) (hT : T ∈ symmOps _)
    (hTx : ‖T - D.zeroPart x‖ ≤ 1) (hk : D.HasFlow T k) {m : GradedLabel A} (hm : x ∈ lab m) :
    |κ * (D.perturb (isTame t)).value x k + b t - A m.label| ≤ η

/-- The perturbations `q n` tend to the one-form `w`, in one family. -/
def TendsToForm (q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (w : D.Slice → Fin 3 → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (Q : TameFamily D.isLocalFrameOn D.field E) (ε : ℕ → E), Tendsto ε atTop (𝓝 0) ∧
      ∀ n x, q n x = (w, 0) + Q.map (ε n) x

end FurtherProofs.MonopoleKnot.SliceDatum
