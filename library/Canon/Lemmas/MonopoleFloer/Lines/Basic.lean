/-
Four-dimensional lines between data of monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.JoinedNeck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.LateEnds

/-!
# Lines between two data

Two data of monopole Floer theory on one three-manifold are joined by a metric and a spin-c
structure on the product with the line.  The perturbations of the data act on its ends only, and a
self-dual form acts between them.  A line to a second datum and one from there to a third one are
joined in a long neck, on which the second perturbation acts.  This perturbation may end early, up
to a one-form.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Change`: other perturbations and other allowed pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line D D' f f'`: the lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.const D hR`: the constant line.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint V V'`: joined lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.equation J hc β`: the equation with the weight
  `β` on the neck.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints`: the monopoles on joined lines have
  allowed limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer
open Real (smoothTransition)
open FurtherProofs.PropertyP (lateTime)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

/-- Another perturbation and other allowed pairs for the datum `D`. -/
structure Change (D : SliceDatum) where
  /-- The perturbation. -/
  perturbation : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice
  isTame : IsTame D.isLocalFrameOn D.field perturbation
  /-- The allowed pairs. -/
  allowed : Set (MonopoleFloer.Field D.Slice)
  gaugeField_mem (g : D.Slice → ℂ) (x : MonopoleFloer.Field D.Slice) : g ∈ gaugeGroup D.Slice →
    x ∈ allowed → gaugeField D.isLocalFrameOn D.field g x ∈ allowed

/-- The changed datum. -/
abbrev Change.datum {D : SliceDatum} (c : D.Change) : SliceDatum :=
  { D with
    perturbation := c.perturbation
    isTame := c.isTame
    allowed := c.allowed
    gaugeField_mem := c.gaugeField_mem }

end SliceDatum

section Change

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {D D' : SliceDatum}

/-- The four-manifold between changed data. -/
def SpincBundle.Cobordism.change (W : S.Cobordism (fun _ : Unit => D) fun _ : Unit => D')
    (c : D.Change) (c' : D'.Change) :
    S.Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum where
  sign_mul_self := W.sign_mul_self
  map
    | .inl _ => W.map (.inl ())
    | .inr _ => W.map (.inr ())
  mem_source_map
    | .inl _ => W.mem_source_map (.inl ())
    | .inr _ => W.mem_source_map (.inr ())
  isIdentification
    | .inl _ => W.isIdentification (.inl ())
    | .inr _ => W.isIdentification (.inr ())
  time := W.time
  isEndSystem := by
    convert W.isEndSystem using 2 with k
    rcases k with k | k <;> rfl
  isIdentification_plus
    | .inl _ => W.isIdentification_plus (.inl ())
    | .inr _ => W.isIdentification_plus (.inr ())
  isIdentification_minus
    | .inl _ => W.isIdentification_minus (.inl ())
    | .inr _ => W.isIdentification_minus (.inr ())

end Change

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum}

/-- A *line* from the datum `D` to the datum `D'`: a metric and a spin-c structure on `ℝ × Y` which
are those of the cylinder over `D` before the time `start` and those of the cylinder over `D'` after
the time `stop`. -/
structure SliceDatum.Line (D D' : SliceDatum) (f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
    (f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) where
  /-- The metric. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4
  /-- The spin-c structure. -/
  bundle : SpincBundle frame
  /-- The self-dual form. -/
  base : ℝ × Y → PairSpace
  isForm_base : bundle.IsForm base
  /-- The end of the first cylinder. -/
  start : ℝ
  /-- The beginning of the second cylinder. -/
  stop : ℝ
  start_lt_stop : start < stop
  /-- The cylinders. -/
  cylinders : bundle.Cobordism (fun _ : Unit => D) fun _ : Unit => D'
  map_inl (t : ℝ) (y : D.Slice) : t < 0 → cylinders.map (.inl ()) (t, y) = (start + t, f y)
  map_inr (t : ℝ) (y : D'.Slice) : 0 < t → cylinders.map (.inr ()) (t, y) = (stop + t, f' y)
  tsupport_base_subset : tsupport base ⊆ Icc (start - 22) (stop + 22) ×ˢ univ

namespace SliceDatum.Line

variable {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f')

/-- The line between changed data. -/
def change (c : D.Change) (c' : D'.Change) : c.datum.Line c'.datum f f' where
  frame := V.frame
  bundle := V.bundle
  base := V.base
  isForm_base := V.isForm_base
  start := V.start
  stop := V.stop
  start_lt_stop := V.start_lt_stop
  cylinders := V.cylinders.change c c'
  map_inl := V.map_inl
  map_inr := V.map_inr
  tsupport_base_subset := V.tsupport_base_subset

/-- The ends on which the perturbations act begin later than the cylinders. -/
def ends : V.bundle.Cobordism (fun _ : Unit => D) fun _ : Unit => D' :=
  V.cylinders.late (R := 20) (by norm_num)

/-- The equation with the metric `G`. -/
def equation (G : V.frame.Stretch) : Equation V.frame :=
  (V.ends.equation G).add fun _ => V.base

/-- The part between the cylinders. -/
def core : Set (ℝ × Y) := Icc V.start V.stop ×ˢ univ

/-- The time on the first end, backwards. -/
def timeBefore (p : ℝ × Y) : ℝ := lateTime (V.start - 20 - p.1 - 1)

/-- The time on the second end. -/
def timeAfter (p : ℝ × Y) : ℝ := lateTime (p.1 - (V.stop + 20) - 1)

/-- The lines `V` and `V'` are joined in a line with a long neck. -/
structure Joint (V : D.Line D' f f') (V' : D'.Line D'' f' f'') where
  /-- The joined line. -/
  line : D.Line D'' f f''
  /-- Half of the length of the neck. -/
  radius : ℝ
  /-- The neck. -/
  neck : LongNeck V.frame V.timeAfter V'.frame V'.timeBefore line.frame radius
  isNeckOf : IsNeckOf neck line.bundle V.ends.swap V'.ends
  hasOuterEnds : HasOuterEnds neck V.ends.swap V'.ends line.ends
  base_left (x : ℝ × Y) : x ∈ neck.left.source → line.base (neck.left x) = V.base x
  base_right (x : ℝ × Y) : x ∈ neck.right.source → line.base (neck.right x) = V'.base x

namespace Joint

variable {V : D.Line D' f f'} {V' : D'.Line D'' f' f''} (J : V.Joint V')

/-- Joined lines between changed data. -/
def change (c : D.Change) (c' : D'.Change) (c'' : D''.Change) :
    (V.change c c').Joint (V'.change c' c'') where
  line := J.line.change c c''
  radius := J.radius
  neck := J.neck
  isNeckOf :=
    { isIdentification_plus_left := J.isNeckOf.isIdentification_plus_left
      isIdentification_minus_left := J.isNeckOf.isIdentification_minus_left
      isIdentification_plus_right := J.isNeckOf.isIdentification_plus_right
      isIdentification_minus_right := J.isNeckOf.isIdentification_minus_right
      isEndTime_left := J.isNeckOf.isEndTime_left
      isEndTime_right := J.isNeckOf.isEndTime_right
      sign_eq := J.isNeckOf.sign_eq
      apply_neck := J.isNeckOf.apply_neck }
  hasOuterEnds := ⟨J.hasOuterEnds.apply_left, J.hasOuterEnds.apply_right⟩
  base_left := J.base_left
  base_right := J.base_right

/-- The neck as a part of the cylinder over the datum in the middle. -/
def middle : J.line.bundle.Neck where
  datum := D'
  times := Ioo 0 (2 * J.radius + 6)
  map := (J.isNeckOf.exists_map ()).choose
  source_map := by simpa [Ioo_def] using (J.isNeckOf.exists_map ()).choose_spec.1
  isIdentification_plus := (J.isNeckOf.exists_map ()).choose_spec.2.1
  isIdentification_minus := (J.isNeckOf.exists_map ()).choose_spec.2.2.1

/-- The perturbation acts on the whole neck if `c = 0`.  If `c = 1`, it ends earlier by the time
`a`. -/
def weight (a c t : ℝ) : ℝ := smoothTransition (t - 1) *
  ((1 - c) * smoothTransition (2 * J.radius + 5 - t) +
    c * smoothTransition (2 * J.radius + 5 - a - t))

/-- The equation with the perturbation of the neck with the weight `β`.  Where it is missing, the
one-form `c` acts. -/
def equation {c : D'.Slice → Fin 3 → ℝ}
    (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0)) (β : ℝ → ℝ) : Equation J.line.frame :=
  ((J.line.equation 1).add (J.middle.term β)).add
    ((J.middle.perturb hc).term fun t => J.weight 0 0 t - β t)

/-- The forms which are in `B` on the first line and in `B'` on the second one. -/
def forms (B B' : Set (ℝ × Y → PairSpace)) : Set (ℝ × Y → PairSpace) :=
  {η | J.line.bundle.IsForm η ∧
    (∃ ζ ∈ B, ∀ x ∈ J.neck.left.source, η (J.neck.left x) = ζ x) ∧
    ∃ ζ ∈ B', ∀ x ∈ J.neck.right.source, η (J.neck.right x) = ζ x}

end Joint

/-- The constant line.  The part between its cylinders has the length `2 R + 2`. -/
def const (D : SliceDatum) {R : ℝ} (hR : 0 ≤ R) : D.Line D (.refl _ _ _) (.refl _ _ _) where
  frame := D.metric.cylinder
  bundle := D.spinc
  base := 0
  isForm_base := ⟨MetricBundle.isSmooth_zero, .zero, fun _ => ⟨rfl, rfl⟩⟩
  start := -(R + 1)
  stop := R + 1
  start_lt_stop := by linarith
  cylinders := D.cylinder.late hR
  map_inl t y _ := Prod.ext (show t + -1 * R + -1 = -(R + 1) + t by ring) rfl
  map_inr t y _ := Prod.ext (show t + 1 * R + 1 = R + 1 + t by ring) rfl
  tsupport_base_subset := by simp

variable [MeasurableSpace Y] [BorelSpace Y] {N N' N'' : CountedDatum}
  {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- The monopoles on joints with necks of length at least `2 r` have allowed limits, also if the
perturbation on the neck ends earlier by a time up to `b`.  Here `B` and `B'` are convex sets of
forms. -/
def KeepsJoints (V : N.Line N'.toSliceDatum f f') (V' : N'.Line N''.toSliceDatum f' f'')
    (E : Set (N.CriticalClass × N''.CriticalClass)) {c : N'.Slice → Fin 3 → ℝ}
    (hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)) (B B' : Set (ℝ × Y → PairSpace))
    (r b : ℝ) : Prop :=
  ∀ J : V.Joint V', r ≤ J.radius → ∀ a ∈ Icc 0 b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ η ∈ J.forms B B',
    SpincBundle.Continuation.Keeps J.line.ends E
      ((J.equation hc (J.weight a s)).add fun _ => (2 : ℝ) • η)

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
