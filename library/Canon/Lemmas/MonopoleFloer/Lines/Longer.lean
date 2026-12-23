/-
Joined lines with longer necks.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.LateEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Stretch

/-!
# Joined lines with longer necks

Two lines are joined in a long neck.  If the neck becomes longer, then the joined line is the same
manifold with another metric, which changes in a slab of the neck only.  So the equations for all
lengths are equations on one line.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.longerLine`: the joined line for the other
  metric.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.longer`: the joint with the longer neck.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.fromLonger`: the identity as an isomorphism.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.map_inl_eq`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.map_inr_eq`: the cylinders of a joined line.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.relates_fromLonger`: the equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.forms_longer`: the self-dual forms.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.exists_longer`: longer necks are other
  metrics.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer
open Real (smoothTransition)
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_of_ge lateTime_of_nonpos
  lateTime_pos_iff monotone_lateTime)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D' f f'}
  {V' : D'.Line D'' f' f''} (J : V.Joint V')

private theorem timeAfter_map_inl (V : D.Line D' f f') {p : ℝ × D.Slice} (hp : p.1 < 0) :
    V.timeAfter (V.cylinders.map (.inl ()) p) = -1 :=
  (congrArg V.timeAfter (V.map_inl p.1 p.2 hp)).trans <| lateTime_of_nonpos <| by
    show V.start + p.1 - (V.stop + 20) - 1 ≤ 0
    linarith [V.start_lt_stop]

private theorem timeBefore_map_inr (V : D.Line D' f f') {p : ℝ × D'.Slice} (hp : 0 < p.1) :
    V.timeBefore (V.cylinders.map (.inr ()) p) = -1 :=
  (congrArg V.timeBefore (V.map_inr p.1 p.2 hp)).trans <| lateTime_of_nonpos <| by
    show V.start - 20 - (V.stop + p.1) - 1 ≤ 0
    linarith [V.start_lt_stop]

/-- **The first cylinder** of the joined line is that of the first line. -/
theorem map_inl_eq [T2Space Y] {p : ℝ × D.Slice} (hp : p.1 < 0) :
    J.line.cylinders.map (.inl ()) p = J.neck.left (V.cylinders.map (.inl ()) p) := by
  let e := (SpincBundle.Ends.toEnd J.line.cylinders (.inl ())).toMetricEnd
  have h1 := ((V.cylinders.isIdentification_plus (.inl ())).trans
    J.isNeckOf.isIdentification_plus_left).toIsIdentification
  have h2 (q : ℝ × D.Slice) : 0 < -1 * q.1 ↔ q.1 < 0 := by
    constructor <;> intro h <;> linarith
  have h3 {q : ℝ × D.Slice} : q ∈ e.map.source ↔ q.1 < 0 := (e.mem_source_map q).trans (h2 q)
  refine (e.eqOn_map_of_late (R := 20) h1 (fun q hq => ⟨?_, ?_⟩) (fun q hq => ?_) (h3.2 hp)).symm
  · exact (V.cylinders.mem_source_map (.inl ()) q).2 ((h2 q).2 (h3.1 hq))
  · show V.cylinders.map (.inl ()) q ∈ J.neck.left.source
    rw [J.neck.isNeckHalf_left.source_eq]
    exact (timeAfter_map_inl V (h3.1 hq)).trans_lt (by linarith [J.neck.pos])
  · have h4 : 20 < -1 * q.1 := hq
    have h5 : ((q.1 + 20 : ℝ) + -1 * 20, q.2) = q := Prod.ext (by ring) rfl
    have h6 := J.hasOuterEnds.apply_left () (q.1 + 20, q.2)
      ((J.line.ends.mem_source_map (.inl ()) _).2 (by
        show 0 < -1 * (q.1 + 20)
        linarith))
    exact (congrArg (fun q => J.neck.left (V.cylinders.map (.inl ()) q)) h5).symm.trans
      (h6.symm.trans (congrArg (J.line.cylinders.map (.inl ())) h5))

/-- **The second cylinder** of the joined line is that of the second line. -/
theorem map_inr_eq [T2Space Y] {p : ℝ × D''.Slice} (hp : 0 < p.1) :
    J.line.cylinders.map (.inr ()) p = J.neck.right (V'.cylinders.map (.inr ()) p) := by
  let e := (SpincBundle.Ends.toEnd J.line.cylinders (.inr ())).toMetricEnd
  have h1 := ((V'.cylinders.isIdentification_plus (.inr ())).trans
    J.isNeckOf.isIdentification_plus_right).toIsIdentification
  have h2 (q : ℝ × D''.Slice) : 0 < 1 * q.1 ↔ 0 < q.1 := by rw [one_mul]
  have h3 {q : ℝ × D''.Slice} : q ∈ e.map.source ↔ 0 < q.1 := (e.mem_source_map q).trans (h2 q)
  refine (e.eqOn_map_of_late (R := 20) h1 (fun q hq => ⟨?_, ?_⟩) (fun q hq => ?_) (h3.2 hp)).symm
  · exact (V'.cylinders.mem_source_map (.inr ()) q).2 ((h2 q).2 (h3.1 hq))
  · show V'.cylinders.map (.inr ()) q ∈ J.neck.right.source
    rw [J.neck.isNeckHalf_right.source_eq]
    exact (timeBefore_map_inr V' (h3.1 hq)).trans_lt (by linarith [J.neck.pos])
  · have h4 : 20 < 1 * q.1 := hq
    have h5 : ((q.1 - 20 : ℝ) + 1 * 20, q.2) = q := Prod.ext (by ring) rfl
    have h6 := J.hasOuterEnds.apply_right () (q.1 - 20, q.2)
      ((J.line.ends.mem_source_map (.inr ()) _).2 (by
        show 0 < 1 * (q.1 - 20)
        linarith))
    exact (congrArg (fun q => J.neck.right (V'.cylinders.map (.inr ()) q)) h5).symm.trans
      (h6.symm.trans (congrArg (J.line.cylinders.map (.inr ())) h5))

/-- The cylinders do not meet the neck. -/
private theorem time_map_notMem [T2Space Y] (k : Unit ⊕ Unit)
    {p : ℝ × (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D'') k).Slice}
    (hp : p ∈ (J.line.cylinders.map k).source) :
    J.neck.time (J.line.cylinders.map k p) + J.radius ∉ Ioo 0 (2 * J.radius) := by
  have hr := J.neck.pos
  rcases k with k | k
  · have h0 : p.1 < 0 := by
      have h1 : 0 < -1 * p.1 := (J.line.cylinders.mem_source_map (.inl ()) p).1 hp
      linarith
    have h1 := timeAfter_map_inl V h0
    have h2 := J.neck.isNeckHalf_left.apply_eq _ (h1.trans_lt (by linarith))
    rintro ⟨h3, -⟩
    rw [show J.neck.time (J.line.cylinders.map (.inl k) p) = _ from
      (congrArg J.neck.time (J.map_inl_eq h0)).trans (h2.trans (congrArg (· - J.radius) h1))] at h3
    linarith
  · have h0 : 0 < p.1 := by
      have h1 : 0 < 1 * p.1 := (J.line.cylinders.mem_source_map (.inr ()) p).1 hp
      linarith
    have h1 := timeBefore_map_inr V' h0
    have h2 : -J.neck.time (J.neck.right (V'.cylinders.map (.inr ()) p)) = _ :=
      J.neck.isNeckHalf_right.apply_eq _ (h1.trans_lt (by linarith))
    rintro ⟨-, h3⟩
    have h4 := (congrArg (-J.neck.time ·) (J.map_inr_eq h0)).trans
      (h2.trans (congrArg (· - J.radius) h1))
    linarith

variable (Z : Slab J.radius) {a : ℝ} (ha : 0 ≤ a)

include ha in
private theorem longer_map [T2Space Y] (k : Unit ⊕ Unit)
    (p : ℝ × (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D'') k).Slice)
    (hp : p ∈ (J.line.cylinders.map k).source) :
    (J.neck.longer Z a).toFun (J.line.cylinders.map k p) = 1 :=
  J.neck.longer_eq_one Z ha fun h =>
    J.time_map_notMem k hp ⟨Z.nonneg.trans_lt h.1, h.2.trans_le Z.le⟩

include ha in
private theorem longer_eq_one [T2Space Y] (x : ℝ × Y)
    (hx : x ∉ {x | J.line.cylinders.time x ≤ 0}) : (J.neck.longer Z a).toFun x = 1 := by
  obtain ⟨k, p, hp, rfl⟩ := J.line.cylinders.isEndSystem.exists_map_eq (not_le.1 hx)
  exact J.longer_map Z ha k p hp

/-- The joined line for the metric for which the neck is longer. -/
def longerLine [T2Space Y] : D.Line D'' f f'' where
  frame := J.line.frame.stretch (J.neck.longer Z a)
  bundle := J.line.bundle.stretch (J.neck.longer Z a)
  base := J.line.base
  isForm_base := (SpincBundle.isForm_stretch_iff (J.line.cylinders.isEndSystem.isCompact_le 0)
    (J.longer_eq_one Z ha)).2 J.line.isForm_base
  start := J.line.start
  stop := J.line.stop
  start_lt_stop := J.line.start_lt_stop
  cylinders := SpincBundle.Ends.stretch J.line.cylinders (J.longer_map Z ha)
  map_inl := J.line.map_inl
  map_inr := J.line.map_inr
  tsupport_base_subset := J.line.tsupport_base_subset

section Half

variable {T T' T'' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {s s' : ℝ × Y → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {Φ : Unit → T'.End (𝓡 3)}
  {hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)} {hs : IsEndTime Φ s}
  {κ : TimeChange}

/-- On a half of a longer neck only the points at late times are moved. -/
private theorem longerHalf_iff {ζ η : ℝ × Y → PairSpace} (hζ : ∀ x, 0 < s x → ζ x = 0) :
    (∀ x ∈ (X.longerHalf hΦ hs κ).source, η (X.longerHalf hΦ hs κ x) = ζ x) ↔
      ∀ x ∈ X.left.source, η (X.left x) = ζ x := by
  have h1 (x : ℝ × Y) : ζ (moveEnds Φ κ x) = ζ x := by
    rcases le_or_gt (s x) 0 with h | h
    · exact congrArg ζ (moveEnds_of_neg hΦ κ hs h)
    · exact (hζ _ ((κ.lt_toFun le_rfl h).trans_eq (apply_moveEnds hΦ κ hs x).symm)).trans
        (hζ x h).symm
  have h2 (x : ℝ × Y) : moveEnds Φ κ x ∈ (X.longerHalf hΦ hs κ).source ↔ x ∈ X.left.source := by
    rw [X.mem_source_longerHalf, apply_moveEnds hΦ κ hs, κ.strictMono.lt_iff_lt,
      X.isNeckHalf_left.source_eq]
    rfl
  have h3 (x : ℝ × Y) : η (X.longerHalf hΦ hs κ (moveEnds Φ κ x)) = η (X.left x) :=
    congrArg η (X.longerHalf_moveEnds hΦ hs κ x)
  refine ⟨fun h x hx => (h3 x).symm.trans ((h _ ((h2 x).2 hx)).trans (h1 x)), fun h x hx => ?_⟩
  obtain ⟨x, rfl⟩ := (hs.moved hΦ κ).surjective x
  exact (h3 x).trans ((h x ((h2 x).1 hx)).trans (h1 x).symm)

end Half

private theorem timeAfter_nonpos (V : D.Line D' f f') {x : ℝ × Y} (hx : x.1 ≤ V.stop + 22) :
    V.timeAfter x ≤ 0 :=
  not_lt.1 fun h => by linarith [lateTime_pos_iff.1 h]

private theorem timeBefore_nonpos (V : D.Line D' f f') {x : ℝ × Y} (hx : V.start - 22 ≤ x.1) :
    V.timeBefore x ≤ 0 :=
  not_lt.1 fun h => by linarith [lateTime_pos_iff.1 h]

/-- **The joint with the longer neck.** -/
def longer [T2Space Y] : V.Joint V' where
  line := J.longerLine Z ha
  radius := J.radius + a / 2
  neck := J.isNeckOf.lengthened Z ha
  isNeckOf := J.isNeckOf.isNeckOf_lengthened Z ha
  hasOuterEnds := J.isNeckOf.hasOuterEnds_lengthened Z ha J.hasOuterEnds fun _ _ => rfl
  base_left := (longerHalf_iff fun _ hx => image_eq_zero_of_notMem_tsupport fun h =>
    (timeAfter_nonpos V (V.tsupport_base_subset h).1.2).not_gt hx).2 J.base_left
  base_right := (longerHalf_iff (X := J.neck.swap) fun _ hx => image_eq_zero_of_notMem_tsupport
    fun h => (timeBefore_nonpos V' (V'.tsupport_base_subset h).1.1).not_gt hx).2 J.base_right

/-- The identity from the joint with the longer neck to the given one. -/
def fromLonger [T2Space Y] : (J.longer Z ha).line.bundle.Transport J.line.bundle :=
  .ofIdentification (J.line.cylinders.isEndSystem.isCompact_le 0) (J.longer_eq_one Z ha)
    (J.longer Z ha).line.bundle.plus.isIdentification_refl rfl rfl

theorem isFlat_fromLonger [T2Space Y] :
    (J.fromLonger Z ha).IsFlat (J.longer Z ha).line.ends J.line.ends fun _ _ => 1 :=
  SpincBundle.Transport.isFlat_ofIdentification _ _ _ _ _
    (MetricFrame.IsNeckTime.posDef_slowed _ _ _) (fun k p _ => rfl) fun x hx =>
      J.longer_eq_one Z ha x fun h => by
        have h1 : 0 < J.line.cylinders.time x - 20 := hx
        linarith [show J.line.cylinders.time x ≤ 0 from h]

section Terms

variable {T T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {S : SpincBundle T}
  {S' : SpincBundle T'}

/-- The perturbation of a neck which has other times. -/
private theorem term_eq {n : SliceDatum} {I I' : Set ℝ}
    {φ φ' : OpenPartialHomeomorph (ℝ × n.Slice) (ℝ × Y)} {h₁ h₂ h₃ h₄ h₅ h₆} {s : ℝ → ℝ}
    (h : ∀ t y, (t, y) ∈ φ.source → (s t, y) ∈ φ'.source ∧ φ' (s t, y) = φ (t, y))
    (h' : φ'.target ⊆ φ.target) {β β' : ℝ → ℝ} {u v : ℝ × Y → PairSpace} {x : ℝ × Y}
    (hβ : ∀ t y, (t, y) ∈ φ.source → β' (s t) = β t)
    (huv : ∀ t y, (t, y) ∈ φ.source → β t ≠ 0 →
      n.perturbation ((n.pathEquiv.symm fun p => u (φ' p)).2 (s t)) =
        n.perturbation ((n.pathEquiv.symm fun p => v (φ p)).2 t)) :
    SpincBundle.Neck.term (S := S') ⟨n, I', φ', h₄, h₅, h₆⟩ β' u x =
      SpincBundle.Neck.term (S := S) ⟨n, I, φ, h₁, h₂, h₃⟩ β v x := by
  by_cases hx : x ∈ φ.target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ φ.source, φ p = x := ⟨_, φ.map_target hx, φ.right_inv hx⟩
    obtain ⟨h7, h8⟩ := h t y hp
    refine (if_pos (h8 ▸ φ'.map_source h7)).trans (Eq.trans ?_ (if_pos hx).symm)
    rw [φ.left_inv hp, ← h8, φ'.left_inv h7]
    show β' (s t) • _ = β t • _
    rw [hβ t y hp]
    rcases eq_or_ne (β t) 0 with h0 | h0
    · rw [h0, zero_smul, zero_smul]
    · exact congrArg (β t • ·) (congrArg (fun z : MonopoleFloer.Field n.Slice =>
        n.pathEquiv (0, fun _ => z) (t, y)) (huv t y hp h0))
  · exact (if_neg fun h7 => hx (h' h7)).trans (if_neg hx).symm

end Terms

private theorem mem_source_middle {t : ℝ} {y : D'.Slice} :
    (t, y) ∈ J.middle.map.source ↔ t ∈ Ioo 0 (2 * J.radius + 6) :=
  (Set.ext_iff.1 J.middle.source_map (t, y)).trans (and_iff_left (mem_univ y))

private theorem middle_eq_left {t : ℝ} (ht : t ∈ Ioo 0 (2 * J.radius + 3)) (y : D'.Slice) :
    J.middle.map (t, y) = J.neck.left (V.ends.map (.inr ()) (t, y)) :=
  (J.isNeckOf.exists_map ()).choose_spec.2.2.2.1 t y (by simpa using ht)

private theorem middle_eq_right {t : ℝ} (ht : t ∈ Ioo 3 (2 * J.radius + 6)) (y : D'.Slice) :
    J.middle.map (t, y) = J.neck.right (V'.ends.map (.inl ()) (t - (2 * J.radius + 6), y)) :=
  ((J.isNeckOf.exists_map ()).choose_spec.2.2.2.2.1 t y (by simpa using ht)).trans
    (congrArg (fun c => J.neck.right (V'.ends.map (.inl ()) (t + -c, y))) (one_mul _))

/-- **The neck in the middle** of the joint with the longer neck. -/
private theorem middle_longer [T2Space Y] (t : ℝ) (y : D'.Slice)
    (h : (t, y) ∈ J.middle.map.source) :
    (Z.flow a (t - 3) + 3, y) ∈ (J.longer Z ha).middle.map.source ∧
      (J.longer Z ha).middle.map (Z.flow a (t - 3) + 3, y) = J.middle.map (t, y) := by
  obtain ⟨h1, h2⟩ := J.mem_source_middle.1 h
  have h3 : -3 < Z.flow a (t - 3) := (Z.left a).lt_toFun (by norm_num) (by linarith)
  have h4 : Z.flow a (t - 3) < 2 * J.radius + 3 + a :=
    ((Z.left a).strictMono (by linarith : t - 3 < 2 * J.radius + 3)).trans_eq
      (Z.flow_of_ge ha (by linarith [Z.le]))
  have h0 : (J.longer Z ha).radius = J.radius + a / 2 := rfl
  refine ⟨(J.longer Z ha).mem_source_middle.2 ⟨by linarith, by linarith⟩, ?_⟩
  rcases lt_or_ge t (2 * J.radius + 3) with h5 | h5
  · have h6 : Z.flow a (t - 3) < 2 * J.radius + a :=
      ((Z.left a).strictMono (by linarith : t - 3 < 2 * J.radius)).trans_eq (Z.flow_of_ge ha Z.le)
    rw [middle_eq_left _ ⟨by linarith, by linarith⟩, J.middle_eq_left ⟨h1, h5⟩]
    refine congrArg J.neck.left ((moveEnds_map
      (Φ := fun k => ((SpincBundle.Ends.swap V.ends).toEnd (.inl k)).toMetricEnd)
      (SpincBundle.Ends.disjoint_inl _) (Z.left a).symm () (p := (_, y)) ?_).trans ?_)
    · exact (V.ends.mem_source_map (.inr ()) (_, y)).2
        ((by linarith : 0 < Z.flow a (t - 3) + 3).trans_eq (one_mul _).symm)
    · refine congrArg (V.ends.map (.inr ())) (Prod.ext ?_ rfl)
      show 1 * (Z.flow (-a) (1 * (Z.flow a (t - 3) + 3) - 3) + 3) = t
      rw [one_mul, one_mul, add_sub_cancel_right, Z.flow_neg_flow, sub_add_cancel]
  · have h6 : 0 < Z.flow a (t - 3) := (Z.left a).lt_toFun le_rfl (by linarith [J.neck.pos])
    rw [middle_eq_right _ ⟨by linarith, by linarith⟩,
      J.middle_eq_right ⟨by linarith [J.neck.pos], h2⟩]
    refine congrArg J.neck.right ((moveEnds_map
      (Φ := fun k => ((SpincBundle.Ends.toEnd V'.ends) (.inl k)).toMetricEnd)
      (SpincBundle.Ends.disjoint_inl _) (Z.right ha).symm () (p := (_, y)) ?_).trans ?_)
    · refine (V'.ends.mem_source_map (.inl ()) (_, y)).2 ?_
      show 0 < -1 * (Z.flow a (t - 3) + 3 - (2 * (J.radius + a / 2) + 6))
      linarith
    · refine congrArg (V'.ends.map (.inl ())) (Prod.ext ?_ rfl)
      show -1 * (2 * J.radius - Z.flow (-a) (2 * J.radius + a - (-1 * (Z.flow a (t - 3) + 3 -
        (2 * (J.radius + a / 2) + 6)) - 3)) + 3) = t - (2 * J.radius + 6)
      rw [show 2 * J.radius + a - (-1 * (Z.flow a (t - 3) + 3 - (2 * (J.radius + a / 2) + 6)) - 3) =
        Z.flow a (t - 3) by ring, Z.flow_neg_flow]
      ring

private theorem target_middle_longer [T2Space Y] :
    (J.longer Z ha).middle.map.target ⊆ J.middle.map.target := by
  intro x hx
  obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ (J.longer Z ha).middle.map.source,
      (J.longer Z ha).middle.map p = x :=
    ⟨_, (J.longer Z ha).middle.map.map_target hx, (J.longer Z ha).middle.map.right_inv hx⟩
  obtain ⟨h1, h2⟩ : t ∈ Ioo 0 (2 * (J.radius + a / 2) + 6) := (J.longer Z ha).mem_source_middle.1 hp
  have h3 := Z.flow_flow_neg a (t - 3)
  have h4 : (Z.flow (-a) (t - 3) + 3, y) ∈ J.middle.map.source := by
    refine J.mem_source_middle.2 ⟨?_, ?_⟩ <;> by_contra! h5
    · have h6 := (Z.left a).strictMono.monotone (show Z.flow (-a) (t - 3) ≤ -3 by linarith)
      linarith [h3.symm.trans_le (h6.trans_eq (Z.flow_of_le (by linarith [Z.nonneg])))]
    · have h6 := (Z.left a).strictMono.monotone
        (show 2 * J.radius + 3 ≤ Z.flow (-a) (t - 3) by linarith)
      linarith [(Z.flow_of_ge ha (by linarith [Z.le])).symm.trans_le (h6.trans_eq h3)]
  have h5 := (J.middle_longer Z ha _ y h4).2
  rw [add_sub_cancel_right, h3, sub_add_cancel] at h5
  exact h5 ▸ J.middle.map.map_source h4

/-- The perturbation which acts on the whole neck. -/
private theorem weight_longer [T2Space Y] (t : ℝ) :
    (J.longer Z ha).weight 0 0 (Z.flow a (t - 3) + 3) = J.weight 0 0 t := by
  have hr := J.neck.pos
  have hw (J : V.Joint V') (t : ℝ) : J.weight 0 0 t =
      smoothTransition (t - 1) * smoothTransition (2 * J.radius + 5 - t) := by simp [weight]
  have h0 : (J.longer Z ha).radius = J.radius + a / 2 := rfl
  rw [hw, hw, h0]
  congr 1
  · rcases le_or_gt t 3 with h | h
    · rw [Z.flow_of_le (by linarith [Z.nonneg]), sub_add_cancel]
    · have h1 : 0 < Z.flow a (t - 3) := (Z.left a).lt_toFun le_rfl (by linarith)
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith)]
  · rcases le_or_gt (2 * J.radius + 3) t with h | h
    · rw [Z.flow_of_ge ha (by linarith [Z.le])]
      exact congrArg _ (by ring)
    · have h1 : Z.flow a (t - 3) < Z.flow a (2 * J.radius) := (Z.left a).strictMono (by linarith)
      rw [Z.flow_of_ge ha Z.le] at h1
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith)]

/-- The perturbation which ends before the slab. -/
private theorem weight_longer_one [T2Space Y] {b : ℝ} (hb : 2 * J.radius + 2 - b ≤ Z.lower)
    (t : ℝ) : (J.longer Z ha).weight (b + a) 1 (Z.flow a (t - 3) + 3) = J.weight b 1 t := by
  have hw (J : V.Joint V') (b t : ℝ) : J.weight b 1 t =
      smoothTransition (t - 1) * smoothTransition (2 * J.radius + 5 - b - t) := by simp [weight]
  have h0 : (J.longer Z ha).radius = J.radius + a / 2 := rfl
  rw [hw, hw, h0]
  rcases le_or_gt (t - 3) Z.lower with h | h
  · rw [Z.flow_of_le h, sub_add_cancel]
    congr 2
    ring
  · have h1 : Z.flow a Z.lower < Z.flow a (t - 3) := (Z.left a).strictMono h
    rw [Z.flow_of_le le_rfl] at h1
    rw [smoothTransition.zero_of_nonpos (x := 2 * J.radius + 5 - b - t) (by linarith),
      smoothTransition.zero_of_nonpos (x := 2 * (J.radius + a / 2) + 5 - _ - _) (by linarith),
      mul_zero, mul_zero]

/-- The time on the neck in the middle. -/
private theorem time_middle {t : ℝ} (ht : t ∈ Ioo 0 (2 * J.radius + 3)) (y : D'.Slice) :
    J.neck.time (J.middle.map (t, y)) = lateTime (t - 1) - J.radius := by
  have h2 : V.timeAfter (V.ends.map (.inr ()) (t, y)) = lateTime (t - 1) :=
    (J.isNeckOf.isEndTime_left.apply_map () (t, y)
      ((V.ends.mem_source_map (.inr ()) (t, y)).2 (by simpa using ht.1))).trans
        (congrArg lateTime (congrArg (· - 1) (one_mul t)))
  rw [J.middle_eq_left ht, ← h2]
  refine J.neck.isNeckHalf_left.apply_eq _ (h2.trans_lt ?_)
  rw [lateTime_lt_iff (mul_pos two_pos J.neck.pos)]
  linarith [ht.2]

include ha in
/-- The metrics do not change before the slab. -/
private theorem longer_middle {t : ℝ} (ht : 0 < t) (h : t ≤ Z.lower + 3) (y : D'.Slice) :
    (J.neck.longer Z a).toFun (J.middle.map (t, y)) = 1 := by
  refine J.neck.longer_eq_one Z ha fun h1 => ?_
  have h2 := monotone_lateTime (show t - 1 ≤ Z.lower + 2 by linarith)
  rw [lateTime_of_ge (by linarith [Z.nonneg] : 2 ≤ Z.lower + 2), add_sub_cancel_right] at h2
  rw [J.time_middle ⟨ht, by linarith [Z.lt, Z.le]⟩ y] at h1
  linarith [h1.1]

include ha in
/-- **The metrics change in the slab only.** -/
theorem longer_eq_one_of_notMem {x : ℝ × Y}
    (hx : x ∉ J.middle.map '' (Icc (Z.lower + 3) (Z.upper + 3) ×ˢ univ)) :
    (J.neck.longer Z a).toFun x = 1 := by
  refine J.neck.longer_eq_one Z ha fun h => hx ?_
  have h1 : x ∈ J.neck.left.target :=
    J.neck.isNeckHalf_left.target_eq ▸ (by linarith [h.2, Z.le] : J.neck.time x < J.radius)
  have h2 := J.neck.left.map_target h1
  have h3 := J.neck.isNeckHalf_left.apply_eq _ (J.neck.isNeckHalf_left.source_eq ▸ h2)
  rw [J.neck.left.right_inv h1] at h3
  obtain ⟨k, hk⟩ : ∃ k : Unit, J.neck.left.symm x ∈ (V.ends.map (.inr k)).target := by
    by_contra h4
    have h5 := J.isNeckOf.isEndTime_left.eq_neg_one (J.neck.left.symm x)
      fun h5 => h4 (mem_iUnion.1 h5)
    linarith [h.1, Z.nonneg]
  obtain ⟨⟨t, y⟩, hp, h4⟩ : ∃ p ∈ (V.ends.map (.inr k)).source,
      V.ends.map (.inr k) p = J.neck.left.symm x :=
    ⟨_, (V.ends.map (.inr k)).map_target hk, (V.ends.map (.inr k)).right_inv hk⟩
  have h5 : V.timeAfter (J.neck.left.symm x) = lateTime (t - 1) := by
    rw [← h4]
    exact (J.isNeckOf.isEndTime_left.apply_map k (t, y) hp).trans
      (congrArg lateTime (congrArg (· - 1) (one_mul t)))
  have h6 : 2 < t - 1 := lateTime_pos_iff.1 (by linarith [h.1, Z.nonneg])
  rw [lateTime_of_ge h6.le] at h5
  refine ⟨(t, y), ⟨⟨by linarith [h.1], by linarith [h.2]⟩, mem_univ y⟩, ?_⟩
  exact (J.middle_eq_left ⟨by linarith, by linarith [h.2, Z.le]⟩ y).trans
    ((congrArg J.neck.left h4).trans (J.neck.left.right_inv h1))

/-- **The equation with the longer neck** is the given one with another metric. -/
theorem relates_fromLonger [T2Space Y] {c : D'.Slice → Fin 3 → ℝ}
    (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0)) {b : ℝ}
    (hb : 2 * J.radius + 2 - b ≤ Z.lower) :
    (J.fromLonger Z ha).Relates ((J.longer Z ha).equation hc ((J.longer Z ha).weight (b + a) 1))
      ⟨J.neck.longer Z a, (J.equation hc (J.weight b 1)).term⟩ where
  metric_eq_one := rfl
  metric_eq := rfl
  term_eq {u} x hu := by
    refine Eq.trans ?_ (SpincBundle.Transport.value_ofIdentification _ _ _ _ _ x _).symm
    rw [show (J.fromLonger Z ha).carry u = stretchPair (J.neck.longer Z a) u from
      SpincBundle.Transport.carry_ofIdentification _ _ _ _ _ u]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· + J.line.base x) ?_) ?_) ?_
    · have h1 (k : Unit ⊕ Unit) : ((J.longer Z ha).line.ends.endTerm k).term
          ((J.longer Z ha).line.ends.endTerm k).weight (stretchPair (J.neck.longer Z a) u) =
            (J.line.ends.endTerm k).term (J.line.ends.endTerm k).weight u := by
        funext x
        refine term_eq (s := id) (fun t y h => ⟨h, rfl⟩) Subset.rfl (fun _ _ _ => rfl)
          fun t y h _ => congrArg _ (SliceDatum.slices_congr fun y' => stretchPair_of_eq_one u ?_)
        have h2 : (t, y') ∈ (J.line.ends.map k).source :=
          (J.line.ends.mem_source_map k (t, y')).2 ((J.line.ends.mem_source_map k (t, y)).1 h)
        have h3 : 0 < J.line.cylinders.time (J.line.ends.map k (t, y')) := by
          have h4 := (J.line.ends.isEndSystem.apply_map k _ h2).symm
          have h5 := ((J.line.ends.mem_source_map k _).1 h2).trans_eq h4
          linarith [show J.line.cylinders.time (J.line.ends.map k (t, y')) - 20 > 0 from h5]
        exact J.longer_eq_one Z ha _ fun h6 => h3.not_ge h6
      exact congrFun (Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => h1 k) x
    · refine term_eq (J.middle_longer Z ha) (J.target_middle_longer Z ha)
        (fun t _ _ => J.weight_longer_one Z ha hb t) fun t y h h0 =>
          congrArg _ (SliceDatum.slices_congr fun y' => ?_)
      have h1 := J.mem_source_middle.1 h
      have h2 : (t, y') ∈ J.middle.map.source := J.mem_source_middle.2 h1
      refine (congrArg (stretchPair _ u) (J.middle_longer Z ha t y' h2).2).trans
        (stretchPair_of_eq_one u (J.longer_middle Z ha h1.1 ?_ y'))
      by_contra! h3
      refine h0 ?_
      simp [weight, smoothTransition.zero_of_nonpos (x := 2 * J.radius + 5 - b - t) (by linarith)]
    · exact term_eq (n := (J.middle.perturb hc).datum) (J.middle_longer Z ha)
        (J.target_middle_longer Z ha) (fun t _ _ => congrArg₂ (· - ·) (J.weight_longer Z ha t)
          (J.weight_longer_one Z ha hb t)) fun t y h h0 => rfl

/-- **Forms on both lines** do not depend on the length of the neck. -/
theorem forms_longer [T2Space Y] {B B' : Set (ℝ × Y → PairSpace)}
    (hB : ∀ ζ ∈ B, tsupport ζ ⊆ V.core) (hB' : ∀ ζ ∈ B', tsupport ζ ⊆ V'.core) :
    (J.longer Z ha).forms B B' = J.forms B B' := by
  ext η
  refine and_congr (SpincBundle.isForm_stretch_iff (J.line.cylinders.isEndSystem.isCompact_le 0)
    (J.longer_eq_one Z ha)) (and_congr
      (exists_congr fun ζ => and_congr_right fun hζ => longerHalf_iff fun x hx => ?_)
      (exists_congr fun ζ => and_congr_right fun hζ => longerHalf_iff (X := J.neck.swap)
        fun x hx => ?_))
  · exact image_eq_zero_of_notMem_tsupport fun h =>
      (timeAfter_nonpos V (by linarith [(hB ζ hζ h).1.2])).not_gt hx
  · exact image_eq_zero_of_notMem_tsupport fun h =>
      (timeBefore_nonpos V' (by linarith [(hB' ζ hζ h).1.1])).not_gt hx

/-- **Longer necks are other metrics.**  The perturbation of the neck ends before the slab in which
the metrics change. -/
theorem exists_longer {c : D'.Slice → Fin 3 → ℝ}
    (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0)) {B B' : Set (ℝ × Y → PairSpace)}
    (hr : 10 ≤ J.radius) (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') : ∃ G : ℝ → J.line.frame.Stretch,
      MetricFrame.IsSmoothFamily G ∧ (∀ u x, ((G u).toFun x).PosDef) ∧ G 0 = 1 ∧
      (∀ u, ∀ x ∉ J.middle.map '' (Icc (2 * J.radius - 15) (2 * J.radius - 5) ×ˢ univ),
        (G u).toFun x = 1) ∧
      ∀ u, ∃ (J' : V.Joint V') (F : J'.line.bundle.Transport J.line.bundle) (θ : _),
        J'.radius = J.radius + u ^ 2 / 2 ∧ F.IsFlat J'.line.ends J.line.ends θ ∧ F.rotation = 1 ∧
        F.Relates (J'.equation hc (J'.weight (41 + u ^ 2) 1))
          ⟨G u, (J.equation hc (J.weight 41 1)).term⟩ ∧
        (∀ η ∈ J'.forms B B', ∃ ζ ∈ J.forms B B', ∀ x, η x = F.value x (ζ (F.map x))) ∧
        ∀ ζ ∈ J.forms B B', (fun x => F.value x (ζ (F.map x))) ∈ J'.forms B B' := by
  have := f.toHomeomorph.t2Space
  let Z : Slab J.radius :=
    { lower := 2 * J.radius - 18
      upper := 2 * J.radius - 8
      nonneg := by linarith
      lt := by linarith
      le := by linarith }
  refine ⟨fun u => J.neck.longer Z (u ^ 2), (J.neck.isSmoothFamily_longer Z).comp (by fun_prop),
    fun u => MetricFrame.IsNeckTime.posDef_slowed _ _ _, ?_, fun u x hx =>
      J.longer_eq_one_of_notMem Z (sq_nonneg u) ?_, fun u => ?_⟩
  · exact (congrArg (J.neck.longer Z) (zero_pow two_ne_zero)).trans (J.neck.longer_zero Z)
  · rwa [show Icc (Z.lower + 3) (Z.upper + 3) = Icc (2 * J.radius - 15) (2 * J.radius - 5) from
      congrArg₂ Icc (show 2 * J.radius - 18 + 3 = _ by ring)
        (show 2 * J.radius - 8 + 3 = _ by ring)]
  · have h1 (x : ℝ × Y) (w : PairSpace) : (J.fromLonger Z (sq_nonneg u)).value x w = w :=
      SpincBundle.Transport.value_ofIdentification _ _ _ _ _ x w
    have h2 := J.forms_longer Z (sq_nonneg u) (fun ζ hζ => hB.tsupport_subset hζ)
      fun ζ hζ => hB'.tsupport_subset hζ
    refine ⟨J.longer Z (sq_nonneg u), J.fromLonger Z (sq_nonneg u), _, rfl,
      J.isFlat_fromLonger Z (sq_nonneg u), rfl, J.relates_fromLonger Z (sq_nonneg u) hc ?_,
      fun η hη => ⟨η, h2 ▸ hη, fun x => (h1 x _).symm⟩, fun ζ hζ => ?_⟩
    · show 2 * J.radius + 2 - 41 ≤ 2 * J.radius - 18
      linarith
    · rw [h2]
      exact (funext fun x => h1 x (ζ x)).symm ▸ hζ

end FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint
