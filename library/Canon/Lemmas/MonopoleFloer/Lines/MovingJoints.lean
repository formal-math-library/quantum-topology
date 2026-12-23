/-
Joined moving cylinders over a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.JoinedLines
import Canon.Lemmas.MonopoleFloer.Lines.LineRates
import Canon.Lemmas.MonopoleFloer.Lines.Moving

/-!
# Joined moving cylinders as lines

The moving cylinders of two functions, one after the other, are joined in the moving cylinder of one
function.  On the neck nothing moves.  If the perturbation there is left out, the one-form of the
path acts in its place.

## Main definitions

* `FurtherProofs.MonopoleKnot.TimeLine.joint`: the function.
* `FurtherProofs.MonopoleKnot.DataPath.joint P L L' hr`: the joined lines.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.hasBase_toLine`: the one-forms on a moving cylinder.
* `FurtherProofs.MonopoleKnot.DataPath.equation_joint`: joined lines without a perturbation on the
  neck are moving cylinders.
-/

open MonopoleFloer Set Manifold
open Real (smoothTransition)
open FurtherProofs.PropertyP (lateTime lateTime_of_nonpos)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' s'' : V}

namespace TimeLine

/-- The same function, with a later bound. -/
def late (L : TimeLine s s') : TimeLine s s' where
  toFun := L.toFun
  contDiff := L.contDiff
  bound := L.bound + 20
  one_le_bound := by linarith [L.one_le_bound]
  eq_left τ hτ := L.eq_left τ (by linarith)
  eq_right τ hτ := L.eq_right τ (by linarith)

variable (L : TimeLine s s') (L' : TimeLine s' s'') {r : ℝ} (hr : 0 < r)

/-- The function `L`, a long pause, and the function `L'`. -/
def joint : TimeLine s s'' where
  toFun := (L.late.join L'.late hr).toFun
  contDiff := (L.late.join L'.late hr).contDiff
  bound := L.bound + L'.bound + r + 23
  one_le_bound := by linarith [L.one_le_bound, L'.one_le_bound]
  eq_left τ hτ := by
    show L.toFun (τ + (L'.bound + 20 + r + 3)) + L'.toFun (τ - (L.bound + 20 + r + 3)) - s' = s
    rw [L.eq_left _ (by linarith), L'.eq_left _ (by linarith [L.one_le_bound]),
      add_sub_cancel_right]
  eq_right τ hτ := by
    show L.toFun (τ + (L'.bound + 20 + r + 3)) + L'.toFun (τ - (L.bound + 20 + r + 3)) - s' = s''
    rw [L.eq_right _ (by linarith [L'.one_le_bound]), L'.eq_right _ (by linarith),
      add_sub_cancel_left]

/-- The value during the pause. -/
theorem joint_apply {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 6)) :
    (L.joint L' hr).toFun (t + (L.bound - L'.bound - r - 3)) = s' := by
  show L.toFun (_ + (L'.bound + 20 + r + 3)) + L'.toFun (_ - (L.bound + 20 + r + 3)) - s' = s'
  rw [L.eq_right _ (by linarith [ht.1]), L'.eq_left _ (by linarith [ht.2]), add_sub_cancel_right]

variable {L L'} in
/-- It moves slowly if both functions do. -/
theorem IsSlow.joint {t : V} {ρ : ℝ} {m m' : ℕ} (h : L.IsSlow t ρ m) (h' : L'.IsSlow t ρ m') :
    (L.joint L' hr).IsSlow t ρ (m + m') :=
  have h1 := IsSlow.join (L := L.late) (L' := L'.late) hr
    ⟨h.norm_sub_le, h.norm_deriv_le, h.exists_eq⟩ ⟨h'.norm_sub_le, h'.norm_deriv_le, h'.exists_eq⟩
  ⟨h1.norm_sub_le, h1.norm_deriv_le, h1.exists_eq⟩

/-- The weight of the one-forms on joined moving cylinders. -/
def jointWeight (r τ : ℝ) : ℝ :=
  L.baseWeight (τ + (L'.bound + r + 23)) + L'.baseWeight (τ - (L.bound + r + 23))

private theorem jointWeight_eq_zero {τ : ℝ} (h : (L.joint L' hr).bound + 22 ≤ |τ|) :
    L.jointWeight L' r τ = 0 := by
  have h0 := L.one_le_bound
  have h1 := L'.one_le_bound
  change L.bound + L'.bound + r + 23 + 22 ≤ |τ| at h
  unfold jointWeight
  rcases abs_cases τ with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [L.baseWeight_eq_zero ((by linarith : L.bound + 22 ≤ _).trans (le_abs_self _)),
      L'.baseWeight_eq_zero ((by linarith : L'.bound + 22 ≤ _).trans (le_abs_self _)), add_zero]
  · rw [L.baseWeight_eq_zero ((by linarith : L.bound + 22 ≤ _).trans (neg_le_abs _)),
      L'.baseWeight_eq_zero ((by linarith : L'.bound + 22 ≤ _).trans (neg_le_abs _)), add_zero]

/-- On the neck these one-forms and those which stand there in the place of a perturbation are all
the one-forms of the moving cylinder. -/
private theorem jointWeight_add (t : ℝ) : L.jointWeight L' r (t + (L.bound - L'.bound - r - 3)) +
    smoothTransition (t - 1) * smoothTransition (2 * r + 5 - t) =
      (L.joint L' hr).baseWeight (t + (L.bound - L'.bound - r - 3)) := by
  have h1 : (1 - smoothTransition (t - 1)) * (1 - smoothTransition (2 * r + 5 - t)) = 0 := by
    rcases le_total t 2 with h | h
    · rw [smoothTransition.one_of_one_le (x := 2 * r + 5 - t) (by linarith), sub_self, mul_zero]
    · rw [smoothTransition.one_of_one_le (x := t - 1) (by linarith), sub_self, zero_mul]
  unfold jointWeight baseWeight
  rw [show (L.joint L' hr).bound = L.bound + L'.bound + r + 23 from rfl]
  ring_nf at h1 ⊢
  linarith

end TimeLine

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y V)
  (L : TimeLine s s') (L' : TimeLine s' s'') {r : ℝ} (hr : 0 < r)

/-- **The one-forms on a moving cylinder.** -/
theorem hasBase_toLine : (P.toLine L).HasBase (P.form s) (P.form s') where
  base_inl {t} ht y := by
    have h0 := L.one_le_bound
    refine (congrArg (P.toLine L).base ((P.toLine L).map_inl t y ht)).trans
      ((P.pathEquiv_form L (L.eq_left _ (show -L.bound + t < _ by linarith)) t).trans
        (congrArg (· • _) ?_))
    show 1 - smoothTransition (-(-L.bound + t) - L.bound - 21) -
      smoothTransition (-L.bound + t - L.bound - 21) = _
    rw [smoothTransition.zero_of_nonpos (x := -L.bound + t - L.bound - 21) (by linarith), sub_zero]
    exact congrArg (1 - smoothTransition ·) (by ring)
  base_inr {t} ht y := by
    have h0 := L.one_le_bound
    refine (congrArg (P.toLine L).base ((P.toLine L).map_inr t y ht)).trans
      ((P.pathEquiv_form L (L.eq_right _ (show _ < L.bound + t by linarith)) t).trans
        (congrArg (· • _) ?_))
    show 1 - smoothTransition (-(L.bound + t) - L.bound - 21) -
      smoothTransition (L.bound + t - L.bound - 21) = _
    rw [smoothTransition.zero_of_nonpos (x := -(L.bound + t) - L.bound - 21) (by linarith),
      sub_zero]
    exact congrArg (1 - smoothTransition ·) (by ring)

/-- The joined line. -/
private def jointLine : (P.datum s).Line (P.datum s'') (.refl (𝓡 3) Y ∞) (.refl (𝓡 3) Y ∞) :=
  { P.toLine (L.joint L' hr) with
    base := ((P.comp (L.joint L' hr).contDiff).datum 0).pathEquiv
      (0, fun τ => (L.jointWeight L' r τ • P.form ((L.joint L' hr).toFun τ), 0))
    isForm_base := P.isForm_form _ ((L.contDiff_baseWeight.comp (by fun_prop)).add
      (L'.contDiff_baseWeight.comp (by fun_prop))) (.intro (isCompact_Icc
        (a := -((L.joint L' hr).bound + 22)) (b := (L.joint L' hr).bound + 22)) fun τ hτ =>
          L.jointWeight_eq_zero L' hr (not_lt.1 fun h => hτ (abs_le.1 h.le)))
    tsupport_base_subset := by
      show _ ⊆ Icc (-(L.joint L' hr).bound - 22) ((L.joint L' hr).bound + 22) ×ˢ univ
      rw [show -(L.joint L' hr).bound - 22 = -((L.joint L' hr).bound + 22) by ring]
      exact P.tsupport_form_subset _ fun _ => L.jointWeight_eq_zero L' hr }

/-- The time on the neck. -/
private theorem lateTime_neck : (fun p : ℝ × Y => lateTime (2 + (1 * p.1 - (L.late.bound + 3)))) =
    (P.toLine L).timeAfter ∧ (fun p : ℝ × Y => lateTime (2 + (-1 * p.1 - (L.late.bound + 3)))) =
      (P.toLine L).timeBefore := by
  refine ⟨funext fun p => congrArg lateTime ?_, funext fun p => congrArg lateTime ?_⟩
  · show 2 + (1 * p.1 - (L.bound + 20 + 3)) = p.1 - (L.bound + 20) - 1
    ring
  · show 2 + (-1 * p.1 - (L.bound + 20 + 3)) = -L.bound - 20 - p.1 - 1
    ring

/-- The neck. -/
private def jointNeck : LongNeck (P.toLine L).frame (P.toLine L).timeAfter (P.toLine L').frame
    (P.toLine L').timeBefore (P.jointLine L L' hr).frame r :=
  let X := P.lineNeck L.late L'.late hr
  { left := X.left
    right := X.right
    time := X.time
    pos := hr
    isNeckTime := X.isNeckTime
    isNeckTime_left := (P.lateTime_neck L).1 ▸ X.isNeckTime_left
    isNeckTime_right := (P.lateTime_neck L').2 ▸ X.isNeckTime_right
    isNeckHalf_left := (P.lateTime_neck L).1 ▸ X.isNeckHalf_left
    isNeckHalf_right := (P.lateTime_neck L').2 ▸ X.isNeckHalf_right }

private theorem ends_inl {p : ℝ × Y} : (P.toLine L).ends.map (.inl ()) p =
    (p.1 - (L.bound + 20), p.2) := by
  refine Prod.ext ?_ rfl
  show p.1 + -1 * 20 + -1 * L.bound = p.1 - (L.bound + 20)
  ring

private theorem ends_inr {p : ℝ × Y} : (P.toLine L).ends.map (.inr ()) p =
    (p.1 + (L.bound + 20), p.2) := by
  refine Prod.ext ?_ rfl
  show p.1 + 1 * 20 + 1 * L.bound = p.1 + (L.bound + 20)
  ring

/-- The time on the neck is that on the ends of the parts. -/
private theorem isEndTime_toLine :
    IsEndTime (fun k => ((P.toLine L).ends.swap.toEnd (.inl k)).toMetricEnd)
      (P.toLine L).timeAfter ∧
      IsEndTime (fun k => ((P.toLine L).ends.toEnd (.inl k)).toMetricEnd)
        (P.toLine L).timeBefore := by
  constructor
  · refine ⟨(P.lateTime_neck L).1 ▸ ((isNeckTime_line _ (by norm_num)).sub_const _).late 2,
      fun _ p _ => ?_, fun p hp => lateTime_of_nonpos (le_of_not_gt fun h =>
        hp (mem_iUnion.2 ⟨(), ?_⟩))⟩
    · refine (congrArg (P.toLine L).timeAfter (P.ends_inr L)).trans (congrArg lateTime ?_)
      show p.1 + (L.bound + 20) - (L.bound + 20) - 1 = 1 * p.1 - 1
      ring
    · have h1 := ((P.toLine L).ends.map (.inr ())).map_source
        (((P.toLine L).ends.mem_source_map (.inr ()) (p.1 - (L.bound + 20), p.2)).2 (by
          show 0 < 1 * (p.1 - (L.bound + 20))
          change 0 < p.1 - (L.bound + 20) - 1 at h
          linarith))
      have h2 : (P.toLine L).ends.map (.inr ()) (p.1 - (L.bound + 20), p.2) = p :=
        (P.ends_inr L).trans (Prod.ext (sub_add_cancel _ _) rfl)
      exact h2 ▸ h1
  · refine ⟨(P.lateTime_neck L).2 ▸ ((isNeckTime_line _ (by norm_num)).sub_const _).late 2,
      fun _ p _ => ?_, fun p hp => lateTime_of_nonpos (le_of_not_gt fun h =>
        hp (mem_iUnion.2 ⟨(), ?_⟩))⟩
    · refine (congrArg (P.toLine L).timeBefore (P.ends_inl L)).trans (congrArg lateTime ?_)
      show -L.bound - 20 - (p.1 - (L.bound + 20)) - 1 = -1 * p.1 - 1
      ring
    · have h1 := ((P.toLine L).ends.map (.inl ())).map_source
        (((P.toLine L).ends.mem_source_map (.inl ()) (p.1 + (L.bound + 20), p.2)).2 (by
          show 0 < -1 * (p.1 + (L.bound + 20))
          change 0 < -L.bound - 20 - p.1 - 1 at h
          linarith))
      have h2 : (P.toLine L).ends.map (.inl ()) (p.1 + (L.bound + 20), p.2) = p :=
        (P.ends_inl L).trans (Prod.ext (add_sub_cancel_right _ _) rfl)
      exact h2 ▸ h1

private theorem isNeckOf_joint : IsNeckOf (P.jointNeck L L' hr) (P.jointLine L L' hr).bundle
    (P.toLine L).ends.swap (P.toLine L').ends := by
  have h1 := isIdentification_lineSpinors_of_isIdentification (P := P.comp L.contDiff)
    (Q := P.comp (L.joint L' hr).contDiff) rfl
    (P.jointNeck L L' hr).isNeckHalf_left.toIsIdentification fun _ _ => rfl
  have h2 := isIdentification_lineSpinors_of_isIdentification (P := P.comp L'.contDiff)
    (Q := P.comp (L.joint L' hr).contDiff) rfl
    (P.jointNeck L L' hr).isNeckHalf_right.toIsIdentification fun _ _ => rfl
  refine ⟨h1.1, h1.2, h2.1, h2.2, (P.isEndTime_toLine L).1, (P.isEndTime_toLine L').2,
    fun _ => rfl, fun _ t y _ => ?_⟩
  refine (congrArg (P.jointNeck L L' hr).left (P.ends_inr L)).trans
    (Eq.trans ?_ (congrArg (P.jointNeck L L' hr).right (P.ends_inl L')).symm)
  refine Prod.ext ?_ rfl
  show 1 * t + (L.bound + 20) + -(L'.bound + 20 + r + 3) =
    1 * (t - (2 * r + 6)) - (L'.bound + 20) + (L.bound + 20 + r + 3)
  ring

private theorem hasOuterEnds_joint : HasOuterEnds (P.jointNeck L L' hr) (P.toLine L).ends.swap
    (P.toLine L').ends (P.jointLine L L' hr).ends := by
  refine ⟨fun _ p _ => (P.ends_inl (L.joint L' hr)).trans (Eq.trans ?_
    (congrArg (P.jointNeck L L' hr).left (P.ends_inl L)).symm), fun _ p _ =>
      (P.ends_inr (L.joint L' hr)).trans (Eq.trans ?_
        (congrArg (P.jointNeck L L' hr).right (P.ends_inr L')).symm)⟩ <;> refine Prod.ext ?_ rfl
  · show p.1 - (L.bound + L'.bound + r + 23 + 20) = p.1 - (L.bound + 20) + -(L'.bound + 20 + r + 3)
    ring
  · show p.1 + (L.bound + L'.bound + r + 23 + 20) = p.1 + (L'.bound + 20) + (L.bound + 20 + r + 3)
    ring

/-- The one-forms on the parts. -/
private theorem base_joint {u u' : V} {K : TimeLine u u'} {x : ℝ × Y} {a : ℝ}
    (h : L.jointWeight L' r (x.1 + a) = K.baseWeight x.1)
    (h' : (L.joint L' hr).toFun (x.1 + a) = K.toFun x.1) :
    (P.jointLine L L' hr).base (x.1 + a, x.2) = (P.toLine K).base x := by
  refine (P.pathEquiv_form _ h' 0).trans (Eq.trans ?_ (P.pathEquiv_form K rfl 0).symm)
  exact congrArg (· • _) h

/-- **Joined moving cylinders.** -/
def joint : (P.toLine L).Joint (P.toLine L') where
  line := P.jointLine L L' hr
  radius := r
  neck := P.jointNeck L L' hr
  isNeckOf := P.isNeckOf_joint L L' hr
  hasOuterEnds := P.hasOuterEnds_joint L L' hr
  base_left x hx := by
    have h1 : 1 * x.1 - (L.bound + 20 + 3) < 2 * r := hx.2
    refine P.base_joint L L' hr (x := x) (a := -(L'.bound + 20 + r + 3)) ?_
      (TimeLine.join_apply_left (L := L.late) (L' := L'.late) hr (by
        show x.1 < L.bound + 20 + 2 * r + 6
        linarith))
    unfold TimeLine.jointWeight
    rw [L'.baseWeight_eq_zero ((by linarith : L'.bound + 22 ≤ _).trans (neg_le_abs _)), add_zero]
    exact congrArg L.baseWeight (by ring)
  base_right x hx := by
    have h1 : -1 * x.1 - (L'.bound + 20 + 3) < 2 * r := hx.2
    refine P.base_joint L L' hr (x := x) (a := L.bound + 20 + r + 3) ?_
      (TimeLine.join_apply_right (L := L.late) (L' := L'.late) hr (by
        show -x.1 < L'.bound + 20 + 2 * r + 6
        linarith))
    unfold TimeLine.jointWeight
    rw [L.baseWeight_eq_zero ((by linarith : L.bound + 22 ≤ _).trans (le_abs_self _)), zero_add]
    exact congrArg L'.baseWeight (by ring)

variable (c : (P.datum s).Change) (c' : (P.datum s').Change) (c'' : (P.datum s'').Change)

/-- The neck in the middle. -/
theorem joint_middle {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 6)) (y : Y) :
    ((P.joint L L' hr).change c c' c'').middle.map (t, y) =
      (t + (L.bound - L'.bound - r - 3), y) := by
  have h := (((P.joint L L' hr).change c c' c'').isNeckOf.exists_map ()).choose_spec.2.2.2
  rcases lt_or_ge t (2 * r + 3) with h1 | h1
  · refine (h.1 t y ((one_mul t).symm ▸ ⟨ht.1, h1⟩)).trans
      ((congrArg (P.jointNeck L L' hr).left (P.ends_inr L)).trans (Prod.ext ?_ rfl))
    show t + (L.bound + 20) + -(L'.bound + 20 + r + 3) = _
    ring
  · refine (h.2.1 t y ((one_mul t).symm ▸ ⟨by linarith, ht.2⟩)).trans
      ((congrArg (P.jointNeck L L' hr).right (P.ends_inl L')).trans (Prod.ext ?_ rfl))
    show t + -(1 * (2 * r + 6)) - (L'.bound + 20) + (L.bound + 20 + r + 3) = _
    ring

/-- **Without the perturbation on the neck** joined lines have the equation of a moving
cylinder. -/
theorem equation_joint
    (hc : IsTame c'.datum.isLocalFrameOn c'.datum.field fun _ => (P.form s', 0)) :
    ((P.joint L L' hr).change c c' c'').equation hc 0 =
      ((P.toLine (L.joint L' hr)).change c c'').equation 1 := by
  refine congrArg (Equation.mk _) (funext₂ fun v x => ?_)
  set J := (P.joint L L' hr).change c c' c''
  obtain ⟨t, ht⟩ : ∃ t, t + (L.bound - L'.bound - r - 3) = x.1 := ⟨_, sub_add_cancel _ _⟩
  have h0 : J.weight 0 0 t - 0 = smoothTransition (t - 1) * smoothTransition (2 * r + 5 - t) := by
    simp only [SliceDatum.Line.Joint.weight, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  have h1 := ht ▸ L.jointWeight_add L' hr t
  have h2 : (P.jointLine L L' hr).base x + (J.middle.perturb hc).term
      (fun t => J.weight 0 0 t - 0) v x = (P.toLine (L.joint L' hr)).base x := by
    by_cases h2 : t ∈ Ioo 0 (2 * r + 6)
    · have h3 : J.middle.map (t, x.2) = x :=
        (P.joint_middle L L' hr c c' c'' h2 x.2).trans (Prod.ext ht rfl)
      have h4 := J.middle.term_perturb_map hc (fun t => J.weight 0 0 t - 0) v
        (show (t, x.2) ∈ J.middle.map.source from J.middle.source_map ▸ ⟨h2, trivial⟩)
      have h5 : (L.joint L' hr).toFun x.1 = s' := ht ▸ L.joint_apply L' hr h2
      have h6 : (J.middle.perturb hc).term (fun t => J.weight 0 0 t - 0) v x =
          (smoothTransition (t - 1) * smoothTransition (2 * r + 5 - t)) •
            (P.datum s').pathEquiv (0, fun _ => (P.form s', 0)) (t, x.2) :=
        (congrArg ((J.middle.perturb hc).term (fun t => J.weight 0 0 t - 0) v) h3).symm.trans
          (h4.trans (congrArg (· • _) h0))
      rw [h6]
      refine (congrArg (· + _) (P.pathEquiv_form _ h5 t)).trans ((add_smul _ _ _).symm.trans ?_)
      exact (congrArg (· • _) h1).trans (P.pathEquiv_form _ h5 t).symm
    · have h3 : x ∉ J.middle.map.target := fun h => by
        have h4 := J.middle.map.map_target h
        have h5 := (J.middle.source_map ▸ h4 : _ ∈ Ioo 0 (2 * J.radius + 6) ×ˢ univ).1
        have h6 := (P.joint_middle L L' hr c c' c'' h5 _).symm.trans (J.middle.map.right_inv h)
        exact h2 (add_right_cancel (ht.trans (congrArg Prod.fst h6).symm) ▸ h5)
      have h4 : smoothTransition (t - 1) * smoothTransition (2 * r + 5 - t) = 0 := by
        rcases not_and_or.1 h2 with h | h
        · rw [smoothTransition.zero_of_nonpos (x := t - 1) (by linarith [not_lt.1 h]), zero_mul]
        · rw [smoothTransition.zero_of_nonpos (x := 2 * r + 5 - t) (by linarith [not_lt.1 h]),
            mul_zero]
      rw [h4, add_zero] at h1
      refine (congrArg (_ + ·) (if_neg h3)).trans ((add_zero _).trans ?_)
      exact (P.pathEquiv_form _ rfl t).trans
        ((congrArg (· • _) h1).trans (P.pathEquiv_form _ rfl t).symm)
  have h3 : J.middle.term 0 v x = 0 := (J.middle.term_eq_smul 0 v x).trans (zero_smul ..)
  show (J.line.ends.equation 1).term v x + (P.jointLine L L' hr).base x + J.middle.term 0 v x +
    (J.middle.perturb hc).term (fun t => J.weight 0 0 t - 0) v x =
      (J.line.ends.equation 1).term v x + (P.toLine (L.joint L' hr)).base x
  rw [h3, add_zero, add_assoc, h2]

end DataPath

end FurtherProofs.MonopoleKnot
