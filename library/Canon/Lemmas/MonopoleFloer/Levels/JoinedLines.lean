/-
Moving cylinders which are joined in a long neck.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateNeck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# Joined moving cylinders

A path of data leads along one function of the time from a first moment to a second one, and along
another function from there to a third one.  If these functions follow each other after a pause, the
moving cylinder has a long neck, whose halves are the moving cylinders of both functions.

## Main definitions

* `FurtherProofs.MonopoleKnot.TimeLine.join`: one function after the other.
* `FurtherProofs.MonopoleKnot.DataPath.lineNeck`: the neck.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isIdentification_lineSpinors_of_isIdentification`: moving
  cylinders with the same metric have the same spin-c structure.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isNeckOf`: joined lines are long necks.
-/

open Filter Manifold MonopoleFloer Set
open FurtherProofs.PropertyP (lateTime lateTime_of_nonpos)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace TimeLine

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s s' s'' : V} (L : TimeLine s s')
  (L' : TimeLine s' s'') {r : ℝ} (hr : 0 < r)

/-- The function `L`, a pause, and the function `L'`. -/
@[simps toFun bound]
def join : TimeLine s s'' where
  toFun τ := L.toFun (τ + (L'.bound + r + 3)) + L'.toFun (τ - (L.bound + r + 3)) - s'
  contDiff := ((L.contDiff.comp (contDiff_id.add contDiff_const)).add
    (L'.contDiff.comp (contDiff_id.sub contDiff_const))).sub contDiff_const
  bound := L.bound + L'.bound + r + 3
  one_le_bound := by linarith [L.one_le_bound, L'.one_le_bound]
  eq_left τ hτ := by
    rw [L.eq_left _ (by linarith), L'.eq_left _ (by linarith [L.one_le_bound])]
    exact add_sub_cancel_right s s'
  eq_right τ hτ := by
    rw [L.eq_right _ (by linarith [L'.one_le_bound]), L'.eq_right _ (by linarith)]
    exact add_sub_cancel_left s' s''

variable {L L'}

/-- Before the end of the pause the joined function is the first one. -/
theorem join_apply_left {τ : ℝ} (h : τ < L.bound + 2 * r + 6) :
    (L.join L' hr).toFun (τ - (L'.bound + r + 3)) = L.toFun τ := by
  rw [join_toFun, L'.eq_left _ (by linarith), sub_add_cancel, add_sub_cancel_right]

/-- After the beginning of the pause it is the second one. -/
theorem join_apply_right {τ : ℝ} (h : -τ < L'.bound + 2 * r + 6) :
    (L.join L' hr).toFun (τ + (L.bound + r + 3)) = L'.toFun τ := by
  rw [join_toFun, L.eq_right _ (by linarith), add_sub_cancel_right, add_sub_cancel_left]

/-- Joined functions move slowly if both do. -/
theorem IsSlow.join {t : V} {ρ : ℝ} {m m' : ℕ} (h : L.IsSlow t ρ m) (h' : L'.IsSlow t ρ m') :
    (L.join L' hr).IsSlow t ρ (m + m') where
  norm_sub_le τ := by
    rcases le_total τ (L.bound - L'.bound) with hτ | hτ
    · rw [← add_sub_cancel_right τ (L'.bound + r + 3), join_apply_left hr (by linarith)]
      exact h.norm_sub_le _
    · rw [← sub_add_cancel τ (L.bound + r + 3), join_apply_right hr (by linarith)]
      exact h'.norm_sub_le _
  norm_deriv_le τ := by
    rcases le_total τ (L.bound - L'.bound) with hτ | hτ
    · have h1 : (L.join L' hr).toFun =ᶠ[𝓝 τ] fun x => L.toFun (x + (L'.bound + r + 3)) := by
        filter_upwards [eventually_lt_nhds (hτ.trans_lt (lt_add_one _))] with x hx
        rw [← join_apply_left (L := L) hr (by linarith), add_sub_cancel_right]
      rw [h1.deriv_eq, deriv_comp_add_const]
      exact h.norm_deriv_le _
    · have h1 : (L.join L' hr).toFun =ᶠ[𝓝 τ] fun x => L'.toFun (x - (L.bound + r + 3)) := by
        filter_upwards [eventually_gt_nhds ((sub_one_lt _).trans_le hτ)] with x hx
        rw [← join_apply_right (L := L) hr (by linarith), sub_add_cancel]
      rw [h1.deriv_eq, deriv_comp_sub_const]
      exact h'.norm_deriv_le _
  exists_eq := by
    obtain ⟨c, hc⟩ := h.exists_eq
    obtain ⟨c', hc'⟩ := h'.exists_eq
    refine ⟨Fin.append (fun i => c i - (L'.bound + r + 3)) fun i => c' i + (L.bound + r + 3),
      fun a b hab τ hτ => ?_⟩
    have h1 := hc (a + (L'.bound + r + 3)) (b + (L'.bound + r + 3)) (fun i => by
      have h2 := hab (Fin.castAdd m' i)
      rw [Fin.append_left] at h2
      exact h2.imp (fun h => by linarith) fun h => by linarith) (τ + (L'.bound + r + 3))
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h2 := hc' (a - (L.bound + r + 3)) (b - (L.bound + r + 3)) (fun i => by
      have h2 := hab (Fin.natAdd m i)
      rw [Fin.append_right] at h2
      exact h2.imp (fun h => by linarith) fun h => by linarith) (τ - (L.bound + r + 3))
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [join_toFun, join_toFun, h1, h2]

end TimeLine

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Frames

variable {P Q : DataPath Y}

/-- Moving cylinders with the same metric have the same spin-c structure. -/
theorem isIdentification_lineSpinors_of_isIdentification (hPQ : P.direction = Q.direction)
    {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)}
    (hj : ((P.datum 0).metric.cylinder.stretch P.stretch).IsIdentification
      ((Q.datum 0).metric.cylinder.stretch Q.stretch) j) (hj' : ∀ p ∈ j.source, (j p).2 = p.2) :
    P.lineSpinors.plus.IsIdentification Q.lineSpinors.plus j ∧
      P.lineSpinors.minus.IsIdentification Q.lineSpinors.minus j :=
  isIdentification_stretch_of_isIdentification _ _ _ _ _ _
    (funext fun y => (direction_datum 0 y).trans (hPQ ▸ (direction_datum 0 y).symm)) hj hj'

/-- Moving cylinders have the same metric where their frames agree up to a time. -/
theorem isIdentification_translate {c : ℝ} {O : Set (ℝ × Y)} (hO : IsOpen O)
    (h : ∀ p ∈ O, P.frame p.1 = Q.frame (p.1 + c)) :
    ((P.datum 0).metric.cylinder.stretch P.stretch).IsIdentification
      ((Q.datum 0).metric.cylinder.stretch Q.stretch) ((translate Y c).restrOpen O hO) where
  contMDiffOn := ((P.datum 0).metric.isIdentification_translate c).contMDiffOn.mono
    inter_subset_left
  contMDiffOn_symm := ((P.datum 0).metric.isIdentification_translate c).contMDiffOn_symm.mono
    inter_subset_left
  mfderiv_frame i p hp := by
    have h1 := ((P.datum p.1).metric.isIdentification_translate c).mfderiv_frame i p (mem_univ p)
    refine (congrArg (mfderiv _ _ (translate Y c) p) (P.frame_stretchAt 0 i p)).trans (h1.trans ?_)
    exact (congrArg (fun e => cylinderFrame e i (p.1 + c, p.2)) (h p hp.2)).trans
      (Q.frame_stretchAt 0 i (p.1 + c, p.2)).symm

variable (P) in
/-- The time on a moving cylinder. -/
theorem isNeckTime_line {ε : ℝ} (hε : ε * ε = 1) :
    ((P.datum 0).metric.cylinder.stretch P.stretch).IsNeckTime fun p => ε * p.1 where
  contMDiff := contMDiff_const.mul contMDiff_fst
  sum_sq_frameDeriv_le p := by
    refine (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_).trans_le
      (((P.datum p.1).metric.isNeckTime_cylinder hε).sum_sq_frameDeriv_le p)
    exact congrArg (mfderiv _ _ _ p) (P.frame_stretchAt 0 i p)

end Frames

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {s s' s'' : V}

/-- The moving cylinder of two functions with a pause between them has a long neck. -/
def lineNeck (L : TimeLine s s') (L' : TimeLine s' s'') {r : ℝ} (hr : 0 < r) :
    LongNeck (P.lineFrame L) (fun p => lateTime (2 + (1 * p.1 - (L.bound + 3)))) (P.lineFrame L')
      (fun p => lateTime (2 + (-1 * p.1 - (L'.bound + 3)))) (P.lineFrame (L.join L' hr)) r :=
  let X : LongNeck (P.lineFrame L) (fun p => 1 * p.1 - (L.bound + 3)) (P.lineFrame L')
      (fun p => -1 * p.1 - (L'.bound + 3)) (P.lineFrame (L.join L' hr)) r :=
    { left := (translate Y (-(L'.bound + r + 3))).restrOpen {p | 1 * p.1 - (L.bound + 3) < 2 * r}
        (isOpen_lt (by fun_prop) continuous_const)
      right := (translate Y (L.bound + r + 3)).restrOpen {p | -1 * p.1 - (L'.bound + 3) < 2 * r}
        (isOpen_lt (by fun_prop) continuous_const)
      time := fun p => 1 * p.1 - (L.bound - L'.bound)
      pos := hr
      isNeckTime := (isNeckTime_line _ (by norm_num)).sub_const _
      isNeckTime_left := (isNeckTime_line _ (by norm_num)).sub_const _
      isNeckTime_right := (isNeckTime_line _ (by norm_num)).sub_const _
      isNeckHalf_left :=
        { toIsIdentification := isIdentification_translate _ fun p hp =>
            congrArg P.frame (TimeLine.join_apply_left hr (by
              have h : 1 * p.1 - (L.bound + 3) < 2 * r := hp
              linarith)).symm
          source_eq := univ_inter _
          target_eq := ext fun y => (and_iff_right (mem_univ y)).trans (by
            show 1 * (y.1 + - -(L'.bound + r + 3)) - (L.bound + 3) < 2 * r ↔
              1 * y.1 - (L.bound - L'.bound) < r
            constructor <;> intro h <;> linarith)
          apply_eq := fun x _ => by
            show 1 * (x.1 + -(L'.bound + r + 3)) - (L.bound - L'.bound) = _
            ring }
      isNeckHalf_right :=
        { toIsIdentification := isIdentification_translate _ fun p hp =>
            congrArg P.frame (TimeLine.join_apply_right hr (by
              have h : -1 * p.1 - (L'.bound + 3) < 2 * r := hp
              linarith)).symm
          source_eq := univ_inter _
          target_eq := ext fun y => (and_iff_right (mem_univ y)).trans (by
            show -1 * (y.1 + -(L.bound + r + 3)) - (L'.bound + 3) < 2 * r ↔
              -(1 * y.1 - (L.bound - L'.bound)) < r
            constructor <;> intro h <;> linarith)
          apply_eq := fun x _ => by
            show -(1 * (x.1 + (L.bound + r + 3)) - (L.bound - L'.bound)) = _
            ring } }
  X.late.swap.late.swap

variable {q q' q'' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
  {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
  {hq'' : IsTame (P.datum s'').isLocalFrameOn (P.datum s'').field q''}
  (h : ((P.datum s).perturb hq).IsRegular) (d : ((P.datum s).perturb hq).OrientationData)
  (h' : ((P.datum s').perturb hq').IsRegular) (d' : ((P.datum s').perturb hq').OrientationData)
  (h'' : ((P.datum s'').perturb hq'').IsRegular)
  (d'' : ((P.datum s'').perturb hq'').OrientationData) (L : TimeLine s s') (L' : TimeLine s' s'')
  {r : ℝ} (hr : 0 < r)

/-- The time on the neck is that on the ends of the parts. -/
private theorem isEndTime_lineNeck :
    IsEndTime (fun k => ((P.ends L h d h' d').swap.toEnd (.inl k)).toMetricEnd)
      (fun p => lateTime (2 + (1 * p.1 - (L.bound + 3)))) ∧
    IsEndTime (fun k => ((P.ends L' h' d' h'' d'').toEnd (.inl k)).toMetricEnd)
      fun p => lateTime (2 + (-1 * p.1 - (L'.bound + 3))) := by
  constructor
  · refine ⟨((isNeckTime_line _ (by norm_num)).sub_const _).late 2,
      fun _ p _ => congrArg lateTime ?_, fun p hp => lateTime_of_nonpos (le_of_not_gt fun h =>
        hp (mem_iUnion.2 ⟨(), trivial, ?_⟩))⟩
    · show 2 + (1 * (p.1 + 1 * L.bound) - (L.bound + 3)) = 1 * p.1 - 1
      ring
    · show 0 < 1 * (p.1 + -(1 * L.bound))
      linarith
  · refine ⟨((isNeckTime_line _ (by norm_num)).sub_const _).late 2,
      fun _ p _ => congrArg lateTime ?_, fun p hp => lateTime_of_nonpos (le_of_not_gt fun h =>
        hp (mem_iUnion.2 ⟨(), trivial, ?_⟩))⟩
    · show 2 + (-1 * (p.1 + -1 * L'.bound) - (L'.bound + 3)) = -1 * p.1 - 1
      ring
    · show 0 < -1 * (p.1 + -(-1 * L'.bound))
      linarith

/-- The neck joins the ends of the parts. -/
theorem isNeckOf_lineNeck : IsNeckOf (P.lineNeck L L' hr) (P.line (L.join L' hr))
    (P.ends L h d h' d').swap (P.ends L' h' d' h'' d'') := by
  have h1 := isIdentification_lineSpinors_of_isIdentification (P := P.comp L.contDiff)
    (Q := P.comp (L.join L' hr).contDiff) rfl
    (P.lineNeck L L' hr).isNeckHalf_left.toIsIdentification fun _ _ => rfl
  have h2 := isIdentification_lineSpinors_of_isIdentification (P := P.comp L'.contDiff)
    (Q := P.comp (L.join L' hr).contDiff) rfl
    (P.lineNeck L L' hr).isNeckHalf_right.toIsIdentification fun _ _ => rfl
  obtain ⟨h3, h4⟩ := P.isEndTime_lineNeck h d h' d' h'' d'' L L'
  refine ⟨h1.1, h1.2, h2.1, h2.2, h3, h4, fun _ => rfl, fun _ t y _ => Prod.ext ?_ rfl⟩
  show 1 * t + 1 * L.bound + -(L'.bound + r + 3) =
    1 * (t - (2 * r + 6)) + -1 * L'.bound + (L.bound + r + 3)
  ring

/-- The other ends are those of the whole cylinder. -/
theorem hasOuterEnds_lineNeck : HasOuterEnds (P.lineNeck L L' hr) (P.ends L h d h' d').swap
    (P.ends L' h' d' h'' d'') (P.ends (L.join L' hr) h d h'' d'') := by
  refine ⟨fun _ p _ => Prod.ext ?_ rfl, fun _ p _ => Prod.ext ?_ rfl⟩
  · show p.1 + -1 * (L.bound + L'.bound + r + 3) = p.1 + -1 * L.bound + -(L'.bound + r + 3)
    ring
  · show p.1 + 1 * (L.bound + L'.bound + r + 3) = p.1 + 1 * L'.bound + (L.bound + r + 3)
    ring

/-- **Joined lines** are long necks. -/
theorem exists_isNeckOf (L' : TimeLine s s') (L'' : TimeLine s' s'') :
    ∃ (u u' : ℝ × Y → ℝ) (L : ℕ → TimeLine s s'') (c c' : ℕ → ℝ)
      (X : ∀ n : ℕ, LongNeck (P.lineFrame L') u (P.lineFrame L'') u' (P.lineFrame (L n)) (n + 1)),
      (∀ n, ∀ z ∈ (X n).left.source, (X n).left z = (z.1 - c n, z.2) ∧
        (L n).toFun (z.1 - c n) = L'.toFun z.1) ∧
      (∀ n, ∀ z ∈ (X n).right.source, (X n).right z = (z.1 + c' n, z.2) ∧
        (L n).toFun (z.1 + c' n) = L''.toFun z.1) ∧
      (∀ {t ρ m m'}, L'.IsSlow t ρ m → L''.IsSlow t ρ m' → ∀ n, (L n).IsSlow t ρ (m + m')) ∧
      ∀ {q q' q''} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
        {hq'' : IsTame (P.datum s'').isLocalFrameOn (P.datum s'').field q''} hr d hr' d' hr'' d'',
        let V' := P.ends (hq := hq) (hq' := hq') L' hr d hr' d'
        let V'' := P.ends (hq := hq') (hq' := hq'') L'' hr' d' hr'' d''
        V''.ExtendsGauge ∧ ∀ n, IsNeckOf (X n) (P.line (L n)) V'.swap V'' ∧
          HasOuterEnds (X n) V'.swap V'' (P.ends (L n) hr d hr'' d'') := by
  have h0 (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  refine ⟨_, _, fun n => L'.join L'' (h0 n), fun n => L''.bound + (n + 1) + 3,
    fun n => L'.bound + (n + 1) + 3, fun n => P.lineNeck L' L'' (h0 n), fun n z hz => ?_,
    fun n z hz => ?_, fun h h' n => h.join (h0 n) h', ?_⟩
  · have h1 : 1 * z.1 - (L'.bound + 3) < 2 * (n + 1) := hz.2
    exact ⟨Prod.ext (sub_eq_add_neg _ _).symm rfl, TimeLine.join_apply_left (h0 n) (by linarith)⟩
  · have h1 : -1 * z.1 - (L''.bound + 3) < 2 * (n + 1) := hz.2
    exact ⟨rfl, TimeLine.join_apply_right (h0 n) (by linarith)⟩
  intro q q' q'' hq hq' hq'' hr d hr' d' hr'' d''
  refine ⟨fun h hh => ⟨fun p => h () p.2, 0, ?_, fun p => ?_, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩, fun n => ⟨?_, ?_⟩⟩
  · exact (hh ()).1.comp contMDiff_snd
  · exact (hh ()).2 p.2
  · exact P.isNeckOf_lineNeck hr d hr' d' hr'' d'' L' L'' (h0 n)
  · exact P.hasOuterEnds_lineNeck hr d hr' d' hr'' d'' L' L'' (h0 n)

end DataPath

end FurtherProofs.MonopoleKnot
