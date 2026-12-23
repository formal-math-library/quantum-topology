/-
The curves of the pushed end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndPush.RunCurves

/-!
# The curves of the pushed end ball

A point of the pushed end ball belongs to the curve of the ball at its mark, and the runs keep
this curve. Round each curve of the ball the marks are joined in order: from a lower point straight
to the next, or round the foot of a rising segment, past the rims of quads to the next edge that
is not an exit. So unless all sides of the ball are at exits it has one curve for each curve of the
ball.

## Main definitions

* `PatternedComplex.Pattern.IsEndBall.capRun`: the pushed end ball with the quads unglued.
* `PatternedComplex.Pattern.IsLeadMark`: the first mark of a lower point.

## Main results

* `IsEndBall.markOwner_eq_of_sameCurve`, `IsEndBall.sameCurve_of_markOwner_eq`.
* `IsEndBall.exists_markOwner_eq`: every curve of the ball is one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
  (K : Finset (Fin C.size)) (U : Point P.count → Prop)

/-- The first mark of a lower point: the one below it, or over an end joined to a quad the first
edge along the lake there that is off the band. -/
def IsLeadMark (p : Point P.count) (t : Fin (C.cut P).size) : Prop :=
  (¬ (p.2.1 = 0 ∧ P.IsExitVertical K U p.1) ∧ t = cutEquiv P (.seg (P.flipPoint p).place)) ∨
    (p.2.1 = 0 ∧ P.IsExitVertical K U p.1 ∧ ∃ n,
      (C.cut P).next^[n] (cutEquiv P (.seg ⟨C.rot (C.rot p.1), 0⟩)) = t ∧
        (∀ j, j < n → P.capBand s b K U
          ((C.cut P).next^[j] (cutEquiv P (.seg ⟨C.rot (C.rot p.1), 0⟩)))) ∧
        ¬ P.capBand s b K U t)

variable {P s b K U}

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)

/-- The pushed end ball, with the quads unglued. -/
noncomputable abbrev capRun :
    ((C.cut P).unglue h.isUngluable_frontierRegions).Pattern :=
  runPattern (h.isEdgeBand_capBand hS hcap hs).isRunMarking

include h

/-- The band lies in that of the end lakes. -/
theorem endBand_of_capBand {u : Fin (C.cut P).size} (hu : P.capBand s b K U u) :
    P.endBand s b K u := by
  obtain ⟨c, rfl⟩ := (cutEquiv P).surjective u
  rw [capBand_cutEquiv] at hu
  rw [Pattern.endBand_cutEquiv]
  rcases c with x | q | q
  · have hrim : ∀ d, P.IsExit K U d ∨ P.IsExit K U (C.flip d) → IsEndRim K d := fun d hd => by
      rcases hd with hd | hd
      · exact ⟨d, hd.1, Setoid.refl' _ _⟩
      · exact (isEndRim_flip d).1 ⟨_, hd.1, Setoid.refl' _ _⟩
    rcases hu with ⟨h0, hd | hd⟩ | ⟨hl, hd | hd⟩
    · exact Or.inr (Or.inl ⟨h0, h.isEndVertical_of_exitVertical hd⟩)
    · exact Or.inl (hrim _ hd)
    · exact Or.inr (Or.inr ⟨hl, h.isEndVertical_of_exitVertical hd⟩)
    · exact Or.inl ((isEndRim_flip _).1 (hrim _ hd))
  · exact hu.2
  · exact hu.2

include hS hcap hs

/-- An arc keeps the curve of the ball. -/
theorem markOwner_arc (q : Point (h.capRun hS hcap hs).count) :
    P.markOwner K ((h.capRun hS hcap hs).arc q) = P.markOwner K q := by
  set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  set X := (C.cut P).unglue h.isUngluable_frontierRegions
  have key : ∀ {d : Fin (C.cut P).size} (hd : bandEndHead (C := X) (P.capBand s b K U) d),
      P.markOwner K (H.markArc (headPoint hd)) = P.markOwner K (headPoint (tail :=
        bandEndTail (C := X) (P.capBand s b K U)) hd) := fun {d} hd => by
    erw [H.markArc_headPoint hd]
    show P.cutOwner K (markEnd _) = P.cutOwner K (markEnd _)
    erw [markEnd_tailPoint (H.tail_firstReturn hd), markEnd_headPoint hd]
    set T := returnTime X.next (fun e => ¬ P.capBand s b K U e) ⟨d, H.not_band_of_head hd⟩
    suffices ∀ j ≤ T, P.cutOwner K (((C.cut P).next ^ (j + 1)) d) =
        P.cutOwner K ((C.cut P).flip d) from this T le_rfl
    intro j
    induction j with
    | zero =>
      intro _
      rw [zero_add, pow_one, next_apply, h.isEndLakes.cutOwner_rot hS hcap hs]
    | succ j ih =>
      intro hj
      have hband : P.capBand s b K U (((C.cut P).next ^ (j + 1)) d) :=
        not_not.1 (not_mem_of_le_returnTime (π := X.next) (Nat.succ_pos j) hj)
      rw [pow_succ' _ (j + 1), Perm.mul_apply, next_apply, h.isEndLakes.cutOwner_rot hS hcap hs,
        h.isEndLakes.cutOwner_flip hS hcap hs (h.endBand_of_capBand hband),
        ih (Nat.le_of_succ_le hj)]
  show P.markOwner K (H.markArc q) = _
  rcases eq_tailPoint_or_headPoint q with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have := key (H.head_firstReturn hd)
    rw [← H.markArc_tailPoint hd, H.markArc_involutive] at this
    exact this.symm
  · exact key hd

/-- One curve of the pushed end ball has one curve of the ball. -/
theorem markOwner_eq_of_sameCurve {p q : Point (h.capRun hS hcap hs).count}
    (hpq : circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint p q) :
    P.markOwner K p = P.markOwner K q :=
  circleSetoid_le (r := Setoid.ker (P.markOwner K))
    (fun x => (h.markOwner_arc hS hcap hs x).symm)
    (fun x => (congrArg (P.cutOwner K)
      ((h.isEdgeBand_capBand hS hcap hs).isRunMarking.markEnd_flipPoint x)).symm) hpq

/-- A mark is on the curve of the ball at its lower point. -/
theorem cutOwner_of_isLeadMark {p : Point P.count} {t : Fin (C.cut P).size}
    (ht : P.IsLeadMark s b K U p t) : P.cutOwner K t = some ⟦p⟧ := by
  rcases ht with ⟨-, rfl⟩ | ⟨h0, hv, n, rfl, hb, -⟩
  · rw [cutOwner_seg_place]
    exact congrArg some (Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ p)))
  · have key : ∀ j ≤ n, P.cutOwner K
        ((C.cut P).next^[j] (cutEquiv P (.seg ⟨C.rot (C.rot p.1), 0⟩))) = some ⟦p⟧ := fun j => by
      induction j with
      | zero =>
        intro _
        rw [Function.iterate_zero_apply, cutOwner_seg_zero, h.isEndLakes.endOwner_eq hS hcap hs
          (h.isEndVertical_of_exitVertical hv) (Or.inr (Or.inr rfl)),
          firstCurve_of_pos (h0 ▸ p.2.2 : 0 < P.count p.1)]
        exact congrArg some (congrArg _ (Point.ext_val rfl h0.symm))
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', next_apply, h.isEndLakes.cutOwner_rot hS hcap hs,
          h.isEndLakes.cutOwner_flip hS hcap hs (h.endBand_of_capBand (hb j hj)),
          ih (Nat.le_of_succ_le hj)]
    exact key n le_rfl

omit h hs hS hcap in
/-- A lead mark is unique. -/
theorem isLeadMark_unique {p : Point P.count} {t t' : Fin (C.cut P).size}
    (ht : P.IsLeadMark s b K U p t) (ht' : P.IsLeadMark s b K U p t') : t = t' := by
  rcases ht with ⟨hn, rfl⟩ | ⟨h0, hv, n, rfl, hb, hnb⟩ <;>
    rcases ht' with ⟨hn', rfl⟩ | ⟨h0', hv', n', rfl, hb', hnb'⟩
  · rfl
  · exact absurd ⟨h0', hv'⟩ hn
  · exact absurd ⟨h0, hv⟩ hn'
  · rcases lt_trichotomy n n' with hh | rfl | hh
    exacts [absurd (hb' n hh) hnb, rfl, absurd (hb n' hh) hnb']

omit hS hcap hs in
/-- An exit is passed along the lake. -/
theorem cutNext_exit {e : Fin C.size} (he : P.IsExit K U e) :
    (C.cut P).next (cutEquiv P (.seg ⟨e, 0⟩)) = cutEquiv P (.seg ⟨C.next e, 0⟩) := by
  rw [cut_next]
  exact congrArg _ (P.cutNext_seg_eq_seg (h.count_eq_zero he.1).symm rfl rfl)

/-- **The run from a mark that comes to the side at a lower point goes on to the lead mark of the
next one**, unless the side is at an exit. -/
theorem sameCurve_round {u t : Fin (C.cut P).size} {p : Point P.count}
    (hu : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) u)
    (ht : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) t)
    {n : ℕ} (hn : (C.cut P).next^[n] ((C.cut P).flip u) = cutEquiv P (.along p))
    (hb : ∀ j, 0 < j → j ≤ n → P.capBand s b K U ((C.cut P).next^[j] ((C.cut P).flip u)))
    (hside : ¬ (p.2.1 = 0 ∧ P.IsExit K U (C.rot (C.rot p.1))))
    (hlead : P.IsLeadMark s b K U (P.flipPoint (P.arc p)) t) :
    circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint
      (tailPoint hu) (tailPoint ht) := by
  set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  have hn₁ : (C.cut P).next^[n + 1] ((C.cut P).flip u) = cutEquiv P (.seg (P.arc p).place) := by
    rw [Function.iterate_succ_apply', hn, cut_next]
    rfl
  rcases hlead with ⟨-, rfl⟩ | ⟨h0, hw, m, rfl, hb', -⟩
  · exact H.sameCurve_of_iterate_next hu ht (n := n)
      (by rw [P.flipPoint_flipPoint]; exact hn₁) hb
  set σ := P.flipPoint (P.arc p) with hσ
  have hlast : (P.arc p).2.1 + 1 = P.count (P.arc p).1 := by
    have h0' : (P.flipPoint (P.arc p)).2.1 = 0 := h0
    rw [val_flipPoint] at h0'
    have := (P.arc p).2.2
    omega
  have hband : P.capBand s b K U (cutEquiv P (.seg (P.arc p).place)) :=
    (capBand_cutEquiv _).2 ((h.isEndBand_seg_place_iff _).2 ⟨hlast, by
      rwa [hσ, fst_flipPoint] at hw⟩)
  have hn₂ : (C.cut P).next^[n + 2] ((C.cut P).flip u) =
      cutEquiv P (.seg ⟨C.rot σ.1, 0⟩) := by
    rw [Function.iterate_succ_apply', hn₁, cut_next]
    refine congrArg _ (P.cutNext_seg_eq_seg (by exact hlast) ?_ rfl)
    rw [hσ, fst_flipPoint, next_apply]
    rfl
  have hmid : ¬ P.IsExitEnd K U (C.rot σ.1) := fun hh => by
    rw [h.isExitEnd_rot_iff hS hcap hs hw] at hh
    set e := C.flip (C.rot σ.1) with he
    have a := h.count_rot_pos hh.1
    have harc := h.arc_endPoint hh.1 a
    have hrne : C.rot (C.next e) = σ.1 := by rw [he, next_apply, C.flip_flip, C.rot_rot_rot]
    have hσ' : (⟨C.rot (C.next e),
        ⟨0, h.count_rot_pos (h.isEndLakes.next_mem e hh.1)⟩⟩ : Point P.count) = σ :=
      Point.ext_val hrne h0.symm
    rw [hσ', hσ, P.flipPoint_flipPoint] at harc
    have hp' : p = ⟨C.rot e, ⟨0, a⟩⟩ := (P.arc.injective harc).symm
    exact hside ⟨by rw [hp'], by rw [hp', C.rot_rot_rot]; exact hh⟩
  have htm := h.bandEndTail_foot hs hw (Or.inl rfl) hmid
  refine Setoid.trans' _ (H.sameCurve_of_iterate_next hu htm hn₂ fun j hj hj' => ?_)
    (H.sameCurve_of_iterate_next htm ht (n := m) ?_ fun j hj hj' => ?_)
  · rcases Nat.le_or_eq_of_le_succ hj' with hj' | rfl
    · exact hb j hj hj'
    · show P.capBand s b K U ((C.cut P).next^[n + 1] ((C.cut P).flip u))
      rw [hn₁]
      exact hband
  · show (C.cut P).next^[m + 1] ((C.cut P).flip _) = _
    rw [Function.iterate_succ_apply, next_apply, (C.cut P).flip_flip, rot_seg_zero]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    show P.capBand s b K U ((C.cut P).next^[i + 1] ((C.cut P).flip _))
    rw [Function.iterate_succ_apply, next_apply, (C.cut P).flip_flip, rot_seg_zero]
    exact hb' i hj'

/-- A lead mark is a mark. -/
theorem bandEndTail_of_isLeadMark {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    {t : Fin (C.cut P).size} (ht : P.IsLeadMark s b K U p t) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) t := by
  rcases ht with ⟨hn, rfl⟩ | ⟨h0, hv, n, rfl, hb, hnb⟩
  · exact h.bandEndTail_below hs hp hn
  · suffices key : ∀ v, P.IsExitVertical K U v →
        (∀ j < n, P.capBand s b K U
          ((C.cut P).next^[j] (cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩)))) →
        ¬ P.capBand s b K U ((C.cut P).next^[n] (cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩))) →
        bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
          ((C.cut P).next^[n] (cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩))) from key _ hv hb hnb
    clear h0 hp hv hb hnb
    intro v hv hb hnb
    induction n generalizing v with
    | zero =>
      rw [Function.iterate_zero_apply, capBand_cutEquiv, h.isEndBand_seg_zero_iff hs] at hnb
      exact h.bandEndTail_foot hs hv (Or.inr rfl) hnb
    | succ n ih =>
      have he : P.IsExit K U (C.rot (C.rot v)) := by
        have := hb 0 (Nat.succ_pos n)
        rwa [Function.iterate_zero_apply, capBand_cutEquiv, h.isEndBand_seg_zero_iff hs,
          h.isExitEnd_rot_rot_iff hS hcap hs hv] at this
      have hv' := (isExitVertical_rot he).2
      have step : ∀ j, (C.cut P).next^[j + 1] (cutEquiv P (.seg ⟨C.rot (C.rot v), 0⟩)) =
          (C.cut P).next^[j]
            (cutEquiv P (.seg ⟨C.rot (C.rot (C.rot (C.next (C.rot (C.rot v))))), 0⟩)) := fun j => by
        rw [Function.iterate_succ_apply, h.cutNext_exit he, C.rot_rot_rot]
      rw [step]
      refine ih _ hv' (fun j hj => ?_) ?_
      · rw [← step]
        exact hb (j + 1) (by omega)
      · rw [← step]
        exact hnb

omit hS hcap in
/-- Past an exit the lead mark is that of the next lower point. -/
theorem isLeadMark_next {e : Fin C.size} {t : Fin (C.cut P).size} (he : P.IsExit K U e)
    (a : 0 < P.count (C.rot e)) (ht : P.IsLeadMark s b K U ⟨C.rot e, ⟨0, a⟩⟩ t) :
    P.IsLeadMark s b K U (P.flipPoint (P.arc ⟨C.rot e, ⟨0, a⟩⟩)) t := by
  rw [h.arc_endPoint he.1 a, P.flipPoint_flipPoint]
  have hr : ∀ x, (⟨C.rot (C.rot (C.rot x)), 0⟩ : Place P.count) = ⟨x, 0⟩ := fun x =>
    Place.ext_val (C.rot_rot_rot x) rfl
  rcases ht with ⟨hn, -⟩ | ⟨-, -, n, rfl, hb, hnb⟩
  · exact absurd ⟨rfl, (isExitVertical_rot he).1⟩ hn
  dsimp only at hb hnb ⊢
  rw [hr] at hnb ⊢
  rcases n with _ | n
  · exact absurd ((capBand_cutEquiv _).2 ((h.isEndBand_seg_zero_iff hs e).2 (Or.inr (Or.inl he))))
      hnb
  refine Or.inr ⟨rfl, (isExitVertical_rot he).2, n, ?_, fun j hj => ?_, hnb⟩
  · dsimp only
    rw [hr, Function.iterate_succ_apply, h.cutNext_exit he]
  · have := hb (j + 1) (by omega)
    dsimp only
    rw [hr, ← h.cutNext_exit he, ← Function.iterate_succ_apply]
    rwa [hr] at this

variable (hnd : ∃ p, U p ∧ U (P.gluePoint p))
include hnd

/-- **Every lower point has a lead mark**, unless all sides of the ball are at exits. -/
theorem exists_isLeadMark {p : Point P.count} (hp : P.IsLowerPoint s b U p) :
    ∃ t, P.IsLeadMark s b K U p t := by
  classical
  by_cases hv : p.2.1 = 0 ∧ P.IsExitVertical K U p.1
  swap
  · exact ⟨_, Or.inl ⟨hv, rfl⟩⟩
  obtain ⟨h0, hv⟩ := hv
  set e := C.rot (C.rot p.1) with hedef
  by_cases hex : ∃ n, ¬ P.capBand s b K U ((C.cut P).next^[n] (cutEquiv P (.seg ⟨e, 0⟩)))
  · exact ⟨_, Or.inr ⟨h0, hv, Nat.find hex, rfl,
      fun j hj => not_not.1 (Nat.find_min hex hj), Nat.find_spec hex⟩⟩
  simp only [not_exists, not_not] at hex
  exfalso
  -- all the rim is exits
  have key : ∀ n, P.IsExit K U (C.next^[n] e) ∧
      (C.cut P).next^[n] (cutEquiv P (.seg ⟨e, 0⟩)) = cutEquiv P (.seg ⟨C.next^[n] e, 0⟩) ∧
      ∀ a : 0 < P.count (C.rot (C.next^[n] e)),
        circleSetoid P.arc P.flipPoint p ⟨C.rot (C.next^[n] e), ⟨0, a⟩⟩ := fun n => by
    induction n with
    | zero =>
      have hb := hex 0
      rw [Function.iterate_zero_apply, capBand_cutEquiv, h.isEndBand_seg_zero_iff hs, hedef,
        h.isExitEnd_rot_rot_iff hS hcap hs hv] at hb
      refine ⟨hb, rfl, fun a => ?_⟩
      rw [show (⟨C.rot (C.next^[0] e), ⟨0, a⟩⟩ : Point P.count) = p from
        Point.ext_val (C.rot_rot_rot p.1) h0.symm]
    | succ n ih =>
      obtain ⟨he, hn, hc⟩ := ih
      have hn' : (C.cut P).next^[n + 1] (cutEquiv P (.seg ⟨e, 0⟩)) =
          cutEquiv P (.seg ⟨C.next^[n + 1] e, 0⟩) := by
        rw [Function.iterate_succ_apply', hn, h.cutNext_exit he, Function.iterate_succ_apply']
      have hv' : P.IsExitVertical K U (C.rot (C.next^[n + 1] e)) := by
        rw [Function.iterate_succ_apply']
        exact (isExitVertical_rot he).2
      refine ⟨?_, hn', fun a => ?_⟩
      · have hb := hex (n + 1)
        rw [hn', capBand_cutEquiv, h.isEndBand_seg_zero_iff hs] at hb
        have := h.isExitEnd_rot_rot_iff hS hcap hs hv'
        rw [C.rot_rot_rot] at this
        exact this.1 hb
      · have a₀ := h.count_rot_pos he.1
        refine Setoid.trans' _ (hc a₀) (Setoid.trans' _ (circleSetoid_left P.arc P.flipPoint _) ?_)
        rw [h.arc_endPoint he.1 a₀]
        refine Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right P.arc P.flipPoint _)) ?_
        rw [show (⟨C.rot (C.next^[n + 1] e), ⟨0, a⟩⟩ : Point P.count) =
          ⟨C.rot (C.next (C.next^[n] e)),
            ⟨0, h.count_rot_pos (h.isEndLakes.next_mem _ he.1)⟩⟩ from
          Point.ext_val (congrArg C.rot (Function.iterate_succ_apply' _ _ _)) rfl]
  -- so all the points on the curve are on the frontier, and it is the whole ball
  let S : Point P.count → Prop := fun x =>
    ∃ n, ∃ a : 0 < P.count (C.rot (C.next^[n] e)),
      x = ⟨C.rot (C.next^[n] e), ⟨0, a⟩⟩ ∨ x = P.arc ⟨C.rot (C.next^[n] e), ⟨0, a⟩⟩
  have hfr : ∀ x, S x → P.IsFrontier U x := by
    rintro x ⟨n, a, rfl | rfl⟩
    · exact (key n).1.2.2.elim fun _ hf => hf
    · obtain ⟨-, -, a', hU, hn'⟩ := (key n).1
      exact ⟨(h.arc _).2 hU, by rwa [← P.arc_gluePoint, h.arc]⟩
  have hSarc : ∀ x, S x → S (P.arc x) := by
    rintro x ⟨n, a, rfl | rfl⟩
    · exact ⟨n, a, Or.inr rfl⟩
    · exact ⟨n, a, Or.inl (P.arc_arc _)⟩
  have hSflip : ∀ x, S x → S (P.flipPoint x) := by
    rintro x ⟨n, a, rfl | rfl⟩
    · obtain ⟨m, hm⟩ : ∃ m, C.next^[m + 1] (C.next^[n] e) = C.next^[n] e :=
        ⟨orderOf C.next - 1, by
          rw [Nat.sub_add_cancel (orderOf_pos C.next), ← Perm.coe_pow, pow_orderOf_eq_one,
            Perm.one_apply]⟩
      rw [← Function.iterate_add_apply, add_comm, ← add_assoc] at hm
      have a' := h.count_rot_pos (key (n + m)).1.1
      refine ⟨n + m, a', Or.inr ?_⟩
      rw [h.arc_endPoint (key (n + m)).1.1 a']
      exact congrArg P.flipPoint (Point.ext_val
        (congrArg C.rot ((Function.iterate_succ_apply' _ _ _).symm.trans hm)).symm rfl)
    · rw [h.arc_endPoint (key n).1.1 a, P.flipPoint_flipPoint]
      exact ⟨n + 1, h.count_rot_pos (key (n + 1)).1.1, Or.inl (Point.ext_val
        (congrArg C.rot (Function.iterate_succ_apply' _ _ _).symm) rfl)⟩
  have a₀ : 0 < P.count (C.rot (C.next^[0] e)) := by
    rw [Function.iterate_zero_apply, hedef, C.rot_rot_rot]
    exact h0 ▸ p.2.2
  have hSp : S p := ⟨0, a₀, Or.inl (Point.ext_val (C.rot_rot_rot p.1).symm h0)⟩
  have hall : ∀ x, U x → S x := fun x hx => by
    have : ∀ y z, Relation.EqvGen (P.IsPieceStep U) y z → (S y ↔ S z) := fun y z hyz => by
      induction hyz with
      | rel y z e =>
        obtain ⟨hy, hz, rfl | rfl | rfl⟩ := e
        · exact ⟨hSarc y, fun hh => P.arc_arc y ▸ hSarc _ hh⟩
        · exact ⟨hSflip y, fun hh => P.flipPoint_flipPoint y ▸ hSflip _ hh⟩
        · refine iff_of_false (fun hh => (hfr y hh).2 hz) fun hh => (hfr _ hh).2 ?_
          rw [P.gluePoint_gluePoint]
          exact hy
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (this p x (h.connected p x hp.1 hx)).1 hSp
  obtain ⟨x, hx, hx'⟩ := hnd
  exact (hfr x (hall x hx)).2 hx'

/-- The lead marks round a curve of the ball are on one curve. -/
theorem sameCurve_of_isLeadMark (k : ℕ) : ∀ {p : Point P.count} {t t' : Fin (C.cut P).size},
    P.IsLowerPoint s b U p → ∀
    (ht : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) t)
    (ht' : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      t'),
    P.IsLeadMark s b K U p t →
      P.IsLeadMark s b K U ((fun x => P.flipPoint (P.arc x))^[k] p) t' →
    circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint
      (tailPoint ht) (tailPoint ht') := by
  induction k with
  | zero =>
    intro p t t' _ ht ht' hl hl'
    have e := tailPoint_congr (head := bandEndHead
      (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U))
      (isLeadMark_unique hl hl') ht ht'
    exact e ▸ Setoid.refl' _ _
  | succ k ih =>
    intro p t t' hp ht ht' hl hl'
    rw [Function.iterate_succ_apply] at hl'
    have hσ := (isLowerPoint_flipPoint_arc hs h.arc h.flip p).2 hp
    by_cases hex : p.2.1 = 0 ∧ P.IsExit K U (C.rot (C.rot p.1))
    · obtain ⟨h0, hex⟩ := hex
      have a : 0 < P.count (C.rot (C.rot (C.rot p.1))) := by
        rw [C.rot_rot_rot]
        exact h0 ▸ p.2.2
      have hp' : p = ⟨C.rot (C.rot (C.rot p.1)), ⟨0, a⟩⟩ :=
        Point.ext_val (C.rot_rot_rot p.1).symm h0
      refine ih hσ ht ht' ?_ hl'
      rw [hp'] at hl ⊢
      exact h.isLeadMark_next hs hex a hl
    obtain ⟨t₁, hl₁⟩ := h.exists_isLeadMark hS hcap hs hnd hσ
    have ht₁ := h.bandEndTail_of_isLeadMark hS hcap hs hσ hl₁
    refine Setoid.trans' _ ?_ (ih hσ ht₁ ht' hl₁ hl')
    have halong : P.capBand s b K U (cutEquiv P (.along p)) := (capBand_cutEquiv _).2 hp
    rcases hl with ⟨-, rfl⟩ | ⟨h0, hv, n, rfl, hb, hnb⟩
    · have e : (C.cut P).next^[1] ((C.cut P).flip (cutEquiv P (.seg (P.flipPoint p).place))) =
          cutEquiv P (.along p) := by
        rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, cut_rot_seg_place,
          P.flipPoint_flipPoint]
      refine h.sameCurve_round hS hcap hs ht ht₁ e (fun j hj hj' => ?_) hex hl₁
      obtain rfl : j = 1 := by omega
      rw [e]
      exact halong
    · rcases n with _ | n
      swap
      · refine absurd ⟨h0, ?_⟩ hex
        have := hb 0 (Nat.succ_pos n)
        rwa [Function.iterate_zero_apply, capBand_cutEquiv, h.isEndBand_seg_zero_iff hs,
          h.isExitEnd_rot_rot_iff hS hcap hs hv] at this
      have a : 0 < P.count p.1 := h0 ▸ p.2.2
      set u := cutEquiv P (.seg ⟨C.rot (C.rot p.1), 0⟩)
      have e₁ : (C.cut P).next^[1] ((C.cut P).flip u) = cutEquiv P (.seg ⟨p.1, 0⟩) := by
        rw [Function.iterate_one, next_apply, (C.cut P).flip_flip, rot_seg_zero, C.rot_rot_rot]
      have e₂ : (C.cut P).next^[2] ((C.cut P).flip u) = cutEquiv P (.along p) := by
        rw [Function.iterate_succ_apply', e₁, cut_next]
        exact congrArg _ (P.cutNext_seg_eq_along rfl h0)
      refine h.sameCurve_round hS hcap hs ht ht₁ (n := 2) e₂ (fun j hj hj' => ?_) hex hl₁
      rcases Nat.le_or_eq_of_le_succ hj' with hj' | rfl
      · obtain rfl : j = 1 := by omega
        show P.capBand s b K U ((C.cut P).next^[1] ((C.cut P).flip u))
        rw [e₁, capBand_cutEquiv, h.isEndBand_seg_zero_iff hs]
        exact Or.inl hv
      · show P.capBand s b K U ((C.cut P).next^[2] ((C.cut P).flip u))
        rw [e₂]
        exact halong

/-- Every mark is joined to the lead mark of a lower point. -/
theorem exists_isLeadMark_of_tail {u : Fin (C.cut P).size}
    (hu : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
      u) :
    ∃ p t, ∃ ht : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
        (P.capBand s b K U) t, P.IsLowerPoint s b U p ∧ P.IsLeadMark s b K U p t ∧
      circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint
        (tailPoint hu) (tailPoint ht) := by
  rcases h.exists_of_bandEndTail hs hu with ⟨p, hp, hn, rfl⟩ | ⟨v, d, hv, hd, hn, rfl⟩
  · exact ⟨p, _, hu, hp, Or.inl ⟨hn, rfl⟩, Setoid.refl' _ _⟩
  obtain ⟨a, hp⟩ := h.isLowerPoint_of_exitVertical hs hv
  obtain ⟨t, hl⟩ := h.exists_isLeadMark hS hcap hs hnd hp
  have ht := h.bandEndTail_of_isLeadMark hS hcap hs hp hl
  refine ⟨_, t, ht, hp, hl, ?_⟩
  rcases hl with ⟨hn', -⟩ | ⟨-, -, n, rfl, hb, hnb⟩
  · exact absurd ⟨rfl, hv⟩ hn'
  rcases hd with rfl | rfl
  · refine (h.isEdgeBand_capBand hS hcap hs).isRunMarking.sameCurve_of_iterate_next hu ht
      (n := n) ?_ fun j hj hj' => ?_
    · show (C.cut P).next^[n + 1] ((C.cut P).flip _) = _
      rw [Function.iterate_succ_apply, next_apply, (C.cut P).flip_flip, rot_seg_zero]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      show P.capBand s b K U ((C.cut P).next^[i + 1] ((C.cut P).flip _))
      rw [Function.iterate_succ_apply, next_apply, (C.cut P).flip_flip, rot_seg_zero]
      exact hb i hj'
  · rcases n with _ | n
    · exact Setoid.refl' _ _
    · have := hb 0 (Nat.succ_pos n)
      rw [Function.iterate_zero_apply, capBand_cutEquiv, h.isEndBand_seg_zero_iff hs] at this
      exact absurd this hn

/-- **Points at one curve of the ball are on one curve of the pushed end ball.** -/
theorem sameCurve_of_markOwner_eq {x y : Point (h.capRun hS hcap hs).count}
    (hxy : P.markOwner K x = P.markOwner K y) :
    circleSetoid (h.capRun hS hcap hs).arc (h.capRun hS hcap hs).flipPoint x y := by
  set H := (h.isEdgeBand_capBand hS hcap hs).isRunMarking
  obtain ⟨p, t, ht, hp, hl, hR⟩ := h.exists_isLeadMark_of_tail hS hcap hs hnd (H.tail_markEnd x)
  obtain ⟨q, t', ht', hq, hl', hR'⟩ :=
    h.exists_isLeadMark_of_tail hS hcap hs hnd (H.tail_markEnd y)
  have hx := Setoid.trans' _ (H.sameCurve_tailPoint x) hR
  have hy := Setoid.trans' _ (H.sameCurve_tailPoint y) hR'
  have e₁ := h.markOwner_eq_of_sameCurve hS hcap hs hx
  have e₂ := h.markOwner_eq_of_sameCurve hS hcap hs hy
  rw [hxy, e₂] at e₁
  change P.cutOwner K (markEnd _) = P.cutOwner K (markEnd _) at e₁
  erw [markEnd_tailPoint ht, markEnd_tailPoint ht', h.cutOwner_of_isLeadMark hS hcap hs hl,
    h.cutOwner_of_isLeadMark hS hcap hs hl'] at e₁
  obtain ⟨k, hk⟩ := exists_iterate_flipPoint_arc hs hp.2 hq.2
    (Quotient.exact (Option.some.inj e₁).symm)
  exact Setoid.trans' _ hx (Setoid.trans' _
    (h.sameCurve_of_isLeadMark hS hcap hs hnd k hp ht ht' hl (hk.symm ▸ hl'))
    (Setoid.symm' _ hy))

/-- **Every curve of the ball is one of the pushed end ball.** -/
theorem exists_markOwner_eq {p : Point P.count} (hp : U p) :
    ∃ x : Point (h.capRun hS hcap hs).count, P.markOwner K x = some ⟦p⟧ := by
  obtain ⟨q, hq, hpq⟩ : ∃ q, P.IsLowerPoint s b U q ∧ circleSetoid P.arc P.flipPoint q p := by
    by_cases hsp : s p = b
    · exact ⟨p, ⟨hp, hsp⟩, Setoid.refl' _ _⟩
    · refine ⟨P.flipPoint p, ⟨(h.flip p).2 hp, ?_⟩,
        Setoid.symm' _ (circleSetoid_right _ _ p)⟩
      rw [hs.flip]
      revert hsp
      cases s p <;> cases b <;> simp
  obtain ⟨t, hl⟩ := h.exists_isLeadMark hS hcap hs hnd hq
  refine ⟨tailPoint (h.bandEndTail_of_isLeadMark hS hcap hs hq hl), ?_⟩
  have ht := h.bandEndTail_of_isLeadMark hS hcap hs hq hl
  show P.cutOwner K (markEnd (tailPoint ht)) = _
  erw [markEnd_tailPoint ht, h.cutOwner_of_isLeadMark hS hcap hs hl]
  exact congrArg some (Quotient.sound hpq)

/-- Each point of the pushed end ball has a curve of the ball. -/
theorem markOwner_mem (x : Point (h.capRun hS hcap hs).count) :
    ∃ p, U p ∧ P.markOwner K x = some ⟦p⟧ := by
  obtain ⟨p, t, ht, hp, hl, hR⟩ := h.exists_isLeadMark_of_tail hS hcap hs hnd
    ((h.isEdgeBand_capBand hS hcap hs).isRunMarking.tail_markEnd x)
  refine ⟨p, hp.1, ?_⟩
  rw [h.markOwner_eq_of_sameCurve hS hcap hs (Setoid.trans' _
    ((h.isEdgeBand_capBand hS hcap hs).isRunMarking.sameCurve_tailPoint x) hR)]
  show P.cutOwner K (markEnd (tailPoint ht)) = _
  erw [markEnd_tailPoint ht, h.cutOwner_of_isLeadMark hS hcap hs hl]

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
