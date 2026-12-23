/-
The pushed end ball is a disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Counts

/-!
# The pushed end ball is a disc

Unless all sides of an end ball are at exits, the pushed end ball is a disc of the cut complex.
Where it crosses a marked edge it is beside a marked lake end inside the ball, or at the foot of a
rising segment at the end of a lake side of the ball. So it has at most three crossings.

## Main results

* `IsEndBall.isDisc_pushed`, `IsEndBall.crossings_pushed_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- A point is told by its end and by whether it is near that end or seen from the other one. -/
theorem eq_of_markEnd_eq {C : PatternedComplex} {tail head : Fin C.size → Prop}
    {z w : Point (markCount tail head)}
    (he : markEnd z = markEnd w) (hw : markEnd z = z.1 ↔ markEnd w = w.1) : z = w := by
  rcases eq_tailPoint_or_headPoint z with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ <;>
    rcases eq_tailPoint_or_headPoint w with ⟨e, hd', rfl⟩ | ⟨e, hd', rfl⟩
  · rw [markEnd_tailPoint hd, markEnd_tailPoint hd'] at he
    exact tailPoint_congr he hd hd'
  · exfalso
    rw [markEnd_tailPoint hd, markEnd_headPoint hd'] at hw
    exact C.flip_ne e (hw.1 rfl)
  · exfalso
    rw [markEnd_tailPoint hd', markEnd_headPoint hd] at hw
    exact C.flip_ne d (hw.2 rfl)
  · rw [markEnd_headPoint hd, markEnd_headPoint hd'] at he
    exact headPoint_congr (C.flip.injective he) hd hd'

namespace Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

open Classical in
/-- The edge at the foot of a rising segment that is a lake seam when the point is a lake end. -/
noncomputable def footSeam (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
    (l : Point P.count) : Fin C.size :=
  if s l = b then C.rot (C.rot l.1) else C.rot (C.flip l.1)

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h hS hcap hs

/-- A point of the pushed end ball is beside a plain point or at a foot. -/
theorem exists_sidePoint_or_foot (z : Point (h.capRun hS hcap hs).count) :
    (∃ p, ∃ hp : P.IsPlainPoint s b K U p, h.sidePoint hs hS hcap hp = z) ∨
      ∃ v d, P.IsExitVertical K U v ∧ (d = C.rot v ∨ d = C.rot (C.rot v)) ∧
        markEnd z = cutEquiv P (.seg ⟨d, 0⟩) ∧
        (z.1 = cutEquiv P (.seg ⟨d, 0⟩) ∨ z.1 = (C.cut P).flip (cutEquiv P (.seg ⟨d, 0⟩))) := by
  rcases eq_tailPoint_or_headPoint z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rcases h.exists_of_bandEndTail hs hu with ⟨p, hp, hn, e⟩ | ⟨v, d, hv, hd, -, e⟩
    · have hp' := (h.isPlainPoint_flipPoint hs p).2 ((h.isPlainPoint_iff_of_lower hs hp).2 hn)
      refine Or.inl ⟨P.flipPoint p, hp', ?_⟩
      have hb : ¬ s (P.flipPoint p) = b := by rw [hs.flip, hp.2]; exact Bool.not_ne_self b
      rw [h.sidePoint_of_ne hS hcap hs _ hb]
      exact tailPoint_congr (by rw [e, lakeGap_of_ne hb]) (h.bandEndTail_lakeGap hs hp' hb) hu
    · exact Or.inr ⟨v, d, hv, hd, (markEnd_tailPoint hu).trans e, Or.inl e⟩
  · have hu' : bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) ((C.cut P).flip u) := hu
    rcases h.exists_of_bandEndTail hs hu' with ⟨p, hp, hn, e⟩ | ⟨v, d, hv, hd, -, e⟩
    · have e' : u = cutEquiv P (.seg (P.lakeGap s b p)) := by
        rw [← (C.cut P).flip_flip u, e, cut_flip, ← lakeGap_of_ne (s := s) (b := b)
          (p := P.flipPoint p) (by rw [hs.flip, hp.2]; exact Bool.not_ne_self b),
          seg_lakeGap_flipPoint hs, P.cutFlip_cutFlip]
      refine Or.inl ⟨p, (h.isPlainPoint_iff_of_lower hs hp).2 hn, ?_⟩
      rw [h.sidePoint_of_eq hS hcap hs _ hp.2]
      exact headPoint_congr e'.symm (h.bandEndHead_lakeGap hs
        ((h.isPlainPoint_iff_of_lower hs hp).2 hn) hp.2) hu
    · exact Or.inr ⟨v, d, hv, hd, (markEnd_headPoint hu).trans e, Or.inr
      (((C.cut P).flip_flip u).symm.trans (congrArg _ e))⟩

omit hS hcap in
/-- A point beside a lake edge at a foot between two lakes is at an end of a lake side. -/
theorem exists_lakeEnd_foot {v d : Fin C.size} (hv : P.IsExitVertical K U v)
    (hd : d = C.rot v ∨ d = C.rot (C.rot v)) (hk : C.kind d = .lake)
    (hk' : C.kind (C.flip d) = .lake) :
    ∃ l, U l ∧ C.kind l.1 = .lake ∧ P.IsRim U l ∧ P.footSeam s b l = d := by
  obtain ⟨a, hl⟩ := h.isLowerPoint_of_exitVertical hs hv
  obtain ⟨f, hf, hc⟩ := h.exists_frontier_of_exitVertical hv a
  have hrim : ∀ l, U l → circleSetoid P.flipPoint P.gluePoint l ⟨v, ⟨0, a⟩⟩ → P.IsRim U l :=
    fun l hl hc' => ⟨⟨l, Setoid.refl' _ l, hl⟩, P.gluePoint f,
      Setoid.trans' _ hc' (Setoid.trans' _ hc (circleSetoid_right _ _ f)), hf.2⟩
  rcases hd with rfl | rfl
  · refine ⟨P.flipPoint ⟨v, ⟨0, a⟩⟩, (h.flip _).2 hl.1, ?_,
      hrim _ ((h.flip _).2 hl.1) (Setoid.symm' _ (circleSetoid_left _ _ _)), ?_⟩
    · rw [fst_flipPoint, ← kind_rot]
      exact hk
    · rw [footSeam, if_neg (by rw [hs.flip, hl.2]; exact Bool.not_ne_self b), fst_flipPoint,
        C.flip_flip]
  · refine ⟨⟨v, ⟨0, a⟩⟩, hl.1, ?_, hrim _ hl.1 (Setoid.refl' _ _), ?_⟩
    · show C.kind v = _
      rw [← C.rot_rot_rot v, kind_rot]
      exact hk'
    · rw [footSeam, if_pos hl.2]

/-- **The pushed end ball has at most three crossings.** -/
theorem crossings_pushed_le
    (hm : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake) :
    (h.pushed hS hcap hs).crossings ≤ 3 := by
  classical
  set T := h.capRun hS hcap hs
  let Z := {z : Point T.count // (C.cut P).mark z.1 = true ∧ (C.cut P).kind z.1 = .lake}
  let M := {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p}
  let L := {p // U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p}
  have hsum : (∑ d with (C.cut P).mark d ∧ (C.cut P).kind d = .lake,
      (h.pushed hS hcap hs).count d) = Nat.card Z := by
    rw [Nat.card_congr (Equiv.subtypeSigmaEquiv (fun d => Fin (T.count d))
      (fun d => (C.cut P).mark d = true ∧ (C.cut P).kind d = .lake)), Nat.card_sigma,
      Finset.sum_subtype (F := inferInstance)
        (p := fun d => (C.cut P).mark d = true ∧ (C.cut P).kind d = .lake) _ (by simp)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact @Fintype.sum_equiv _ _ _ (_) (_) _ (Equiv.refl _) _ _ fun _ => rfl
  have hZ : ∀ z : Z, ∃ c : M ⊕ Bool × L,
      match c with
      | .inl p => ∃ hp : P.IsPlainPoint s b K U p.1, h.sidePoint hs hS hcap hp = z.1
      | .inr (w, l) => markEnd z.1 = cutEquiv P (.seg ⟨P.footSeam s b l.1, 0⟩) ∧
          (w = true ↔ markEnd z.1 = z.1.1) := by
    rintro ⟨z, hzm, hzk⟩
    rcases h.exists_sidePoint_or_foot hS hcap hs z with ⟨p, hp, rfl⟩ | ⟨v, d, hv, hd, he, hz⟩
    · erw [h.fst_sidePoint hS hcap hs hp] at hzm hzk
      rw [cut_mark, cutMark, fst_lakeGap] at hzm
      rw [cut_kind] at hzk
      change C.kind (P.lakeGap s b p).1 = .lake at hzk
      rw [fst_lakeGap] at hzk
      exact ⟨.inl ⟨p, hp.1, hzk, hzm, fun q hq => (h.isPlainPoint_of_circle hs hp hq).1⟩, hp,
        rfl⟩
    · have hmd : C.mark d = true := by
        rcases hz with e | e <;> rw [e] at hzm
        · simpa [cut_mark, cutMark] using hzm
        · rw [(C.cut P).mark_flip] at hzm
          simpa [cut_mark, cutMark] using hzm
      obtain ⟨l, hlU, hlk, hlr, hl⟩ :=
        h.exists_lakeEnd_foot hs hv hd (hm d hmd).1 (hm d hmd).2
      refine ⟨.inr (decide (markEnd z = z.1), ⟨l, hlU, hlk, hlr⟩), ?_, ?_⟩
      · show markEnd z = cutEquiv P (.seg ⟨P.footSeam s b l, 0⟩)
        rw [hl]
        exact he
      · simp
  choose c hc using hZ
  have hinj : Function.Injective c := fun z w e => by
    have h₁ := hc z
    have h₂ := hc w
    rw [e] at h₁
    generalize c w = cw at h₁ h₂
    rcases cw with p | ⟨x, l⟩
    · obtain ⟨hp, e₁⟩ := h₁
      obtain ⟨hp', e₂⟩ := h₂
      exact Subtype.ext (e₁.symm.trans e₂)
    · exact Subtype.ext (eq_of_markEnd_eq
        (h₁.1.trans h₂.1.symm) (h₁.2.symm.trans h₂.2))
  have hle := Nat.card_le_card_of_injective c hinj
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  have hcr := h.crossings_le
  simp only [lakeEnds, innerMarks] at hcr
  rw [crossings, hsum]
  change Nat.card Z ≤ Nat.card M + 2 * Nat.card L at hle
  change Nat.card L + Nat.card M / 2 ≤ 3 at hcr
  omega

/-- **The pushed end ball is a disc**, unless all sides of the ball are at exits. -/
theorem isDisc_pushed (hnd : ∃ p, U p ∧ U (P.gluePoint p)) : (h.pushed hS hcap hs).IsDisc := by
  refine ⟨isConnected_ofUnglue _ _ (h.isConnected_capRun hS hcap hs hnd),
    (eulerChar_ofUnglue _ _).trans (h.eulerChar_capRun hS hcap hs hnd), ?_⟩
  obtain ⟨f, hf⟩ := h.exists_frontier
  obtain ⟨e, he, hk, a, -⟩ := h.frontier f hf
  obtain ⟨e', he', -⟩ : ∃ e', P.IsExit K U e' ∧ True := by
    by_cases hb : s f = b
    · obtain ⟨e', he', -⟩ := h.isExit_of_isFrontier hs hf hb
      exact ⟨e', he', trivial⟩
    · have hf' : P.IsFrontier U (P.arc f) :=
        ⟨(h.arc f).2 hf.1, by rw [← P.arc_gluePoint, h.arc]; exact hf.2⟩
      obtain ⟨e', he', -⟩ := h.isExit_of_isFrontier hs hf' (by
        rw [hs.arc]
        revert hb
        cases s f <;> cases b <;> simp)
      exact ⟨e', he', trivial⟩
  have a' := h.count_rot_pos he'.1
  have hp : P.IsLowerPoint s b U ⟨C.rot e', ⟨0, a'⟩⟩ := h.isLowerPoint_endPoint he'.1 a'
  obtain ⟨t, hl⟩ := h.exists_isLeadMark hS hcap hs hnd hp
  have ht := h.bandEndTail_of_isLeadMark hS hcap hs hp hl
  rcases hl with ⟨hn, -⟩ | ⟨-, hv, n, rfl, -, -⟩
  · exact absurd ⟨rfl, (isExitVertical_rot he').1⟩ hn
  refine ⟨tailPoint ht, ?_⟩
  show (C.cut P).kind ((C.cut P).next^[n] _) = .lake
  have hconst : ∀ (m : ℕ) x, (C.cut P).kind ((C.cut P).next^[m] x) = (C.cut P).kind x := by
    intro m x
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', next_apply, (C.cut P).kind_next, ih]
  rw [hconst, cut_kind]
  exact (h.of_exitVertical hS hcap hs hv).1

end IsEndBall

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
