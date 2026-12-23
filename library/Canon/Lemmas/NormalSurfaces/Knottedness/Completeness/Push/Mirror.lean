/-
Patterns of an unglued complex mirrored across the unglued regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.MirrorArcs

/-!
# Mirrors

The mirrored arcs and their copies make with the old arcs a pattern of the complex before
ungluing.  Each pair of a mirrored arc and its copy bounds a new small disc, so this pattern is a
disc when the first one was.

## Main definitions

* `PatternedComplex.Pattern.IsMirrorable.mirror`: the mirrored pattern.

## Main results

* `PatternedComplex.Pattern.IsMirrorable.isDisc_mirror`.
* `PatternedComplex.Pattern.IsMirrorable.two_mul_crossings_mirror_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsMirrorable

open Equiv Function StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)} {hW : C.IsUngluable W}
  {T : (C.unglue hW).Pattern} (h : T.IsMirrorable)
include h

/-- **The mirrored pattern.** -/
noncomputable abbrev mirror : C.Pattern where
  count := T.mirrorCount
  count_flip := T.mirrorCount_flip
  count_glue := h.mirrorCount_glue
  count_eq_zero_of_cap d hd := by
    have hdW : d ∉ W := fun e => by
      have := hW.kind d e
      rw [hd] at this
      cases this
    have := T.count_eq_zero_of_cap d ((kind_unglue_of_not_mem hW hdW).trans hd)
    rw [mirrorCount, if_neg hdW, this]
    split_ifs with hf
    · by_contra e
      have := (h.lake_of_copy hf (by omega)).2.1
      rw [hd] at this
      cases this
    · rfl
  arc := h.involutive_arcMirror.toPerm _
  arc_arc := h.involutive_arcMirror
  arc_ne q := by
    show h.arcMirror q ≠ q
    rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.arcMirror_point]
      exact fun e => T.arc_ne p (T.mirrorPoint_injective e)
    · rw [h.arcMirror_mirrored hp]
      exact fun e => T.arc_ne p (T.mirrorPoint_injective (h.glueMirror.injective e))
    · rw [h.arcMirror_copied hp]
      exact fun e => T.arc_ne p
        (T.mirrorPoint_injective (h.glueMirror.injective (T.flipMirror.injective e)))
  sameRegion_arc q := by
    show C.SameRegion q.1 (h.arcMirror q).1
    by_cases hq : T.count q.1 = 0
    · rw [h.fst_arcMirror hq]
      exact Perm.SameCycle.refl _ _
    · obtain ⟨p, rfl⟩ := h.exists_point hq
      rw [h.arcMirror_point]
      exact T.sameRegion_arc p
  between_arc := h.between_arcMirror
  arc_glue q := by
    show h.arcMirror (h.glueMirror q) = h.glueMirror (h.arcMirror q)
    rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · by_cases hp : p.1 ∈ W
      · rw [h.arcMirror_point]
        exact h.arcMirror_mirrored hp
      · have ha : (T.arc p).1 ∉ W := fun e => hp <| by
          have := h.arc_self _ e
          rw [T.arc_arc] at this
          exact this ▸ e
        rw [h.glueMirror_point hp, h.arcMirror_point, h.arcMirror_point, h.glueMirror_point ha]
        exact congrArg T.mirrorPoint (T.arc_gluePoint p)
    · rw [h.arcMirror_mirrored hp, mirrored, mirrored, h.glueMirror_glueMirror,
        h.glueMirror_glueMirror, h.arcMirror_point]
    · have hfix : ∀ {u : Point T.count}, u.1 ∈ W → h.glueMirror (h.copied u) = h.copied u := by
        intro u hu
        refine reversePoint_apply_of_eq (C.glue_eq_self ?_)
        rw [(h.mirrored_spec hu).2.2.2.1, (h.outer u.1 hu (by have := u.2.2; omega)).2]
        decide
      rw [h.arcMirror_copied hp, hfix hp, hfix (h.arc_mem hp), h.arcMirror_copied hp]


/-- The old point of a point of the mirrored pattern. -/
noncomputable def source (q : Point T.mirrorCount) : Point T.count :=
  Classical.choose (show ∃ p, q = T.mirrorPoint p ∨ p.1 ∈ W ∧ (q = h.mirrored p ∨ q = h.copied p) by
    rcases h.eq_cases q with ⟨p, e⟩ | ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    exacts [⟨p, .inl e⟩, ⟨p, .inr ⟨hp, .inl e⟩⟩, ⟨p, .inr ⟨hp, .inr e⟩⟩])

/-- The kinds of new points are apart. -/
theorem kinds_apart (p u : Point T.count) (hu : u.1 ∈ W) :
    T.mirrorPoint p ≠ h.mirrored u ∧ T.mirrorPoint p ≠ h.copied u ∧
      ∀ v : Point T.count, v.1 ∈ W → h.mirrored v ≠ h.copied u := by
  obtain ⟨e₁, -, e₃, -, -, e₄, e₅⟩ := h.mirrored_spec hu
  refine ⟨fun e => ?_, fun e => ?_, fun v hv e => ?_⟩
  · exact Nat.not_lt_zero _ (lt_of_lt_of_eq p.2.2
      ((congrArg (fun z : Point T.mirrorCount => T.count z.1) e).trans e₃))
  · exact Nat.not_lt_zero _ (lt_of_lt_of_eq p.2.2
      ((congrArg (fun z : Point T.mirrorCount => T.count z.1) e).trans e₄))
  · refine e₅ ?_
    rw [← e, (h.mirrored_spec hv).1]
    exact hW.glue_mem _ hv

/-- Different points have different mirrored points. -/
theorem mirrored_injective : Injective h.mirrored :=
  h.glueMirror.injective.comp T.mirrorPoint_injective

/-- Different points have different copies. -/
theorem copied_injective : Injective h.copied :=
  T.flipMirror.injective.comp h.mirrored_injective

/-- The old point of an old point. -/
theorem source_point (p : Point T.count) : h.source (T.mirrorPoint p) = p := by
  have hs : T.mirrorPoint p = T.mirrorPoint (h.source (T.mirrorPoint p)) ∨
      (h.source (T.mirrorPoint p)).1 ∈ W ∧
        (T.mirrorPoint p = h.mirrored (h.source (T.mirrorPoint p)) ∨
          T.mirrorPoint p = h.copied (h.source (T.mirrorPoint p))) :=
    Classical.choose_spec (p := fun u => T.mirrorPoint p = T.mirrorPoint u ∨
      u.1 ∈ W ∧ (T.mirrorPoint p = h.mirrored u ∨ T.mirrorPoint p = h.copied u)) _
  rcases hs with e | ⟨hu, e | e⟩
  · exact (T.mirrorPoint_injective e).symm
  · exact absurd e (h.kinds_apart p _ hu).1
  · exact absurd e (h.kinds_apart p _ hu).2.1

/-- The old point of a mirrored point. -/
theorem source_mirrored {p : Point T.count} (hp : p.1 ∈ W) : h.source (h.mirrored p) = p := by
  have hs : h.mirrored p = T.mirrorPoint (h.source (h.mirrored p)) ∨
      (h.source (h.mirrored p)).1 ∈ W ∧
        (h.mirrored p = h.mirrored (h.source (h.mirrored p)) ∨
          h.mirrored p = h.copied (h.source (h.mirrored p))) :=
    Classical.choose_spec (p := fun u => h.mirrored p = T.mirrorPoint u ∨
      u.1 ∈ W ∧ (h.mirrored p = h.mirrored u ∨ h.mirrored p = h.copied u)) _
  rcases hs with e | ⟨hu, e | e⟩
  · exact absurd e.symm (h.kinds_apart _ p hp).1
  · exact (h.mirrored_injective e).symm
  · exact absurd e ((h.kinds_apart p _ hu).2.2 p hp)

/-- The old point of a copy. -/
theorem source_copied {p : Point T.count} (hp : p.1 ∈ W) : h.source (h.copied p) = p := by
  have hs : h.copied p = T.mirrorPoint (h.source (h.copied p)) ∨
      (h.source (h.copied p)).1 ∈ W ∧
        (h.copied p = h.mirrored (h.source (h.copied p)) ∨
          h.copied p = h.copied (h.source (h.copied p))) :=
    Classical.choose_spec (p := fun u => h.copied p = T.mirrorPoint u ∨
      u.1 ∈ W ∧ (h.copied p = h.mirrored u ∨ h.copied p = h.copied u)) _
  rcases hs with e | ⟨hu, e | e⟩
  · exact absurd e.symm (h.kinds_apart _ p hp).2.1
  · exact absurd e.symm ((h.kinds_apart p p hp).2.2 _ hu)
  · exact (h.copied_injective e).symm

/-- The old points of arc mates are arc mates. -/
theorem source_arc (q : Point T.mirrorCount) :
    h.source (h.mirror.arc q) = T.arc (h.source q) := by
  show h.source (h.arcMirror q) = _
  rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [h.arcMirror_point, h.source_point, h.source_point]
  · rw [h.arcMirror_mirrored hp, h.source_mirrored (h.arc_mem hp), h.source_mirrored hp]
  · rw [h.arcMirror_copied hp, h.source_copied (h.arc_mem hp), h.source_copied hp]

/-- The points at the two sides of a mirrored pair. -/
theorem maps_new {p : Point T.count} (hp : p.1 ∈ W) :
    h.mirror.gluePoint (T.mirrorPoint p) = h.mirrored p ∧
      h.mirror.gluePoint (h.mirrored p) = T.mirrorPoint p ∧
      h.mirror.gluePoint (h.copied p) = h.copied p ∧
      h.mirror.flipPoint (h.mirrored p) = h.copied p ∧
      h.mirror.flipPoint (h.copied p) = h.mirrored p := by
  refine ⟨rfl, h.glueMirror_glueMirror _, ?_, rfl, flipMirror_flipMirror _⟩
  refine reversePoint_apply_of_eq (C.glue_eq_self ?_)
  rw [(h.mirrored_spec hp).2.2.2.1, (h.outer p.1 hp (Nat.ne_zero_of_lt p.2.2)).2]
  decide

/-- Old points at regions still glued are seen as before. -/
theorem gluePoint_point {p : Point T.count} (hp : p.1 ∉ W) :
    h.mirror.gluePoint (T.mirrorPoint p) = T.mirrorPoint (T.gluePoint p) :=
  h.glueMirror_point hp

/-- Old points are seen from the other side as before. -/
theorem flipPoint_point (p : Point T.count) :
    h.mirror.flipPoint (T.mirrorPoint p) = T.mirrorPoint (T.flipPoint p) :=
  h.flipMirror_point p

/-- Old points have their old arcs. -/
theorem arc_point (p : Point T.count) :
    h.mirror.arc (T.mirrorPoint p) = T.mirrorPoint (T.arc p) :=
  h.arcMirror_point p

omit h in
/-- Unglued regions are their own partners. -/
theorem gluePoint_eq_self_of_mem {p : Point T.count} (hp : p.1 ∈ W) : T.gluePoint p = p :=
  T.gluePoint_eq_self (by rw [kind_unglue_of_mem hW hp]; decide)

/-- Classes of points of the two patterns correspond. -/
theorem setoid_iff {s : Setoid (Point T.mirrorCount)} {r : Setoid (Point T.count)}
    (hs : s ≤ r.comap h.source) (hr : r ≤ s.comap T.mirrorPoint) (a b : Point T.count) :
    s (T.mirrorPoint a) (T.mirrorPoint b) ↔ r a b := by
  refine ⟨fun e => ?_, fun e => hr e⟩
  have := hs e
  simpa only [Setoid.comap_rel, h.source_point] using this

/-- Polygons at the corners correspond. -/
theorem corner_le : circleSetoid h.mirror.flipPoint h.mirror.gluePoint ≤
    (circleSetoid T.flipPoint T.gluePoint).comap h.source := by
  refine circleSetoid_le (fun q => ?_) (fun q => ?_) <;>
    rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    simp only [Setoid.comap_rel]
  · rw [h.flipPoint_point, h.source_point, h.source_point]
    exact circleSetoid_left _ _ _
  · rw [(h.maps_new hp).2.2.2.1, h.source_copied hp, h.source_mirrored hp]
  · rw [(h.maps_new hp).2.2.2.2, h.source_copied hp, h.source_mirrored hp]
  · by_cases hp : p.1 ∈ W
    · rw [(h.maps_new hp).1, h.source_mirrored hp, h.source_point]
    · rw [h.gluePoint_point hp, h.source_point, h.source_point]
      exact circleSetoid_right _ _ _
  · rw [(h.maps_new hp).2.1, h.source_point, h.source_mirrored hp]
  · rw [(h.maps_new hp).2.2.1]

/-- The pattern has as many points up to identification. -/
theorem numCircles_flip_glue :
    numCircles h.mirror.flipPoint h.mirror.gluePoint = numCircles T.flipPoint T.gluePoint := by
  have hr : circleSetoid T.flipPoint T.gluePoint ≤
      (circleSetoid h.mirror.flipPoint h.mirror.gluePoint).comap T.mirrorPoint := by
    refine circleSetoid_le (fun p => ?_) fun p => ?_
    · simp only [Setoid.comap_rel]
      rw [← h.flipPoint_point]
      exact circleSetoid_left _ _ _
    · simp only [Setoid.comap_rel]
      by_cases hp : p.1 ∈ W
      · rw [gluePoint_eq_self_of_mem hp]
      · rw [← h.gluePoint_point hp]
        exact circleSetoid_right _ _ _
  refine (Nat.card_eq_of_bijective
    (Quotient.map T.mirrorPoint fun _ _ e => hr e) ⟨fun x y e => ?_, fun x => ?_⟩).symm
  · induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => exact Quotient.sound ((h.setoid_iff h.corner_le hr a b).1 (Quotient.exact e))
  · induction x using Quotient.inductionOn with
    | h q =>
      rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact ⟨Quotient.mk _ p, rfl⟩
      · refine ⟨Quotient.mk _ p, Quotient.sound ?_⟩
        rw [← (h.maps_new hp).1]
        exact circleSetoid_right _ _ _
      · refine ⟨Quotient.mk _ p, Quotient.sound ?_⟩
        have e' := circleSetoid_left h.mirror.flipPoint h.mirror.gluePoint (h.mirrored p)
        rw [(h.maps_new hp).2.2.2.1] at e'
        refine Setoid.trans' _ ?_ e'
        rw [← (h.maps_new hp).1]
        exact circleSetoid_right _ _ _

/-- The classes of the mirrored arcs. -/
def turnSetoid : Setoid {p : Point T.count // p.1 ∈ W} :=
  (circleSetoid T.arc id).comap Subtype.val

/-- Old sides or polygons stay, and a new one comes with each mirrored arc. -/
theorem numCircles_add_turns (k : Perm (Point T.mirrorCount)) (k₁ : Perm (Point T.count))
    (new : Point T.mirrorCount → Prop)
    (hk : ∀ q, circleSetoid T.arc k₁ (h.source q) (h.source (k q)))
    (hk₁ : ∀ p, circleSetoid h.mirror.arc k (T.mirrorPoint p) (T.mirrorPoint (k₁ p)))
    (hnew : ∀ q, new (k q) ↔ new q) (hsrc : ∀ q, new q → h.source (k q) = h.source q)
    (harc : ∀ q, new (h.mirror.arc q) ↔ new q)
    (hcop : ∀ p : Point T.count, p.1 ∈ W → new (h.copied p))
    (hold : ∀ p, ¬ new (T.mirrorPoint p))
    (hin : ∀ q, new q → ∃ p : Point T.count, p.1 ∈ W ∧
      circleSetoid h.mirror.arc k q (h.copied p))
    (hout : ∀ q, ¬ new q → ∃ b, circleSetoid h.mirror.arc k q (T.mirrorPoint b)) :
    numCircles h.mirror.arc k = numCircles T.arc k₁ +
      Nat.card (Quotient (turnSetoid (T := T))) := by
  classical
  set s := circleSetoid h.mirror.arc k
  let key : Point T.mirrorCount → Option (Quotient (circleSetoid T.arc id)) := fun q =>
    if new q then some (Quotient.mk _ (h.source q)) else none
  have hkey : s ≤ Setoid.ker key := circleSetoid_le
    (fun q => by
      show key q = key (h.mirror.arc q)
      by_cases hq : new q
      · simp only [key, if_pos hq, if_pos ((harc q).2 hq), h.source_arc]
        exact congrArg some (Quotient.sound (circleSetoid_left _ _ _))
      · simp only [key, if_neg hq, if_neg fun e => hq ((harc q).1 e)])
    (fun q => by
      show key q = key (k q)
      by_cases hq : new q
      · simp only [key, if_pos hq, if_pos ((hnew q).2 hq), hsrc q hq]
      · simp only [key, if_neg hq, if_neg fun e => hq ((hnew q).1 e)])
  have hle : s ≤ (circleSetoid T.arc k₁).comap h.source := circleSetoid_le
    (fun q => by
      rw [Setoid.comap_rel, h.source_arc]
      exact circleSetoid_left _ _ _) hk
  have hr : circleSetoid T.arc k₁ ≤ s.comap T.mirrorPoint := circleSetoid_le
    (fun p => by
      rw [Setoid.comap_rel, ← h.arc_point]
      exact circleSetoid_left _ _ _) hk₁
  rw [numCircles, numCircles, card_quotient_eq_add_off s (circleSetoid T.arc k₁) T.mirrorPoint
    (h.setoid_iff hle hr)]
  congr 1
  have hcop' : ∀ p : {p : Point T.count // p.1 ∈ W}, ∀ b,
      ¬ s (h.copied p.1) (T.mirrorPoint b) := fun p b e => by
    have := hkey e
    simp only [Setoid.ker_def, key, if_pos (hcop _ p.2), if_neg (hold b)] at this
    cases this
  have hcong : ∀ a b : Point T.count, circleSetoid T.arc id a b →
      (a.1 ∈ W ↔ b.1 ∈ W) ∧ (a.1 ∈ W → s (h.copied a) (h.copied b)) := by
    intro a b e
    induction e with
    | rel a b e =>
      rcases e with rfl | rfl
      · refine ⟨⟨fun ha => h.arc_mem ha, fun hb => ?_⟩, fun ha => ?_⟩
        · have := h.arc_mem hb
          rwa [T.arc_arc] at this
        · rw [← h.arcMirror_copied ha]
          exact circleSetoid_left _ _ _
      · exact ⟨Iff.rfl, fun _ => s.refl' _⟩
    | refl a => exact ⟨Iff.rfl, fun _ => s.refl' _⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb => s.symm' (ih.2 (ih.1.2 hb))⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha => s.trans' (ih.2 ha) (ih'.2 (ih.1.1 ha))⟩
  refine (Nat.card_eq_of_bijective (Quotient.map
    (fun p : {p : Point T.count // p.1 ∈ W} =>
      (⟨h.copied p.1, hcop' p⟩ : {q // ∀ b, ¬ s q (T.mirrorPoint b)}))
    fun p u e => (hcong p.1 u.1 e).2 p.2) ⟨fun x y e => ?_, fun x => ?_⟩).symm
  · induction x using Quotient.inductionOn with
    | h p => induction y using Quotient.inductionOn with
      | h u =>
        have := hkey (Quotient.exact e :)
        simp only [Setoid.ker_def, key, if_pos (hcop _ p.2), if_pos (hcop _ u.2),
          h.source_copied p.2, h.source_copied u.2] at this
        exact Quotient.sound (Quotient.exact (Option.some.inj this) :)
  · induction x using Quotient.inductionOn with
    | h q =>
      by_cases hq : new q.1
      · obtain ⟨p, hp, e⟩ := hin q.1 hq
        exact ⟨Quotient.mk _ ⟨p, hp⟩, Quotient.sound (s.symm' e)⟩
      · obtain ⟨b, e⟩ := hout q.1 hq
        exact absurd e (q.2 b)

/-- A point on an edge missed before. -/
theorem count_arc_eq_zero_iff (q : Point T.mirrorCount) :
    T.count (h.mirror.arc q).1 = 0 ↔ T.count q.1 = 0 := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h₁ : (h.arcMirror (h.arcMirror q)).1 = (h.arcMirror q).1 := h.fst_arcMirror e
    rw [h.involutive_arcMirror q] at h₁
    exact (congrArg T.count h₁).trans e
  · exact (congrArg T.count (h.fst_arcMirror e)).trans e

omit h in
/-- An old point lies on an edge with points. -/
theorem count_point_ne (p : Point T.count) : T.count (T.mirrorPoint p).1 ≠ 0 :=
  Nat.ne_zero_of_lt p.2.2

/-- The new polygons are the discs between mirrored arcs and their copies. -/
theorem numCircles_arc_flip :
    numCircles h.mirror.arc h.mirror.flipPoint =
      numCircles T.arc T.flipPoint + Nat.card (Quotient (turnSetoid (T := T))) := by
  refine h.numCircles_add_turns _ _ (fun q => T.count q.1 = 0) (fun q => ?_) (fun p => ?_)
    (fun q => ?_) (fun q hq => ?_) h.count_arc_eq_zero_iff (fun p hp => ?_)
    (fun p => count_point_ne p) (fun q hq => ?_) fun q hq => ?_
  · rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.flipPoint_point, h.source_point, h.source_point]
      exact circleSetoid_right _ _ _
    · rw [(h.maps_new hp).2.2.2.1, h.source_copied hp, h.source_mirrored hp]
    · rw [(h.maps_new hp).2.2.2.2, h.source_copied hp, h.source_mirrored hp]
  · rw [← h.flipPoint_point]
    exact circleSetoid_right _ _ _
  · show T.count (h.mirror.flipPoint q).1 = 0 ↔ _
    rw [fst_flipPoint]
    exact (Eq.congr_left (T.count_flip q.1))
  · rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact absurd hq (count_point_ne p)
    · rw [(h.maps_new hp).2.2.2.1, h.source_copied hp, h.source_mirrored hp]
    · rw [(h.maps_new hp).2.2.2.2, h.source_copied hp, h.source_mirrored hp]
  · exact (h.mirrored_spec hp).2.2.2.2.2.1
  · rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact absurd hq (count_point_ne p)
    · exact ⟨p, hp, (h.maps_new hp).2.2.2.1 ▸ circleSetoid_right _ _ _⟩
    · exact ⟨p, hp, Setoid.refl' _ _⟩
  · obtain ⟨p, hp⟩ := h.exists_point hq
    exact ⟨p, hp ▸ Setoid.refl' _ _⟩

/-- The new sides are the copies of the mirrored arcs. -/
theorem numCircles_arc_glue :
    numCircles h.mirror.arc h.mirror.gluePoint =
      numCircles T.arc T.gluePoint + Nat.card (Quotient (turnSetoid (T := T))) := by
  have hsame : ∀ q : Point T.mirrorCount, T.count q.1 = 0 → q.1 ∉ W →
      h.mirror.gluePoint q = q := by
    intro q hq hW'
    rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact absurd hq (count_point_ne p)
    · exact absurd ((h.mirrored_spec hp).1 ▸ hW.glue_mem _ hp) hW'
    · exact (h.maps_new hp).2.2.1
  refine h.numCircles_add_turns _ _ (fun q => T.count q.1 = 0 ∧ q.1 ∉ W) (fun q => ?_) (fun p => ?_)
    (fun q => ?_) (fun q hq => ?_) (fun q => ?_) (fun p hp => ?_)
    (fun p e => count_point_ne p e.1) (fun q hq => ?_) fun q hq => ?_
  · rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · by_cases hp : p.1 ∈ W
      · rw [(h.maps_new hp).1, h.source_mirrored hp, h.source_point]
      · rw [h.gluePoint_point hp, h.source_point, h.source_point]
        exact circleSetoid_right _ _ _
    · rw [(h.maps_new hp).2.1, h.source_point, h.source_mirrored hp]
    · rw [(h.maps_new hp).2.2.1]
  · by_cases hp : p.1 ∈ W
    · rw [gluePoint_eq_self_of_mem hp]
    · rw [← h.gluePoint_point hp]
      exact circleSetoid_right _ _ _
  · refine ⟨fun e => ?_, fun e => by rw [hsame q e.1 e.2]; exact e⟩
    have := hsame _ e.1 e.2
    rw [h.mirror.gluePoint_gluePoint] at this
    exact this.symm ▸ e
  · rw [hsame q hq.1 hq.2]
  · constructor <;> rintro ⟨e, e'⟩
    · have ez := (h.count_arc_eq_zero_iff q).1 e
      exact ⟨ez, (h.fst_arcMirror ez) ▸ e'⟩
    · exact ⟨(h.count_arc_eq_zero_iff q).2 e, (h.fst_arcMirror e).symm ▸ e'⟩
  · exact (h.mirrored_spec hp).2.2.2.2.2
  · rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact absurd hq.1 (count_point_ne p)
    · exact absurd ((h.mirrored_spec hp).1 ▸ hW.glue_mem _ hp) hq.2
    · exact ⟨p, hp, Setoid.refl' _ _⟩
  · rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨p, Setoid.refl' _ _⟩
    · exact ⟨p, (h.maps_new hp).2.1 ▸ circleSetoid_right _ _ _⟩
    · exact absurd (h.mirrored_spec hp).2.2.2.2.2 hq

/-- **The mirror of a disc is a disc.** -/
theorem isDisc_mirror (hT : T.IsDisc) : h.mirror.IsDisc := by
  obtain ⟨hc, hχ, p₀, hp₀⟩ := hT
  let step : Point T.mirrorCount → Point T.mirrorCount → Prop := fun x y =>
    y = h.mirror.arc x ∨ y = h.mirror.flipPoint x ∨ y = h.mirror.gluePoint x
  have hup : ∀ q, Relation.EqvGen step (T.mirrorPoint (h.source q)) q := by
    intro q
    rcases h.eq_cases q with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.source_point]
      exact Relation.EqvGen.refl _
    · rw [h.source_mirrored hp]
      exact Relation.EqvGen.rel _ _ (.inr (.inr (h.maps_new hp).1.symm))
    · rw [h.source_copied hp]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (.inr (.inr (h.maps_new hp).1.symm)))
        (Relation.EqvGen.rel _ _ (.inr (.inl (h.maps_new hp).2.2.2.1.symm)))
  have hmap : ∀ a b : Point T.count,
      Relation.EqvGen (fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x) a b →
        Relation.EqvGen step (T.mirrorPoint a) (T.mirrorPoint b) := by
    intro a b e
    induction e with
    | rel a b e =>
      rcases e with rfl | rfl | rfl
      · exact Relation.EqvGen.rel _ _ (.inl (h.arc_point a).symm)
      · exact Relation.EqvGen.rel _ _ (.inr (.inl (h.flipPoint_point a).symm))
      · by_cases ha : a.1 ∈ W
        · rw [gluePoint_eq_self_of_mem ha]
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (.inr (.inr (h.gluePoint_point ha).symm))
    | refl a => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  refine ⟨fun a b => (hup a).symm _ _ |>.trans _ _ _
    ((hmap _ _ (hc _ _)).trans _ _ _ (hup b)), ?_, ?_⟩
  · rw [← hχ, eulerChar, eulerChar, h.numCircles_flip_glue, h.numCircles_arc_glue,
      h.numCircles_arc_flip]
    push_cast
    ring
  · by_cases hp : p₀.1 ∈ W
    · exact ⟨h.copied p₀, by
        rw [(h.mirrored_spec hp).2.2.2.1]
        exact (h.outer p₀.1 hp (Nat.ne_zero_of_lt p₀.2.2)).2⟩
    · exact ⟨T.mirrorPoint p₀, (kind_unglue_of_not_mem hW hp).symm.trans hp₀⟩

/-- **Crossings of the mirror**: at most those of the first pattern at the old marks. -/
theorem two_mul_crossings_mirror_le :
    2 * h.mirror.crossings ≤
      ∑ d : Fin C.size with C.mark d ∧ C.unglueKind W d = .lake, T.count d := by
  classical
  refine le_trans (Nat.mul_div_le _ 2) ?_
  show ∑ d with C.mark d ∧ C.kind d = .lake, T.mirrorCount d ≤ _
  have hsplit : ∀ d : Fin C.size, C.mark d ∧ C.kind d = .lake → d ∉ W := fun d hd e => by
    have := hW.kind d e
    rw [hd.2] at this
    cases this
  have hlake : ∀ d : Fin C.size, C.mark d ∧ C.kind d = .lake →
      T.mirrorCount d = T.count d +
        (if C.flip d ∈ W then T.count (C.glue (C.flip d)) else 0) := fun d hd => by
    simp only [mirrorCount, if_neg (hsplit d hd), Nat.add_zero]
  rw [Finset.sum_congr rfl fun d hd => hlake d (Finset.mem_filter.1 hd).2]
  have key : ∀ c : Fin C.size → ℕ,
      (∑ d with C.mark d ∧ C.kind d = .lake,
          (c d + if C.flip d ∈ W then c (C.glue (C.flip d)) else 0)) ≤
        ∑ d with C.mark d ∧ C.unglueKind W d = .lake, c d := fun c => ?_
  · exact key T.count
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun d : Fin C.size => C.mark d ∧ C.unglueKind W d = .lake)
      (fun d => d ∉ W)]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset fun d hd => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨⟨hd.1, (kind_unglue_of_not_mem hW (hsplit d hd)).trans hd.2⟩, hsplit d hd⟩
  · rw [← Finset.sum_filter, ← Finset.sum_image (g := fun d => C.glue (C.flip d))
      fun a _ b _ e => C.flip.injective (C.glue.injective e)]
    refine Finset.sum_le_sum_of_subset fun d hd => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨e, ⟨he, hf⟩, rfl⟩ := hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact ⟨⟨by rw [C.mark_glue, C.mark_flip]; exact he.1,
      kind_unglue_of_mem hW (hW.glue_mem _ hf)⟩, hW.glue_mem _ hf⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsMirrorable
