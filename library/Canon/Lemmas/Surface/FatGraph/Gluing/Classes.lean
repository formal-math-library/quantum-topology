/-
The classes of the points of the rectangles of a folding.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourLine
import Canon.Lemmas.Surface.FatGraph.Gluing.Data

/-!
# The classes of glued rectangle points

Two glued points are joined by one fold of short sides or one of long sides, up to turns, or
are joined to corners which one fold of long sides joins: at most one corner belongs to a node
of the short sides.

* `Surface.FatGraph.FatMap.Folding.related_iff`: the exact classes.
* `Surface.FatGraph.FatMap.Folding.samePoint_of_interior`: inner points are glued only by turns.
-/

noncomputable section

open Set Function

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

/-- A point of a short side. -/
def shortPt (p : G.Dart × ℝ) : RectPoint G :=
  (p.1, 0, p.2)

/-- A point of a long side. -/
def longPt (p : G.Dart × ℝ) : RectPoint G :=
  (p.1, p.2, 0)

namespace Rectangles

variable (R : g.Rectangles)

/-- The point of the rectangle of the reversed dart. -/
def turnPt (p : RectPoint G) : RectPoint G :=
  (G.τ p.1, R.len p.1 - p.2.1, R.wid p.1 - p.2.2)

/-- Equal up to a turn. -/
def SamePoint (a b : RectPoint G) : Prop :=
  b = a ∨ b = R.turnPt a

/-- Joined by one fold of short sides, up to turns. -/
def ShortJoined (a b : RectPoint G) : Prop :=
  ∃ p q : G.Dart × ℝ, p.2 ∈ Icc 0 (R.wid p.1) ∧ q.2 ∈ Icc 0 (R.wid q.1) ∧ R.cross.Rel p q ∧
    R.SamePoint (shortPt p) a ∧ R.SamePoint (shortPt q) b

/-- Joined by one fold of long sides, up to turns. -/
def LongJoined (a b : RectPoint G) : Prop :=
  ∃ p q : G.Dart × ℝ, p.2 ∈ Icc 0 (R.len p.1) ∧ q.2 ∈ Icc 0 (R.len q.1) ∧ R.along.Rel p q ∧
    R.SamePoint (longPt p) a ∧ R.SamePoint (longPt q) b

/-- Joined to the corner of a dart by one fold. -/
def AtCorner (a : RectPoint G) (c : G.Dart) : Prop :=
  R.ShortJoined a (shortPt (c, 0)) ∨ R.LongJoined a (longPt (c, 0))

theorem wid_pos (d : G.Dart) : 0 < R.wid d :=
  R.isLength_wid.1 d

theorem len_pos (d : G.Dart) : 0 < R.len d :=
  R.isLength_len.1 d

theorem turnPt_turnPt (p : RectPoint G) : R.turnPt (R.turnPt p) = p := by
  simp [turnPt, G.τ_τ, R.isLength_len.2, R.isLength_wid.2]

theorem inRect_turnPt {p : RectPoint G} (hp : R.InRect p) : R.InRect (R.turnPt p) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [InRect, turnPt, R.isLength_len.2, R.isLength_wid.2, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {R}

theorem SamePoint.symm {a b : RectPoint G} (h : R.SamePoint a b) : R.SamePoint b a :=
  h.imp Eq.symm fun e => by rw [e, R.turnPt_turnPt]

theorem SamePoint.trans {a b c : RectPoint G} (h : R.SamePoint a b) (h' : R.SamePoint b c) :
    R.SamePoint a c := by
  rcases h with rfl | rfl
  · exact h'
  · rcases h' with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (R.turnPt_turnPt a)

theorem SamePoint.inRect {a b : RectPoint G} (h : R.SamePoint a b) (ha : R.InRect a) :
    R.InRect b := by
  rcases h with rfl | rfl
  exacts [ha, R.inRect_turnPt ha]

theorem inRect_shortPt {p : G.Dart × ℝ} (hp : p.2 ∈ Icc 0 (R.wid p.1)) :
    R.InRect (shortPt p) :=
  ⟨⟨le_rfl, (R.len_pos p.1).le⟩, hp⟩

theorem inRect_longPt {p : G.Dart × ℝ} (hp : p.2 ∈ Icc 0 (R.len p.1)) :
    R.InRect (longPt p) :=
  ⟨hp, ⟨le_rfl, (R.wid_pos p.1).le⟩⟩

theorem SamePoint.related {a b : RectPoint G} (h : R.SamePoint a b) (ha : R.InRect a) :
    R.Related a b := by
  rcases h with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Glued.turn a.1 a.2.1 a.2.2 ha)

theorem ShortJoined.symm {a b : RectPoint G} (h : R.ShortJoined a b) : R.ShortJoined b a :=
  let ⟨p, q, hp, hq, h, ha, hb⟩ := h
  ⟨q, p, hq, hp, Or.symm h, hb, ha⟩

theorem LongJoined.symm {a b : RectPoint G} (h : R.LongJoined a b) : R.LongJoined b a :=
  let ⟨p, q, hp, hq, h, ha, hb⟩ := h
  ⟨q, p, hq, hp, Or.symm h, hb, ha⟩

theorem ShortJoined.related {a b : RectPoint G} (h : R.ShortJoined a b) : R.Related a b := by
  obtain ⟨p, q, hp, hq, h, ha, hb⟩ := h
  exact .trans _ _ _ (.symm _ _ (ha.related (inRect_shortPt hp)))
    (.trans _ _ _ (.rel _ _ (Glued.short p.1 q.1 p.2 q.2 hp hq h))
      (hb.related (inRect_shortPt hq)))

theorem LongJoined.related {a b : RectPoint G} (h : R.LongJoined a b) : R.Related a b := by
  obtain ⟨p, q, hp, hq, h, ha, hb⟩ := h
  exact .trans _ _ _ (.symm _ _ (ha.related (inRect_longPt hp)))
    (.trans _ _ _ (.rel _ _ (Glued.long p.1 q.1 p.2 q.2 hp hq h))
      (hb.related (inRect_longPt hq)))

/-- A short side is named in one way. -/
theorem shortPt_unique {a : RectPoint G} {p p' : G.Dart × ℝ} (h : R.SamePoint (shortPt p) a)
    (h' : R.SamePoint (shortPt p') a) : p = p' := by
  rcases h.trans h'.symm with e | e
  · simpa [shortPt, Prod.ext_iff] using e.symm
  · have := R.len_pos p.1
    have e' := congrArg (fun x => x.2.1) e
    simp [shortPt, turnPt] at e'
    linarith

/-- A long side is named in one way. -/
theorem longPt_unique {a : RectPoint G} {p p' : G.Dart × ℝ} (h : R.SamePoint (longPt p) a)
    (h' : R.SamePoint (longPt p') a) : p = p' := by
  rcases h.trans h'.symm with e | e
  · simpa [longPt, Prod.ext_iff] using e.symm
  · have := R.wid_pos p.1
    have e' := congrArg (fun x => x.2.2) e
    simp [longPt, turnPt] at e'
    linarith

theorem ShortJoined.trans {a b c : RectPoint G} (h : R.ShortJoined a b)
    (h' : R.ShortJoined b c) : R.ShortJoined a c := by
  obtain ⟨p, q, hp, hq, hpq, ha, hb⟩ := h
  obtain ⟨q', s, hq', hs, hqs, hb', hc⟩ := h'
  obtain rfl := shortPt_unique hb hb'
  exact ⟨p, s, hp, hs, R.cross.rel_trans R.wid_pos hp hq hs hpq hqs, ha, hc⟩

theorem LongJoined.trans {a b c : RectPoint G} (h : R.LongJoined a b) (h' : R.LongJoined b c) :
    R.LongJoined a c := by
  obtain ⟨p, q, hp, hq, hpq, ha, hb⟩ := h
  obtain ⟨q', s, hq', hs, hqs, hb', hc⟩ := h'
  obtain rfl := longPt_unique hb hb'
  exact ⟨p, s, hp, hs, R.along.rel_trans R.len_pos hp hq hs hpq hqs, ha, hc⟩

theorem ShortJoined.congr_right {a b c : RectPoint G} (h : R.ShortJoined a b)
    (h' : R.SamePoint b c) : R.ShortJoined a c :=
  let ⟨p, q, hp, hq, h, ha, hb⟩ := h
  ⟨p, q, hp, hq, h, ha, hb.trans h'⟩

theorem LongJoined.congr_right {a b c : RectPoint G} (h : R.LongJoined a b)
    (h' : R.SamePoint b c) : R.LongJoined a c :=
  let ⟨p, q, hp, hq, h, ha, hb⟩ := h
  ⟨p, q, hp, hq, h, ha, hb.trans h'⟩

theorem SamePoint.shortJoined {a : RectPoint G} {p : G.Dart × ℝ} (hp : p.2 ∈ Icc 0 (R.wid p.1))
    (h : R.SamePoint (shortPt p) a) : R.ShortJoined a (shortPt p) :=
  ⟨p, p, hp, hp, R.cross.rel_refl R.wid_pos hp, h, Or.inl rfl⟩

theorem SamePoint.longJoined {a : RectPoint G} {p : G.Dart × ℝ} (hp : p.2 ∈ Icc 0 (R.len p.1))
    (h : R.SamePoint (longPt p) a) : R.LongJoined a (longPt p) :=
  ⟨p, p, hp, hp, R.along.rel_refl R.len_pos hp, h, Or.inl rfl⟩

theorem nextPerm_apply (d : G.Dart) : G.nextPerm d = G.σ (G.τ d) :=
  rfl

theorem cross_rel_end (d : G.Dart) : R.cross.Rel (d, R.wid d) (G.σ d, 0) := by
  refine Or.inl ⟨1, by simp, by simp [arcSum], ?_, fun u hu hu' => ?_⟩
  · rw [R.cross.height_shift, zero_add]
  · simp [arcSum] at hu'
    rw [le_antisymm hu' hu]

theorem along_rel_end (d : G.Dart) : R.along.Rel (d, R.len d) (G.nextPerm d, 0) := by
  refine Or.inl ⟨1, by simp, by simp [arcSum], ?_, fun u hu hu' => ?_⟩
  · rw [R.along.height_shift, zero_add]
  · simp [arcSum] at hu'
    rw [le_antisymm hu' hu]

/-- A point of a short side and of a long side is a corner. -/
theorem exists_corner {a : RectPoint G} {p q : G.Dart × ℝ}
    (ha : R.SamePoint (shortPt p) a)
    (ha' : R.SamePoint (longPt q) a) :
    ∃ c, R.cross.Rel p (c, 0) ∧ R.along.Rel q (c, 0) := by
  rcases ha.trans ha'.symm with e | e
  · simp only [shortPt, longPt, Prod.ext_iff] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine ⟨p.1, ?_, ?_⟩
    · rw [show p = (p.1, 0) from Prod.ext rfl e3.symm]
      exact R.cross.rel_refl R.wid_pos ⟨le_rfl, (R.wid_pos _).le⟩
    · rw [show q = (p.1, 0) from Prod.ext e1 e2]
      exact R.along.rel_refl R.len_pos ⟨le_rfl, (R.len_pos _).le⟩
  · simp only [shortPt, longPt, turnPt, Prod.ext_iff, sub_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine ⟨G.σ p.1, ?_, ?_⟩
    · rw [show p = (p.1, R.wid p.1) from Prod.ext rfl (by linarith)]
      exact cross_rel_end _
    · rw [show q = (G.τ p.1, R.len (G.τ p.1)) from
        Prod.ext e1 (by rw [R.isLength_len.2]; exact e2)]
      have h := along_rel_end (R := R) (G.τ p.1)
      rwa [nextPerm_apply, G.τ_τ] at h

theorem AtCorner.related {a : RectPoint G} {c : G.Dart} (h : R.AtCorner a c) :
    R.Related a (c, 0, 0) :=
  h.elim ShortJoined.related LongJoined.related

end Rectangles

namespace Folding

open Rectangles

variable (R : g.Folding)

theorem atCorner_unique {a : RectPoint G} {c c' : G.Dart} (h : R.AtCorner a c)
    (h' : R.AtCorner a c') : R.along.Rel (c, 0) (c', 0) := by
  have hz : ∀ d, (0 : ℝ) ∈ Icc 0 (R.wid d) := fun d => ⟨le_rfl, (R.wid_pos d).le⟩
  have hz' : ∀ d, (0 : ℝ) ∈ Icc 0 (R.len d) := fun d => ⟨le_rfl, (R.len_pos d).le⟩
  have mixed : ∀ {c c' : G.Dart}, R.ShortJoined a (shortPt (c, 0)) →
      R.LongJoined a (longPt (c', 0)) → R.along.Rel (c, 0) (c', 0) := by
    intro c c' hs hl
    obtain ⟨p, q, hp, hq, hpq, ha, hb⟩ := hs
    obtain ⟨p', q', hp', hq', hpq', ha', hb'⟩ := hl
    obtain rfl := shortPt_unique hb (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
    obtain rfl := longPt_unique hb' (Or.inl rfl : R.SamePoint (longPt (c', 0)) _)
    obtain ⟨e, he, he'⟩ := exists_corner ha ha'
    obtain rfl : c = e := R.corner_unique c e (R.cross.rel_trans R.wid_pos (hz c) hp (hz e)
      (Or.symm hpq) he)
    exact R.along.rel_trans R.len_pos (hz' c) hp' (hz' c') (Or.symm he') hpq'
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨p, q, -, -, hpq, hb, hb'⟩ := h.symm.trans h'
    obtain rfl := shortPt_unique hb (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
    obtain rfl := shortPt_unique hb' (Or.inl rfl : R.SamePoint (shortPt (c', 0)) _)
    rw [R.corner_unique c c' hpq]
    exact R.along.rel_refl R.len_pos (hz' c')
  · exact mixed h h'
  · exact Or.symm (mixed h' h)
  · obtain ⟨p, q, -, -, hpq, hb, hb'⟩ := h.symm.trans h'
    obtain rfl := longPt_unique hb (Or.inl rfl : R.SamePoint (longPt (c, 0)) _)
    obtain rfl := longPt_unique hb' (Or.inl rfl : R.SamePoint (longPt (c', 0)) _)
    exact hpq

/-- Glued by corners which one fold of long sides joins. -/
def Linked (a b : RectPoint G) : Prop :=
  ∃ c c', R.AtCorner a c ∧ R.AtCorner b c' ∧ R.along.Rel (c, 0) (c', 0)

/-- The classes in closed form. -/
def Joined (a b : RectPoint G) : Prop :=
  R.SamePoint a b ∨ R.ShortJoined a b ∨ R.LongJoined a b ∨ R.Linked a b

variable {R}

theorem Joined.symm {a b : RectPoint G} (h : R.Joined a b) : R.Joined b a := by
  rcases h with h | h | h | ⟨c, c', h1, h2, h3⟩
  exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inl h.symm)),
    Or.inr (Or.inr (Or.inr ⟨c', c, h2, h1, Or.symm h3⟩))]

theorem Linked.congr_left {a a' b : RectPoint G} (hs : R.SamePoint a a') (h : R.Linked a b) :
    R.Linked a' b := by
  obtain ⟨c, c', h1, h2, h3⟩ := h
  exact ⟨c, c', h1.imp (fun h => (h.symm.congr_right hs).symm)
    fun h => (h.symm.congr_right hs).symm, h2, h3⟩

theorem Linked.shortJoined {a a' b : RectPoint G} (hs : R.ShortJoined a' a) (h : R.Linked a b) :
    R.Linked a' b := by
  obtain ⟨c, c', h1, h2, h3⟩ := h
  rcases h1 with h1 | h1
  · exact ⟨c, c', Or.inl (hs.trans h1), h2, h3⟩
  obtain ⟨p, q, hp, hq, -, -, hpa⟩ := id hs
  obtain ⟨p', q', hp', hq', -, hpa', -⟩ := id h1
  obtain ⟨e, he, -⟩ := exists_corner hpa hpa'
  have hz : ((e, (0 : ℝ)) : G.Dart × ℝ).2 ∈ Icc 0 (R.wid (e, (0 : ℝ)).1) :=
    ⟨le_rfl, (R.wid_pos _).le⟩
  have hae : R.ShortJoined a (shortPt (e, 0)) :=
    ⟨q, (e, 0), hq, hz, he, hpa, Or.inl rfl⟩
  exact ⟨e, c', Or.inl (hs.trans hae), h2,
    R.along.rel_trans R.len_pos ⟨le_rfl, (R.len_pos _).le⟩ ⟨le_rfl, (R.len_pos _).le⟩
      ⟨le_rfl, (R.len_pos _).le⟩ (R.atCorner_unique (Or.inl hae) (Or.inr h1)) h3⟩

theorem Linked.longJoined {a a' b : RectPoint G} (hs : R.LongJoined a' a) (h : R.Linked a b) :
    R.Linked a' b := by
  obtain ⟨c, c', h1, h2, h3⟩ := h
  rcases h1 with h1 | h1
  · obtain ⟨p, q, hp, hq, -, -, hpa⟩ := id hs
    obtain ⟨p', q', hp', hq', -, hpa', -⟩ := id h1
    obtain ⟨e, -, he⟩ := exists_corner hpa' hpa
    have hz : ((e, (0 : ℝ)) : G.Dart × ℝ).2 ∈ Icc 0 (R.len (e, (0 : ℝ)).1) :=
      ⟨le_rfl, (R.len_pos _).le⟩
    have hae : R.LongJoined a (longPt (e, 0)) :=
      ⟨q, (e, 0), hq, hz, he, hpa, Or.inl rfl⟩
    exact ⟨e, c', Or.inr (hs.trans hae), h2,
      R.along.rel_trans R.len_pos ⟨le_rfl, (R.len_pos _).le⟩ ⟨le_rfl, (R.len_pos _).le⟩
        ⟨le_rfl, (R.len_pos _).le⟩ (R.atCorner_unique (Or.inr hae) (Or.inl h1)) h3⟩
  · exact ⟨c, c', Or.inr (hs.trans h1), h2, h3⟩

theorem ShortJoined.linked_of_long {a b c : RectPoint G} (h : R.ShortJoined a b)
    (h' : R.LongJoined b c) : R.Linked a c := by
  obtain ⟨p, q, hp, hq, -, -, hpb⟩ := id h
  obtain ⟨p', q', hp', hq', -, hpb', -⟩ := id h'
  obtain ⟨e, he, he'⟩ := exists_corner hpb hpb'
  have hz : ((e, (0 : ℝ)) : G.Dart × ℝ).2 ∈ Icc 0 (R.wid (e, (0 : ℝ)).1) :=
    ⟨le_rfl, (R.wid_pos _).le⟩
  have hz' : ((e, (0 : ℝ)) : G.Dart × ℝ).2 ∈ Icc 0 (R.len (e, (0 : ℝ)).1) :=
    ⟨le_rfl, (R.len_pos _).le⟩
  exact ⟨e, e, Or.inl (h.trans ⟨q, (e, 0), hq, hz, he, hpb, Or.inl rfl⟩),
    Or.inr (h'.symm.trans ⟨p', (e, 0), hp', hz', he', hpb', Or.inl rfl⟩),
    R.along.rel_refl R.len_pos hz'⟩

theorem Linked.trans {a b c : RectPoint G} (h : R.Linked a b) (h' : R.Linked b c) :
    R.Linked a c := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := h
  obtain ⟨c₂', c₃, h2', h4, h5⟩ := h'
  have hz : ∀ d, (0 : ℝ) ∈ Icc 0 (R.len d) := fun d => ⟨le_rfl, (R.len_pos d).le⟩
  exact ⟨c₁, c₃, h1, h4, R.along.rel_trans R.len_pos (hz _) (hz _) (hz _)
    (R.along.rel_trans R.len_pos (hz _) (hz _) (hz _) h3 (R.atCorner_unique h2 h2')) h5⟩

theorem Joined.trans {a b c : RectPoint G} (h : R.Joined a b) (h' : R.Joined b c) :
    R.Joined a c := by
  have linked_left : ∀ {a b c : RectPoint G}, R.Joined a b → R.Linked b c → R.Linked a c := by
    intro a b c h h'
    rcases h with h | h | h | h
    exacts [h'.congr_left h.symm, h'.shortJoined h, h'.longJoined h, h.trans h']
  rcases h' with h' | h' | h' | h'
  · rcases h with h | h | h | ⟨c₁, c₂, h1, h2, h3⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr (Or.inl (h.congr_right h'))
    · exact Or.inr (Or.inr (Or.inl (h.congr_right h')))
    · exact Or.inr (Or.inr (Or.inr ⟨c₁, c₂, h1,
        h2.imp (fun k => (k.symm.congr_right h').symm) fun k => (k.symm.congr_right h').symm, h3⟩))
  · rcases h with h | h | h | ⟨c₁, c₂, h1, h2, h3⟩
    · exact Or.inr (Or.inl ((h'.symm.congr_right h.symm).symm))
    · exact Or.inr (Or.inl (h.trans h'))
    · obtain ⟨e, e', k1, k2, k3⟩ := ShortJoined.linked_of_long h'.symm h.symm
      exact Or.inr (Or.inr (Or.inr ⟨e', e, k2, k1, Or.symm k3⟩))
    · obtain ⟨e, e', k1, k2, k3⟩ :=
        Linked.shortJoined h'.symm ⟨c₂, c₁, h2, h1, Or.symm h3⟩
      exact Or.inr (Or.inr (Or.inr ⟨e', e, k2, k1, Or.symm k3⟩))
  · rcases h with h | h | h | ⟨c₁, c₂, h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inl ((h'.symm.congr_right h.symm).symm)))
    · exact Or.inr (Or.inr (Or.inr (ShortJoined.linked_of_long h h')))
    · exact Or.inr (Or.inr (Or.inl (h.trans h')))
    · obtain ⟨e, e', k1, k2, k3⟩ :=
        Linked.longJoined h'.symm ⟨c₂, c₁, h2, h1, Or.symm h3⟩
      exact Or.inr (Or.inr (Or.inr ⟨e', e, k2, k1, Or.symm k3⟩))
  · exact Or.inr (Or.inr (Or.inr (linked_left h h')))

variable (R)

/-- **The exact classes of the glued points.** -/
theorem related_iff {a b : RectPoint G} (ha : R.InRect a) : R.Related a b ↔ R.Joined a b := by
  constructor
  · intro h
    clear ha
    induction h with
    | rel x y hxy =>
      cases hxy with
      | turn d x y _ => exact Or.inl (Or.inr rfl)
      | short d d' t t' ht ht' h =>
        exact Or.inr (Or.inl ⟨(d, t), (d', t'), ht, ht', h, Or.inl rfl, Or.inl rfl⟩)
      | long d d' t t' ht ht' h =>
        exact Or.inr (Or.inr (Or.inl ⟨(d, t), (d', t'), ht, ht', h, Or.inl rfl, Or.inl rfl⟩))
    | refl x => exact Or.inl (Or.inl rfl)
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · rintro (h | h | h | ⟨c, c', h1, h2, h3⟩)
    · exact h.related ha
    · exact h.related
    · exact h.related
    · exact .trans _ _ _ h1.related (.trans _ _ _ (.rel _ _ (Glued.long c c' 0 0
        ⟨le_rfl, (R.len_pos _).le⟩ ⟨le_rfl, (R.len_pos _).le⟩ h3)) (.symm _ _ h2.related))

/-- An inner point of a rectangle is glued only to its turn. -/
theorem samePoint_of_interior {a b : RectPoint G} (h1 : a.2.1 ∈ Ioo 0 (R.len a.1))
    (h2 : a.2.2 ∈ Ioo 0 (R.wid a.1)) (h : R.Related a b) : R.SamePoint a b := by
  have hs : ∀ p, ¬ R.SamePoint (shortPt p) a := by
    rintro p (e | e)
    · exact h1.1.ne' (congrArg (fun x => x.2.1) e)
    · have := congrArg (fun x => x.2.1) e
      simp only [turnPt, shortPt, sub_zero] at this
      rw [e] at h1
      simp only [turnPt, shortPt, sub_zero, R.isLength_len.2] at h1
      linarith [h1.2]
  have hl : ∀ p, ¬ R.SamePoint (longPt p) a := by
    rintro p (e | e)
    · exact h2.1.ne' (congrArg (fun x => x.2.2) e)
    · rw [e] at h2
      simp only [turnPt, longPt, sub_zero, R.isLength_wid.2] at h2
      linarith [h2.2]
  rcases (R.related_iff ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩).1 h with
    h | ⟨p, q, -, -, -, ha, -⟩ | ⟨p, q, -, -, -, ha, -⟩ | ⟨c, c', hc, -, -⟩
  · exact h
  · exact absurd ha (hs p)
  · exact absurd ha (hl p)
  · rcases hc with ⟨p, q, -, -, -, ha, -⟩ | ⟨p, q, -, -, -, ha, -⟩
    · exact absurd ha (hs p)
    · exact absurd ha (hl p)

end Folding

end FatMap

end FatGraph

end Surface

end
