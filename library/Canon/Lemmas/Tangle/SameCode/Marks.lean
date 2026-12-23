/-
The frame of the double points of a tangle, its arcs being closed outside the box.
-/
import Canon.Lemmas.Diagram.Layout.Held.Layout
import Canon.Lemmas.Diagram.Layout.OfMarks
import Canon.Lemmas.Tangle.SameCode.Lift
import Canon.Tangle.Presents

/-!
# The frame of a tangle

The arcs of a tangle are closed to circles, of which the time runs modulo `1`; the part from `1 - δ`
to `1 + δ` lies outside the box and is held.  The double points of the plane diagram, the ends of
the held parts and a base point on every closed component without double points are the marks of a
frame.

## Main definitions and results

* `TangleB.Place`, `TangleB.SamePlace`, `TangleB.circlePoint`: the points of the components.
* `TangleB.AreMarks`: the double points can be marks.
* `TangleB.AreMarks.frame`, `TangleB.AreMarks.ghosts`: the frame and its held arcs.
* `TangleB.AreMarks.mem_held_iff`: the held part.
-/

open Set Diagram Diagram.Layout

noncomputable section

namespace TangleB

variable {k l : ℕ} {Γ : Type}

/-- A component of a tangle with a parameter on it. -/
abbrev Place (k l : ℕ) : Type := (Fin k ⊕ Fin l) × ℝ

/-- Two places are the same point of the components. -/
def SamePlace (u v : Place k l) : Prop := u.1 = v.1 ∧ SameParam u.1 u.2 v.2

/-- A place on the circles to which the components are closed. -/
def circlePoint (u : Place k l) : CirclePoint (k + l) := (circleOf u.1, 2 * Real.pi * u.2)

/-- Two places are one point of the circles when their components agree and their times differ by an
integer. -/
theorem samePoint_circlePoint_iff {u v : Place k l} :
    SamePoint (circlePoint u) (circlePoint v) ↔ u.1 = v.1 ∧ ∃ n : ℤ, u.2 - v.2 = n := by
  refine and_congr finSumFinEquiv.injective.eq_iff (exists_congr fun n => ?_)
  show 2 * Real.pi * u.2 - 2 * Real.pi * v.2 = n * (2 * Real.pi) ↔ _
  rw [← mul_sub, mul_comm (n : ℝ), mul_right_inj' Real.two_pi_pos.ne']

/-- Every point of the circles is a place, with a time from `r` on within one period. -/
theorem exists_circlePoint (r : ℝ) (x : CirclePoint (k + l)) :
    ∃ u : Place k l, u.2 ∈ Ico r (r + 1) ∧ SamePoint x (circlePoint u) := by
  obtain ⟨y, hy⟩ := (finSumFinEquiv (m := k) (n := l)).surjective x.1
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos (x.2 / (2 * Real.pi)) r
  rw [zsmul_one] at hn
  refine ⟨(y, x.2 / (2 * Real.pi) + n), hn, hy.symm, -n, ?_⟩
  have := Real.two_pi_pos.ne'
  simp only [circlePoint]
  push_cast
  field_simp
  ring

/-- The same place is the same point of the circles. -/
theorem SamePlace.samePoint {u v : Place k l} (h : SamePlace u v) :
    SamePoint (circlePoint u) (circlePoint v) := by
  refine samePoint_circlePoint_iff.2 ⟨h.1, ?_⟩
  obtain ⟨x, s⟩ := u
  obtain ⟨y, t⟩ := v
  obtain ⟨rfl, h⟩ := h
  rcases x with i | j
  · exact ⟨0, by rw [show s = t from h]; simp⟩
  · exact h

/-- Places with times strictly between `0` and `1` on the arcs are the same if they are one point of
the circles. -/
theorem samePlace_of_samePoint {u v : Place k l} (hu : ∀ i, u.1 = Sum.inl i → u.2 ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ i, v.1 = Sum.inl i → v.2 ∈ Ioo (0 : ℝ) 1)
    (h : SamePoint (circlePoint u) (circlePoint v)) : SamePlace u v := by
  obtain ⟨h1, n, hn⟩ := samePoint_circlePoint_iff.1 h
  obtain ⟨x, s⟩ := u
  obtain ⟨y, t⟩ := v
  obtain rfl : x = y := h1
  refine ⟨rfl, ?_⟩
  rcases x with i | j
  · have hs := hu i rfl
    have ht := hv i rfl
    simp only at hs ht hn
    have h3 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h4 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h5 : n = 0 := by
      have h3' : n < 1 := by exact_mod_cast h3
      have h4' : -1 < n := by exact_mod_cast h4
      omega
    rw [h5, Int.cast_zero] at hn
    exact sub_eq_zero.1 hn
  · exact ⟨n, hn⟩

/-- The marks: the branches of the double points, the ends of the held parts, and a base point on
every closed component without double points. -/
abbrev LayoutMark (upper lower : Γ → Place k l) : Type :=
  (Γ ⊕ Γ) ⊕ ((Fin k × Bool) ⊕ {j : Fin l // ∀ a, (Sum.elim upper lower a).1 ≠ Sum.inr j})

/-- The last mark on an arc of the tangle, at which a held part starts. -/
abbrev lastMark (upper lower : Γ → Place k l) (i : Fin k) : LayoutMark upper lower :=
  Sum.inr (Sum.inl (i, true))

/-- The place of a mark. -/
def markPlace (upper lower : Γ → Place k l) (δ : ℝ) : LayoutMark upper lower → Place k l :=
  Sum.elim (Sum.elim upper lower)
    (Sum.elim (fun e => (Sum.inl e.1, if e.2 then 1 - δ else δ)) fun j => (Sum.inr j.1, 0))

/-- The branches of the double points are different places, those on the arcs away from the ends. -/
structure AreMarks (upper lower : Γ → Place k l) (δ : ℝ) : Prop where
  /-- The end pieces have a positive length. -/
  pos : 0 < δ
  /-- The end pieces are short. -/
  lt : δ < 1 / 4
  /-- The branches are not on the end pieces. -/
  mid : ∀ a i, (Sum.elim upper lower a).1 = Sum.inl i → (Sum.elim upper lower a).2 ∈ Ioo δ (1 - δ)
  /-- The branches are different places. -/
  inj : ∀ a b, SamePlace (Sum.elim upper lower a) (Sum.elim upper lower b) → a = b

namespace AreMarks

variable {upper lower : Γ → Place k l} {δ : ℝ}

/-- The marks on an arc are not inside an end piece. -/
theorem markPlace_mem (h : AreMarks upper lower δ) (m : LayoutMark upper lower) {i : Fin k}
    (hi : (markPlace upper lower δ m).1 = Sum.inl i) :
    (markPlace upper lower δ m).2 ∈ Icc δ (1 - δ) := by
  have h1 := h.pos
  have h2 := h.lt
  rcases m with a | ⟨i', b⟩ | j
  · exact Ioo_subset_Icc_self (h.mid a i hi)
  · show (if b then 1 - δ else δ) ∈ Icc δ (1 - δ)
    split_ifs
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨le_rfl, by linarith⟩
  · cases hi

/-- Different marks are different points of the circles. -/
theorem eq_of_samePoint (h : AreMarks upper lower δ) (m m' : LayoutMark upper lower)
    (hs : SamePoint (circlePoint (markPlace upper lower δ m))
      (circlePoint (markPlace upper lower δ m'))) : m = m' := by
  have h1 := h.pos
  have h2 := h.lt
  have hs := samePlace_of_samePoint
    (fun i hi => ⟨h1.trans_le (h.markPlace_mem m hi).1, by linarith [(h.markPlace_mem m hi).2]⟩)
    (fun i hi => ⟨h1.trans_le (h.markPlace_mem m' hi).1, by linarith [(h.markPlace_mem m' hi).2]⟩)
      hs
  have hend : ∀ a (e : Fin k × Bool), ¬ SamePlace (Sum.elim upper lower a)
      (Sum.inl e.1, if e.2 then 1 - δ else δ) := by
    rintro a ⟨i, b⟩ ⟨hi, ht⟩
    have hm := h.mid a i hi
    simp only at hi ht
    rw [hi] at ht
    have ht : (Sum.elim upper lower a).2 = if b then 1 - δ else δ := ht
    rw [ht] at hm
    cases b
    · exact lt_irrefl _ hm.1
    · exact lt_irrefl _ hm.2
  have hsymm : ∀ {u v : Place k l}, SamePlace u v → SamePlace v u := by
    rintro ⟨x, s⟩ ⟨y, t⟩ ⟨rfl, ht⟩
    refine ⟨rfl, ?_⟩
    rcases x with i | j
    · exact Eq.symm (show s = t from ht)
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, s - t = n := ht
      exact ⟨-n, by push_cast; linarith⟩
  rcases m with a | e | j <;> rcases m' with a' | e' | j'
  · exact congrArg Sum.inl (h.inj a a' hs)
  · exact absurd hs (hend a e')
  · exact absurd hs.1 (j'.2 a)
  · exact absurd (hsymm hs) (hend a' e)
  · obtain ⟨i, b⟩ := e
    obtain ⟨i', b'⟩ := e'
    obtain ⟨hi, ht⟩ := hs
    obtain rfl : i = i' := Sum.inl_injective hi
    have ht : (if b then 1 - δ else δ) = if b' then 1 - δ else δ := ht
    cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at ht
    · rfl
    · linarith
    · linarith
    · rfl
  · cases hs.1
  · exact absurd hs.1.symm (j.2 a')
  · cases hs.1
  · exact congrArg (fun j => Sum.inr (Sum.inr j)) (Subtype.ext (Sum.inr_injective hs.1))

/-- There is a mark on every circle. -/
theorem exists_mark (upper lower : Γ → Place k l) (δ : ℝ) (n : Fin (k + l)) :
    ∃ m, (circlePoint (markPlace upper lower δ m)).1 = n := by
  obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := k) (n := l)).surjective n
  rcases x with i | j
  · exact ⟨Sum.inr (Sum.inl (i, false)), rfl⟩
  · by_cases hj : ∀ a, (Sum.elim upper lower a).1 ≠ Sum.inr j
    · exact ⟨Sum.inr (Sum.inr ⟨j, hj⟩), rfl⟩
    · push Not at hj
      obtain ⟨a, ha⟩ := hj
      exact ⟨Sum.inl a, congrArg finSumFinEquiv ha⟩

/-- The held part of an arc runs from its last mark to its first one. -/
theorem isGap_ghost (h : AreMarks upper lower δ) (i : Fin k) :
    IsGap (fun m => circlePoint (markPlace upper lower δ m)) (Sum.inr (Sum.inl (i, true)))
      (2 * Real.pi * (2 * δ)) := by
  have h1 := h.pos
  have h2 := h.lt
  have hpi := Real.two_pi_pos
  refine ⟨by positivity, by nlinarith, ⟨Sum.inr (Sum.inl (i, false)), rfl, -1, ?_⟩,
    fun θ hθ m hm => ?_⟩
  · simp [circlePoint, markPlace]
    ring
  · obtain ⟨hc, n, hn⟩ := hm
    have hi : (markPlace upper lower δ m).1 = Sum.inl i := finSumFinEquiv.injective hc
    have hmem := h.markPlace_mem m hi
    set t := (markPlace upper lower δ m).2
    have hn : 2 * Real.pi * t - (2 * Real.pi * (1 - δ) + θ) = n * (2 * Real.pi) := hn
    have e : θ = 2 * Real.pi * (t - (1 - δ) - n) := by linarith
    rw [e] at hθ
    have h3 : 0 < t - (1 - δ) - n := (mul_pos_iff_of_pos_left hpi).1 hθ.1
    have h4 : t - (1 - δ) - n < 2 * δ := lt_of_mul_lt_mul_left hθ.2 hpi.le
    have h5 : (n : ℝ) < 0 := by linarith [hmem.2]
    have h6 : (-1 : ℝ) < n := by linarith [hmem.1]
    have h5' : n < 0 := by exact_mod_cast h5
    have h6' : -1 < n := by exact_mod_cast h6
    omega

variable [Finite Γ]

/-- The frame of the marks. -/
def frame (h : AreMarks upper lower δ) (positive : Γ → Bool) : Frame (k + l) :=
  Frame.ofMarks (place := fun m => circlePoint (markPlace upper lower δ m))
    (gap := fun m => (exists_isGap _ m).choose) (fun m => (exists_isGap _ m).choose_spec)
    h.eq_of_samePoint (exists_mark upper lower δ) (over := fun c => Sum.inl (Sum.inl c))
    (under := fun c => Sum.inl (Sum.inr c))
    (by rintro (c | c) (c' | c') e <;> exact Sum.inl_injective e) positive

variable (h : AreMarks upper lower δ) (positive : Γ → Bool)

/-- The held arcs: one for each arc of the tangle, from its last mark to its first one. -/
def ghosts : Finset (h.frame positive).Arc :=
  Finset.univ.map ⟨lastMark upper lower, fun _ _ e =>
    congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective e))⟩

/-- The length of a held arc. -/
theorem stop_ghost (i : Fin k) :
    (h.frame positive).stop (lastMark upper lower i) = 2 * Real.pi * (1 + δ) := by
  have hu : ∀ {d : ℝ}, IsGap (fun m => circlePoint (markPlace upper lower δ m))
      (Sum.inr (Sum.inl (i, true))) d → d = 2 * Real.pi * (2 * δ) := by
    intro d hd
    have hg := h.isGap_ghost i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨b, hb⟩ := hd.exists_mark
      exact hg.free d ⟨hd.pos, hlt⟩ b hb
    · obtain ⟨b, hb⟩ := hg.exists_mark
      exact hd.free _ ⟨hg.pos, hlt⟩ b hb
  show 2 * Real.pi * (1 - δ) + (exists_isGap _ _).choose = _
  rw [hu (exists_isGap (fun m => circlePoint (markPlace upper lower δ m)) _).choose_spec]
  ring

/-- **The held part** consists of the times from `1 - δ` to `1 + δ` on the arcs. -/
theorem mem_held_iff {x : CirclePoint (k + l)} : x ∈ (h.frame positive).held (h.ghosts positive) ↔
    ∃ i, ∃ t ∈ Icc (1 - δ) (1 + δ), SamePoint x (circlePoint (Sum.inl i, t)) := by
  have hpi := Real.two_pi_pos
  have hstart : ∀ i, (h.frame positive).start (lastMark upper lower i) = 2 * Real.pi * (1 - δ) :=
    fun i => rfl
  constructor
  · rintro ⟨e, he, hc, n, hn⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 he
    have hn : x.2 + n * (2 * Real.pi) ∈ Icc ((h.frame positive).start (lastMark upper lower i))
      ((h.frame positive).stop (lastMark upper lower i)) := hn
    rw [hstart, h.stop_ghost] at hn
    refine ⟨i, (x.2 + n * (2 * Real.pi)) / (2 * Real.pi), ⟨?_, ?_⟩, hc, -n, ?_⟩
    · rw [le_div_iff₀ hpi]
      linarith [hn.1]
    · rw [div_le_iff₀ hpi]
      linarith [hn.2]
    · simp only [circlePoint]
      push_cast
      field_simp
      ring
  · rintro ⟨i, t, ht, hc, n, hn⟩
    refine ⟨lastMark upper lower i, Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩, hc, -n, ?_⟩
    rw [hstart, h.stop_ghost]
    have e : x.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi) = 2 * Real.pi * t := by
      simp only [circlePoint] at hn
      push_cast
      linarith
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_left ht.1 hpi.le, mul_le_mul_of_nonneg_left ht.2 hpi.le⟩

end AreMarks

end TangleB
