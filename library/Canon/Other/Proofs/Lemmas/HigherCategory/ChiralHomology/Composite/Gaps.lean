import Mathlib.Data.Finset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Systems of gaps

Separated windows in a line, one for each vertex of a simplex, and systems of closed gaps inside
the windows between two vertices. The open intervals between the gaps are boxes whose ends lie in
windows, so that their vertices are determined by their position, and systems of gaps are closed
under union.
-/

open Set

namespace Canon.Bordism

/-- Pairwise separated windows on the line, in increasing order. -/
structure CutWindows (k : ℕ) where
  /-- The left ends. -/
  lo : Fin (k + 1) → ℝ
  /-- The right ends. -/
  hi : Fin (k + 1) → ℝ
  lo_lt_hi : ∀ j, lo j < hi j
  separated : ∀ j j', j < j' → hi j < lo j'

namespace CutWindows

variable {k : ℕ} (W : CutWindows k) (a b : Fin (k + 1))

/-- The window at a vertex between `a` and `b`: closed on the sides at which it is the first or
the last one. -/
def window (j : Fin (k + 1)) : Set ℝ :=
  {x | a ≤ j ∧ j ≤ b ∧ W.lo j ≤ x ∧ x ≤ W.hi j ∧ (a < j → W.lo j < x) ∧ (j < b → x < W.hi j)}

variable {W a b}

theorem eq_of_mem_window {j j' : Fin (k + 1)} {x : ℝ} (h : x ∈ W.window a b j)
    (h' : x ∈ W.window a b j') : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [W.separated _ _ hlt, h.2.2.2.1, h'.2.2.1]
  · linarith [W.separated _ _ hlt, h'.2.2.2.1, h.2.2.1]

theorem le_of_mem_window_of_le {j j' : Fin (k + 1)} {x y : ℝ} (h : x ∈ W.window a b j)
    (h' : y ∈ W.window a b j') (hxy : x ≤ y) : j ≤ j' := by
  by_contra hne
  linarith [W.separated _ _ (not_le.1 hne), h'.2.2.2.1, h.2.2.1]

theorem lt_of_mem_window_of_lt {j j' : Fin (k + 1)} {x y : ℝ} (h : x ∈ W.window a b j)
    (h' : y ∈ W.window a b j') (hj : j < j') : x < y := by
  linarith [W.separated _ _ hj, h.2.2.2.1, h'.2.2.1]

theorem mem_Icc_of_mem_window {j : Fin (k + 1)} {x : ℝ} (h : x ∈ W.window a b j) :
    x ∈ Icc (W.lo a) (W.hi b) := by
  refine ⟨?_, ?_⟩
  · rcases h.1.eq_or_lt with rfl | hlt
    · exact h.2.2.1
    · linarith [W.separated _ _ hlt, W.lo_lt_hi a, h.2.2.1]
  · rcases h.2.1.eq_or_lt with rfl | hlt
    · exact h.2.2.2.1
    · linarith [W.separated _ _ hlt, W.lo_lt_hi b, h.2.2.2.1]

end CutWindows

variable {k : ℕ}

/-- A system of gaps between the vertices `a` and `b`: finitely many closed intervals inside the
windows, containing the two outer ends and meeting each window in between. -/
@[ext]
structure GapSystem (W : CutWindows k) (a b : Fin (k + 1)) where
  /-- The union of the gaps. -/
  gaps : Set ℝ
  exists_intervals : ∃ s : Finset (ℝ × ℝ), gaps = ⋃ p ∈ s, Icc p.1 p.2
  subset_windows : ∀ x ∈ gaps, ∃ j, x ∈ W.window a b j
  lo_mem : W.lo a ∈ gaps
  hi_mem : W.hi b ∈ gaps
  meets : ∀ j, a ≤ j → j ≤ b → ∃ x ∈ gaps, x ∈ W.window a b j

namespace GapSystem

variable {W : CutWindows k} {a b : Fin (k + 1)} (X Y : GapSystem W a b)

theorem isClosed_gaps : IsClosed X.gaps := by
  obtain ⟨s, hs⟩ := X.exists_intervals
  rw [hs]
  exact isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc

/-- The vertex whose window contains a point of the gaps. -/
noncomputable def label {x : ℝ} (hx : x ∈ X.gaps) : Fin (k + 1) :=
  (X.subset_windows x hx).choose

theorem mem_window_label {x : ℝ} (hx : x ∈ X.gaps) : x ∈ W.window a b (X.label hx) :=
  (X.subset_windows x hx).choose_spec

theorem label_eq {x : ℝ} (hx : x ∈ X.gaps) {j : Fin (k + 1)} (h : x ∈ W.window a b j) :
    X.label hx = j :=
  CutWindows.eq_of_mem_window (X.mem_window_label hx) h

theorem mem_Icc {x : ℝ} (hx : x ∈ X.gaps) : x ∈ Icc (W.lo a) (W.hi b) :=
  CutWindows.mem_Icc_of_mem_window (X.mem_window_label hx)

/-- Points joined inside the gaps have the same label. -/
theorem label_eq_label {x y : ℝ} (hx : x ∈ X.gaps) (hy : y ∈ X.gaps) (hxy : x ≤ y)
    (h : Icc x y ⊆ X.gaps) : X.label hx = X.label hy := by
  by_contra hne
  have hj : X.label hx < X.label hy :=
    lt_of_le_of_ne (CutWindows.le_of_mem_window_of_le (X.mem_window_label hx)
      (X.mem_window_label hy) hxy) hne
  have h₁ := X.mem_window_label hx
  have h₂ := X.mem_window_label hy
  let i : Fin (k + 1) := ⟨X.label hx + 1,
    Nat.lt_of_le_of_lt (Fin.lt_def.1 hj) (X.label hy).2⟩
  have hi : X.label hx < i := Fin.lt_def.2 (Nat.lt_succ_self _)
  have hs := W.separated _ _ hi
  have hiy : W.lo i ≤ W.lo (X.label hy) := by
    rcases (Fin.le_def.2 (Fin.lt_def.1 hj) : i ≤ X.label hy).eq_or_lt with he | hlt
    · rw [he]
    · linarith [W.separated _ _ hlt, W.lo_lt_hi i]
  let z := (W.hi (X.label hx) + W.lo i) / 2
  have hz : z ∈ X.gaps := h ⟨by simp only [z]; linarith [h₁.2.2.2.1],
    by simp only [z]; linarith [h₂.2.2.1]⟩
  obtain ⟨j, hzj⟩ := X.subset_windows z hz
  have hlo := hzj.2.2.1
  have hhi := hzj.2.2.2.1
  simp only [z] at hlo hhi
  rcases le_or_gt j (X.label hx) with hle | hgt
  · rcases hle.eq_or_lt with rfl | hlt
    · linarith
    · linarith [W.separated _ _ hlt, W.lo_lt_hi (X.label hx)]
  · rcases (Fin.le_def.2 (Fin.lt_def.1 hgt) : i ≤ j).eq_or_lt with he | hlt
    · rw [← he] at hlo
      linarith
    · linarith [W.separated _ _ hlt, W.lo_lt_hi i]

/-! ### The boxes between the gaps -/

/-- The left ends of the boxes: the points of the gaps followed by points outside them. -/
def leftEnds : Set ℝ :=
  {x | x ∈ X.gaps ∧ x < W.hi b ∧ ∃ y, x < y ∧ Disjoint (Ioo x y) X.gaps}

theorem finite_leftEnds : X.leftEnds.Finite := by
  obtain ⟨s, hs⟩ := X.exists_intervals
  refine (s.image Prod.snd).finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs ▸ hx.1 : x ∈ ⋃ p ∈ s, Icc p.1 p.2)
  obtain ⟨y, hxy, hd⟩ := hx.2.2
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp,
      (hxp.2.eq_or_lt.resolve_right fun hlt ↦ ?_).symm⟩)
  have hm : (x + min y p.2) / 2 ∈ Ioo x y ∧ (x + min y p.2) / 2 ∈ Icc p.1 p.2 := ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Set.disjoint_left.1 hd hm.1 (hs ▸ mem_iUnion₂.2 ⟨p, hp, hm.2⟩)
  · linarith [lt_min hxy hlt]
  · linarith [min_le_left y p.2]
  · linarith [lt_min hxy hlt, hxp.1]
  · linarith [lt_min hxy hlt, min_le_right y p.2]

/-- The left ends as a finite set. -/
noncomputable def ends : Finset ℝ := X.finite_leftEnds.toFinset

theorem mem_ends {x : ℝ} : x ∈ X.ends ↔ x ∈ X.leftEnds :=
  X.finite_leftEnds.mem_toFinset

/-- The number of boxes. -/
noncomputable def len : ℕ := X.ends.card

/-- The left end of a box. -/
noncomputable def left (e : Fin X.len) : ℝ := X.ends.orderEmbOfFin rfl e

theorem left_mem (e : Fin X.len) : X.left e ∈ X.leftEnds :=
  X.mem_ends.1 (X.ends.orderEmbOfFin_mem rfl e)

theorem left_lt_left {e e' : Fin X.len} : X.left e < X.left e' ↔ e < e' :=
  (X.ends.orderEmbOfFin rfl).lt_iff_lt

theorem exists_left_eq {x : ℝ} (hx : x ∈ X.leftEnds) : ∃ e, X.left e = x :=
  ((congrArg (x ∈ ·) (X.ends.range_orderEmbOfFin rfl)).mpr (X.mem_ends.2 hx) :)

/-- The first point of the gaps after a given one. -/
noncomputable def next (x : ℝ) : ℝ := sInf (X.gaps ∩ Ioi x)

/-- The right end of a box. -/
noncomputable def right (e : Fin X.len) : ℝ := X.next (X.left e)

theorem bddBelow_next (x : ℝ) : BddBelow (X.gaps ∩ Ioi x) :=
  ⟨x, fun _ h ↦ le_of_lt h.2⟩

theorem next_le {x y : ℝ} (hy : y ∈ X.gaps) (hxy : x < y) : X.next x ≤ y :=
  csInf_le (X.bddBelow_next x) ⟨hy, hxy⟩

theorem right_mem (e : Fin X.len) : X.right e ∈ X.gaps ∧ X.left e < X.right e ∧
    Disjoint (Ioo (X.left e) (X.right e)) X.gaps := by
  obtain ⟨hg, hlt, y, hy, hd⟩ := X.left_mem e
  have hne : (X.gaps ∩ Ioi (X.left e)).Nonempty := ⟨W.hi b, X.hi_mem, hlt⟩
  have hge : ∀ z ∈ X.gaps ∩ Ioi (X.left e), y ≤ z := fun z hz ↦ not_lt.1 fun hzy ↦
    Set.disjoint_left.1 hd ⟨hz.2, hzy⟩ hz.1
  refine ⟨?_, hy.trans_le (le_csInf hne hge), Set.disjoint_left.2 fun z hz hzg ↦
    (not_lt.2 (X.next_le hzg hz.1)) hz.2⟩
  have : X.right e ∈ closure (X.gaps ∩ Ioi (X.left e)) :=
    csInf_mem_closure hne (X.bddBelow_next _)
  exact X.isClosed_gaps.closure_subset (closure_mono inter_subset_left this)

theorem right_le_left {e e' : Fin X.len} (h : e < e') : X.right e ≤ X.left e' :=
  X.next_le (X.left_mem e').1 (X.left_lt_left.2 h)

/-- Outside the gaps every point is in a box. -/
theorem exists_mem_box {y : ℝ} (hy : y ∈ Icc (W.lo a) (W.hi b)) (hyg : y ∉ X.gaps) :
    ∃ e, y ∈ Ioo (X.left e) (X.right e) := by
  have hne : (X.gaps ∩ Iic y).Nonempty := ⟨W.lo a, X.lo_mem, hy.1⟩
  have hbdd : BddAbove (X.gaps ∩ Iic y) := ⟨y, fun _ h ↦ h.2⟩
  have hm : sSup (X.gaps ∩ Iic y) ∈ X.gaps ∩ Iic y :=
    (X.isClosed_gaps.inter isClosed_Iic).csSup_mem hne hbdd
  have hlt : sSup (X.gaps ∩ Iic y) < y :=
    lt_of_le_of_ne hm.2 fun e ↦ hyg (e ▸ hm.1)
  have hd : Disjoint (Ioo (sSup (X.gaps ∩ Iic y)) y) X.gaps :=
    Set.disjoint_left.2 fun z hz hzg ↦ (not_le.2 hz.1) (le_csSup hbdd ⟨hzg, hz.2.le⟩)
  obtain ⟨e, he⟩ := X.exists_left_eq (x := sSup (X.gaps ∩ Iic y))
    ⟨hm.1, hlt.trans_le hy.2, y, hlt, hd⟩
  refine ⟨e, he ▸ hlt, ?_⟩
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with heq | hlt'
  · exact hyg (heq ▸ (X.right_mem e).1)
  · exact Set.disjoint_left.1 hd ⟨he ▸ (X.right_mem e).2.1, hlt'⟩ (X.right_mem e).1

/-- The boxes of a system are those of the points outside the gaps. -/
theorem exists_mem_box_iff {y : ℝ} (hy : y ∈ Icc (W.lo a) (W.hi b)) :
    (∃ e, y ∈ Ioo (X.left e) (X.right e)) ↔ y ∉ X.gaps :=
  ⟨fun ⟨e, he⟩ hyg ↦ Set.disjoint_left.1 (X.right_mem e).2.2 he hyg, X.exists_mem_box hy⟩

/-! ### Vertices -/

/-- The vertex at a point: the number of boxes starting before it. -/
noncomputable def vert (x : ℝ) : Fin (X.len + 1) :=
  ⟨(Finset.univ.filter fun e ↦ X.left e < x).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem lt_vert_iff {x : ℝ} (e : Fin X.len) : (e : ℕ) < X.vert x ↔ X.left e < x := by
  show (e : ℕ) < (Finset.univ.filter fun e ↦ X.left e < x).card ↔ _
  constructor
  · intro h
    by_contra hle
    have hsub : (Finset.univ.filter fun d ↦ X.left d < x) ⊆ Finset.Iio e := fun d hd ↦
      Finset.mem_Iio.2 (X.left_lt_left.1 ((Finset.mem_filter.1 hd).2.trans_le (not_lt.1 hle)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic e ⊆ Finset.univ.filter fun d ↦ X.left d < x := fun d hd ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt
        ((X.ends.orderEmbOfFin rfl).monotone (Finset.mem_Iic.1 hd)) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

theorem vert_mono : Monotone X.vert := fun x y h ↦ by
  show (Finset.univ.filter fun e ↦ X.left e < x).card ≤
    (Finset.univ.filter fun e ↦ X.left e < y).card
  refine Finset.card_le_card fun e he ↦ ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.trans_le h⟩

theorem vert_eq {x : ℝ} {v : Fin (X.len + 1)} (h : ∀ e : Fin X.len, X.left e < x ↔ (e : ℕ) < v) :
    X.vert x = v := by
  refine Fin.ext (Nat.le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_))
  · have hv : (v : ℕ) < X.len := lt_of_lt_of_le hlt (Nat.le_of_lt_succ (X.vert x).2)
    exact lt_irrefl _ ((h ⟨v, hv⟩).1 ((X.lt_vert_iff ⟨v, hv⟩).1 hlt))
  · have hv : (X.vert x : ℕ) < X.len := lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.2)
    exact lt_irrefl _ ((X.lt_vert_iff ⟨X.vert x, hv⟩).2 ((h ⟨X.vert x, hv⟩).2 hlt))

theorem vert_left (e : Fin X.len) : X.vert (X.left e) = e.castSucc :=
  X.vert_eq fun _ ↦ X.left_lt_left

theorem vert_right (e : Fin X.len) : X.vert (X.right e) = e.succ := by
  refine X.vert_eq fun d ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle
    have hed : e < d := Fin.lt_def.2 (by simpa [Nat.succ_le_iff] using not_lt.1 hle)
    exact (not_lt.2 (X.right_le_left hed)) h
  · exact lt_of_le_of_lt ((X.ends.orderEmbOfFin rfl).monotone
      (Fin.le_def.2 (Nat.lt_succ_iff.1 (by simpa using h)))) (X.right_mem e).2.1

theorem vert_lo : X.vert (W.lo a) = 0 :=
  X.vert_eq fun e ↦ ⟨fun h ↦ absurd h (not_lt.2 (X.mem_Icc (X.left_mem e).1).1),
    fun h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem vert_hi : X.vert (W.hi b) = Fin.last X.len :=
  X.vert_eq fun e ↦ ⟨fun _ ↦ e.2, fun _ ↦ (X.left_mem e).2.1⟩

theorem Icc_subset_of_vert_eq {x y : ℝ} (hx : x ∈ X.gaps) (hy : y ∈ X.gaps)
    (h : X.vert x = X.vert y) : Icc x y ⊆ X.gaps := fun z hz ↦ by
  by_contra hzg
  obtain ⟨e, hl, hr⟩ := X.exists_mem_box
    ⟨(X.mem_Icc hx).1.trans hz.1, hz.2.trans (X.mem_Icc hy).2⟩ hzg
  have hxl : x ≤ X.left e := not_lt.1 fun hlt ↦
    Set.disjoint_left.1 (X.right_mem e).2.2 ⟨hlt, hz.1.trans_lt hr⟩ hx
  exact lt_irrefl (e : ℕ) (lt_of_lt_of_le ((X.lt_vert_iff e).2 (hl.trans_le hz.2))
    (le_of_eq (congrArg Fin.val h.symm) |>.trans (not_lt.1 fun hlt ↦
      (not_lt.2 hxl) ((X.lt_vert_iff e).1 hlt))))

theorem vert_eq_of_Icc_subset {x y : ℝ} (hxy : x ≤ y) (h : Icc x y ⊆ X.gaps) :
    X.vert x = X.vert y := by
  refine (X.vert_eq fun e ↦ ⟨fun hlt ↦ (X.lt_vert_iff e).2 (hlt.trans_le hxy), fun hlt ↦ ?_⟩)
  by_contra hle
  have hl := (X.lt_vert_iff e).1 hlt
  obtain ⟨-, hlr, hd⟩ := X.right_mem e
  have hm : (X.left e + min y (X.right e)) / 2 ∈ Ioo (X.left e) (X.right e) :=
    ⟨by linarith [lt_min hl hlr], by linarith [min_le_right y (X.right e), lt_min hl hlr]⟩
  exact Set.disjoint_left.1 hd hm (h ⟨by linarith [hm.1, not_lt.1 hle],
    by linarith [lt_min hl hlr, min_le_left y (X.right e)]⟩)

/-- A point of the gaps at each vertex. -/
noncomputable def rep : Fin (X.len + 1) → ℝ :=
  Fin.lastCases (W.hi b) X.left

theorem rep_mem (v : Fin (X.len + 1)) : X.rep v ∈ X.gaps := by
  induction v using Fin.lastCases with
  | last => simpa [rep] using X.hi_mem
  | cast e => simpa [rep] using (X.left_mem e).1

theorem vert_rep (v : Fin (X.len + 1)) : X.vert (X.rep v) = v := by
  induction v using Fin.lastCases with
  | last => simpa [rep] using X.vert_hi
  | cast e => simpa [rep] using X.vert_left e

theorem rep_lt_rep {v v' : Fin (X.len + 1)} (h : v < v') : X.rep v < X.rep v' :=
  not_le.1 fun hle ↦ (not_le.2 h) (by simpa [vert_rep] using X.vert_mono hle)

theorem rep_mono : Monotone X.rep := fun _ _ h ↦
  h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (X.rep_lt_rep hlt).le

/-- The label of a vertex. -/
noncomputable def vertLabel : Fin (X.len + 1) →o Fin (k + 1) where
  toFun v := X.label (X.rep_mem v)
  monotone' _ _ h := CutWindows.le_of_mem_window_of_le (X.mem_window_label _)
    (X.mem_window_label _) (X.rep_mono h)

theorem vertLabel_vert {x : ℝ} (hx : x ∈ X.gaps) : X.vertLabel (X.vert x) = X.label hx := by
  rcases le_total (X.rep (X.vert x)) x with h | h
  · exact X.label_eq_label (X.rep_mem (X.vert x)) hx h
      (X.Icc_subset_of_vert_eq (X.rep_mem _) hx (X.vert_rep _))
  · exact (X.label_eq_label hx (X.rep_mem (X.vert x)) h
      (X.Icc_subset_of_vert_eq hx (X.rep_mem _) (X.vert_rep _).symm)).symm

theorem vertLabel_zero (hab : a ≤ b) : X.vertLabel 0 = a := by
  rw [← X.vert_lo, X.vertLabel_vert X.lo_mem]
  exact X.label_eq _ ⟨le_rfl, hab, le_rfl, (W.lo_lt_hi a).le,
    fun h ↦ absurd h (lt_irrefl _), fun _ ↦ W.lo_lt_hi a⟩

theorem vertLabel_last (hab : a ≤ b) : X.vertLabel (Fin.last X.len) = b := by
  rw [← X.vert_hi, X.vertLabel_vert X.hi_mem]
  exact X.label_eq _ ⟨hab, le_rfl, (W.lo_lt_hi b).le, le_rfl,
    fun _ ↦ W.lo_lt_hi b, fun h ↦ absurd h (lt_irrefl _)⟩

theorem left_mem_window (e : Fin X.len) :
    X.left e ∈ W.window a b (X.vertLabel e.castSucc) := by
  rw [← X.vert_left e, X.vertLabel_vert (X.left_mem e).1]
  exact X.mem_window_label _

theorem right_mem_window (e : Fin X.len) : X.right e ∈ W.window a b (X.vertLabel e.succ) := by
  rw [← X.vert_right e, X.vertLabel_vert (X.right_mem e).1]
  exact X.mem_window_label _

theorem vertLabel_succ_le (e : Fin X.len) :
    (X.vertLabel e.succ : ℕ) ≤ (X.vertLabel e.castSucc : ℕ) + 1 := by
  by_contra hne
  let j : Fin (k + 1) := ⟨X.vertLabel e.castSucc + 1,
    lt_trans (not_le.1 hne) (X.vertLabel e.succ).2⟩
  have hlt : X.vertLabel e.castSucc < j := Fin.lt_def.2 (Nat.lt_succ_self _)
  have hlt' : j < X.vertLabel e.succ := Fin.lt_def.2 (not_le.1 hne)
  obtain ⟨x, hx, hxj⟩ := X.meets j ((X.left_mem_window e).1.trans hlt.le)
    (hlt'.le.trans (X.right_mem_window e).2.1)
  exact Set.disjoint_left.1 (X.right_mem e).2.2
    ⟨CutWindows.lt_of_mem_window_of_lt (X.left_mem_window e) hxj hlt,
      CutWindows.lt_of_mem_window_of_lt hxj (X.right_mem_window e) hlt'⟩ hx

/-- Every vertex between the outer ones is the label of some vertex. -/
theorem exists_vertLabel_eq {j : Fin (k + 1)} (ha : a ≤ j) (hb : j ≤ b) :
    ∃ v, X.vertLabel v = j := by
  obtain ⟨x, hx, hxj⟩ := X.meets j ha hb
  exact ⟨X.vert x, (X.vertLabel_vert hx).trans (X.label_eq hx hxj)⟩

/-! ### Refinement -/

instance : Preorder (GapSystem W a b) where
  le X Y := Y.gaps ⊆ X.gaps
  le_refl _ := Subset.rfl
  le_trans _ _ _ h h' := h'.trans h

theorem le_iff {X Y : GapSystem W a b} : X ≤ Y ↔ Y.gaps ⊆ X.gaps := Iff.rfl

variable {X Y}

/-- The map of vertices of a refinement. -/
noncomputable def vertMap (_ : X ≤ Y) : Fin (Y.len + 1) →o Fin (X.len + 1) where
  toFun v := X.vert (Y.rep v)
  monotone' _ _ h := X.vert_mono (Y.rep_mono h)

theorem vertMap_vert (h : X ≤ Y) {x : ℝ} (hx : x ∈ Y.gaps) :
    vertMap h (Y.vert x) = X.vert x := by
  rcases le_total (Y.rep (Y.vert x)) x with hle | hle
  · exact X.vert_eq_of_Icc_subset hle
      ((Y.Icc_subset_of_vert_eq (Y.rep_mem _) hx (Y.vert_rep _)).trans h)
  · exact (X.vert_eq_of_Icc_subset hle
      ((Y.Icc_subset_of_vert_eq hx (Y.rep_mem _) (Y.vert_rep _).symm).trans h)).symm

theorem vertMap_refl (v : Fin (X.len + 1)) : vertMap (le_refl X) v = v :=
  X.vert_rep v

theorem vertMap_trans {Z : GapSystem W a b} (h : X ≤ Y) (h' : Y ≤ Z) (v : Fin (Z.len + 1)) :
    vertMap h (vertMap h' v) = vertMap (h.trans h') v :=
  vertMap_vert h (h' (Z.rep_mem v))

theorem vertLabel_vertMap (h : X ≤ Y) (v : Fin (Y.len + 1)) :
    X.vertLabel (vertMap h v) = Y.vertLabel v :=
  (X.vertLabel_vert (h (Y.rep_mem v))).trans (X.label_eq _ (Y.mem_window_label (Y.rep_mem v)))

theorem vertMap_zero (h : X ≤ Y) : vertMap h 0 = 0 := by
  rw [← Y.vert_lo, vertMap_vert h Y.lo_mem, X.vert_lo]

theorem vertMap_last (h : X ≤ Y) : vertMap h (Fin.last Y.len) = Fin.last X.len := by
  rw [← Y.vert_hi, vertMap_vert h Y.hi_mem, X.vert_hi]

/-- A box of the finer system covered by one of the coarser system lies inside it. -/
theorem box_subset_box (h : X ≤ Y) {e : Fin X.len} {γ : Fin Y.len}
    (h₁ : (vertMap h γ.castSucc : ℕ) ≤ e) (h₂ : (e : ℕ) < vertMap h γ.succ) :
    Y.left γ ≤ X.left e ∧ X.right e ≤ Y.right γ := by
  rw [← Y.vert_left, vertMap_vert h (Y.left_mem γ).1] at h₁
  rw [← Y.vert_right, vertMap_vert h (Y.right_mem γ).1] at h₂
  exact ⟨not_lt.1 fun hlt ↦ lt_irrefl _ (h₁.trans_lt ((X.lt_vert_iff e).2 hlt)),
    X.next_le (h (Y.right_mem γ).1) ((X.lt_vert_iff e).1 h₂)⟩

/-! ### Unions and single gaps -/

/-- The gaps of two systems together. -/
def union (X Y : GapSystem W a b) : GapSystem W a b where
  gaps := X.gaps ∪ Y.gaps
  exists_intervals := by
    classical
    obtain ⟨s, hs⟩ := X.exists_intervals
    obtain ⟨t, ht⟩ := Y.exists_intervals
    exact ⟨s ∪ t, by rw [Finset.set_biUnion_union, hs, ht]⟩
  subset_windows x hx := hx.elim (X.subset_windows x) (Y.subset_windows x)
  lo_mem := Or.inl X.lo_mem
  hi_mem := Or.inl X.hi_mem
  meets j ha hb := let ⟨x, hx, hxj⟩ := X.meets j ha hb; ⟨x, Or.inl hx, hxj⟩

theorem union_le_left (X Y : GapSystem W a b) : X.union Y ≤ X := subset_union_left

theorem union_le_right (X Y : GapSystem W a b) : X.union Y ≤ Y := subset_union_right

theorem union_mono {X X' Y Y' : GapSystem W a b} (h : X ≤ X') (h' : Y ≤ Y') :
    X.union Y ≤ X'.union Y' := union_subset_union h h'

end GapSystem

end Canon.Bordism
