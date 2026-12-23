/-
Vertical strands and one more strand that is a graph over the height: the braid of graphs, its
image, and its word when the moving strand crosses the vertical ones one at a time.
-/
import Canon.Lemmas.Tangle.GraphBraid.Levels

/-!
# A strand moving across vertical strands

`TangleB.IsMover W H c q` says that the vertical lines over the abscissas of the list `c`, in
the plane `y = 0`, and the graph over the height of the plane curve `q` form a braid of graphs in
the box of width `W` and height `H`. Each entry of `c` is an abscissa with the direction of the
strand over it (`true` for a strand run downwards); the abscissas increase along the list.

* `TangleB.moverStrands c q`, `TangleB.moverDirs c s`: the strands and their directions; the
  moving strand has the index `0`.
* `TangleB.IsMover.isGraphBraid`: they form a braid of graphs.
* `TangleB.IsMover.mem_carrier_tangle`: its points.
* `TangleB.IsMover.isMorseWord_tangle`: its word, when the moving strand crosses the vertical
  strands listed in `K`, one at a time and transversally.
* `TangleB.IsMover.isLevelWord_tangle`: the sign word of a level at which the moving strand is
  not over a vertical strand.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

/-- The strands of a braid of vertical lines and one moving strand: the strand `0` is the graph
of `q`, and the strand `j + 1` is the vertical line over the abscissa of the `j`-th entry of
`c`. -/
def moverStrands (c : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) : Fin (c.length + 1) → ℝ → ℝ × ℝ :=
  Fin.cases q fun j _ => ((c.get j).1, 0)

/-- The directions of the strands of a braid of vertical lines and one moving strand: the moving
strand is run downwards when `s` holds, and the vertical strands as `c` says. -/
def moverDirs (c : List (ℝ × Bool)) (s : Bool) : Fin (c.length + 1) → Bool :=
  Fin.cases s fun j => (c.get j).2

@[simp] theorem moverStrands_zero (c : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) :
    moverStrands c q 0 = q := rfl

@[simp] theorem moverStrands_succ (c : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) (j : Fin c.length)
    (z : ℝ) : moverStrands c q j.succ z = ((c.get j).1, 0) := rfl

@[simp] theorem moverDirs_zero (c : List (ℝ × Bool)) (s : Bool) : moverDirs c s 0 = s := rfl

@[simp] theorem moverDirs_succ (c : List (ℝ × Bool)) (s : Bool) (j : Fin c.length) :
    moverDirs c s j.succ = (c.get j).2 := rfl

/-- Entries of a list through their indices: filtering and mapping the indices is filtering and
mapping the list. -/
theorem map_filter_finRange_get {α β : Type*} (c : List α) (p : α → Bool) (f : α → β) :
    ((List.finRange c.length).filter fun m => p (c.get m)).map (fun m => f (c.get m)) =
      (c.filter p).map f := by
  conv_rhs => rw [← List.map_get_finRange c]
  rw [List.filter_map, List.map_map]
  rfl

/-- The vertical lines over the abscissas of `c` and the graph of the plane curve `q` form a
braid of graphs in the box of width `W` and height `H`: the abscissas increase along `c` and lie
in the box, `q` is smooth, stays in the open rectangle `(0, W) × (-1, 1)` and lies on the line
`y = 0` at the heights `0` and `H`, and wherever the graph of `q` passes over or under a
vertical line it does not meet it. -/
structure IsMover (W H : ℝ) (c : List (ℝ × Bool)) (q : ℝ → ℝ × ℝ) : Prop where
  width_pos : 0 < W
  height_pos : 0 < H
  sorted : c.Pairwise fun a b => a.1 < b.1
  strand_mem : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W
  contDiff : ContDiff ℝ ∞ q
  mem : ∀ z ∈ Icc (0 : ℝ) H, 0 < (q z).1 ∧ (q z).1 < W ∧ -1 < (q z).2 ∧ (q z).2 < 1
  bot : (q 0).2 = 0
  top : (q H).2 = 0
  clear : ∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (q z).1 = a.1 → (q z).2 ≠ 0

namespace IsMover

variable {W H : ℝ} {c : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}

/-- The abscissas of the vertical strands increase with the index. -/
theorem get_lt_get (h : IsMover W H c q) {j k : Fin c.length} (hjk : j < k) :
    (c.get j).1 < (c.get k).1 :=
  List.pairwise_iff_get.1 h.sorted j k hjk

/-- Different vertical strands stand over different abscissas. -/
theorem get_injective (h : IsMover W H c q) {j k : Fin c.length}
    (hjk : (c.get j).1 = (c.get k).1) : j = k := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact absurd hjk (h.get_lt_get hlt).ne
  · exact heq
  · exact absurd hjk (h.get_lt_get hgt).ne'

/-- Vertical lines and one moving strand form a braid of graphs. -/
theorem isGraphBraid (h : IsMover W H c q) : IsGraphBraid W H (moverStrands c q) where
  width_pos := h.width_pos
  height_pos := h.height_pos
  contDiff := fun i => by
    induction i using Fin.cases with
    | zero => exact h.contDiff
    | succ j => exact contDiff_const
  mem := fun i z hz => by
    induction i using Fin.cases with
    | zero => exact h.mem z hz
    | succ j =>
      have := h.strand_mem _ (List.get_mem c j)
      exact ⟨this.1, this.2, by norm_num, by norm_num⟩
  bot := fun i => by
    induction i using Fin.cases with
    | zero => exact h.bot
    | succ j => rfl
  top := fun i => by
    induction i using Fin.cases with
    | zero => exact h.top
    | succ j => rfl
  inj := fun i k z hz e => by
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        have e1 : (q z).1 = (c.get k).1 := congrArg Prod.fst e
        have e2 : (q z).2 = 0 := congrArg Prod.snd e
        exact absurd e2 (h.clear z hz _ (List.get_mem c k) e1)
    | succ j =>
      induction k using Fin.cases with
      | zero =>
        have e1 : (q z).1 = (c.get j).1 := (congrArg Prod.fst e).symm
        have e2 : (q z).2 = 0 := (congrArg Prod.snd e).symm
        exact absurd e2 (h.clear z hz _ (List.get_mem c j) e1)
      | succ k =>
        have e1 : (c.get j).1 = (c.get k).1 := (Prod.ext_iff.1 e).1
        rw [h.get_injective e1]

/-- The points of a braid of vertical lines and one moving strand. -/
theorem mem_carrier_tangle (h : IsMover W H c q) (d : Fin (c.length + 1) → Bool)
    {p : ℝ × ℝ × ℝ} :
    p ∈ (h.isGraphBraid.tangle d).carrier ↔ p.2.2 ∈ Icc (0 : ℝ) H ∧
      ((∃ a ∈ c, p.1 = a.1 ∧ p.2.1 = 0) ∨ (p.1 = (q p.2.2).1 ∧ p.2.1 = (q p.2.2).2)) := by
  rw [h.isGraphBraid.mem_carrier_tangle]
  constructor
  · rintro ⟨i, z, hz, rfl⟩
    refine ⟨hz, ?_⟩
    induction i using Fin.cases with
    | zero => exact Or.inr ⟨rfl, rfl⟩
    | succ j => exact Or.inl ⟨_, List.get_mem c j, rfl, rfl⟩
  · rintro ⟨hz, ⟨a, ha, h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
      exact ⟨j.succ, p.2.2, hz, Prod.ext h1 (Prod.ext h2 rfl)⟩
    · exact ⟨0, p.2.2, hz, Prod.ext h1 (Prod.ext h2 rfl)⟩

/-- The vertical strands over the abscissas smaller than `x`, from left to right. -/
noncomputable def leftOf (c : List (ℝ × Bool)) (x : ℝ) : List (Fin (c.length + 1)) :=
  ((List.finRange c.length).filter fun m => decide ((c.get m).1 < x)).map Fin.succ

/-- The vertical strands over the abscissas greater than `x`, from left to right. -/
noncomputable def rightOf (c : List (ℝ × Bool)) (x : ℝ) : List (Fin (c.length + 1)) :=
  ((List.finRange c.length).filter fun m => decide (x < (c.get m).1)).map Fin.succ

theorem mem_leftOf {x : ℝ} {i : Fin (c.length + 1)} :
    i ∈ leftOf c x ↔ ∃ m : Fin c.length, i = m.succ ∧ (c.get m).1 < x := by
  unfold leftOf
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, rfl, by simpa using (List.mem_filter.1 hm).2⟩
  · rintro ⟨m, rfl, hm⟩
    exact ⟨m, List.mem_filter.2 ⟨List.mem_finRange m, by simpa using hm⟩, rfl⟩

theorem mem_rightOf {x : ℝ} {i : Fin (c.length + 1)} :
    i ∈ rightOf c x ↔ ∃ m : Fin c.length, i = m.succ ∧ x < (c.get m).1 := by
  unfold rightOf
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, rfl, by simpa using (List.mem_filter.1 hm).2⟩
  · rintro ⟨m, rfl, hm⟩
    exact ⟨m, List.mem_filter.2 ⟨List.mem_finRange m, by simpa using hm⟩, rfl⟩

theorem pairwise_leftOf (h : IsMover W H c q) (x z : ℝ) :
    (leftOf c x).Pairwise fun i k => (moverStrands c q i z).1 < (moverStrands c q k z).1 := by
  unfold leftOf
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_finRange c.length).filter _).imp fun hjk => h.get_lt_get hjk

theorem pairwise_rightOf (h : IsMover W H c q) (x z : ℝ) :
    (rightOf c x).Pairwise fun i k => (moverStrands c q i z).1 < (moverStrands c q k z).1 := by
  unfold rightOf
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_finRange c.length).filter _).imp fun hjk => h.get_lt_get hjk

theorem map_moverDirs_leftOf (c : List (ℝ × Bool)) (s : Bool) (x : ℝ) :
    (leftOf c x).map (moverDirs c s) = (c.filter fun a => decide (a.1 < x)).map Prod.snd := by
  unfold leftOf
  rw [List.map_map]
  exact map_filter_finRange_get c (fun a => decide (a.1 < x)) Prod.snd

theorem map_moverDirs_rightOf (c : List (ℝ × Bool)) (s : Bool) (x : ℝ) :
    (rightOf c x).map (moverDirs c s) = (c.filter fun a => decide (x < a.1)).map Prod.snd := by
  unfold rightOf
  rw [List.map_map]
  exact map_filter_finRange_get c (fun a => decide (x < a.1)) Prod.snd

/-- **The sign word of a level of a braid of vertical lines and one moving strand**, at a height
at which the moving strand is not over a vertical line: the directions of the vertical strands on
its left, its own direction, and the directions of the vertical strands on its right. -/
theorem isLevelWord_tangle (h : IsMover W H c q) (s : Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) H)
    (hclear : ∀ a ∈ c, (q z).1 ≠ a.1) :
    (h.isGraphBraid.tangle (moverDirs c s)).IsLevelWord 0 W z
      ((c.filter fun a => decide (a.1 < (q z).1)).map Prod.snd ++
        s :: (c.filter fun a => decide ((q z).1 < a.1)).map Prod.snd) := by
  refine ⟨(h.isGraphBraid.tangle (moverDirs c s)).isClearLevel_zero_width z, ?_⟩
  have key := h.isGraphBraid.isStrandWord_tangle (moverDirs c s) hz (x₀ := 0) (x₁ := W)
    (σ := leftOf c (q z).1 ++ 0 :: rightOf c (q z).1) ?_ ?_
  · rw [List.map_append, List.map_cons, map_moverDirs_leftOf, map_moverDirs_rightOf] at key
    exact key
  · rw [List.pairwise_append]
    refine ⟨h.pairwise_leftOf _ z, List.pairwise_cons.2 ⟨fun k hk => ?_, h.pairwise_rightOf _ z⟩,
      fun i hi k hk => ?_⟩
    · obtain ⟨m, rfl, hm⟩ := mem_rightOf.1 hk
      exact hm
    · obtain ⟨m, rfl, hm⟩ := mem_leftOf.1 hi
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hm
      · obtain ⟨m', rfl, hm'⟩ := mem_rightOf.1 hk
        exact hm.trans hm'
  · intro i
    have hm := h.isGraphBraid.mem i z hz
    refine ⟨fun _ => ⟨hm.1, hm.2.1⟩, fun _ => ?_⟩
    induction i using Fin.cases with
    | zero => exact List.mem_append_right _ List.mem_cons_self
    | succ m =>
      rcases lt_or_gt_of_ne (hclear _ (List.get_mem c m)) with hlt | hgt
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_rightOf.2 ⟨m, rfl, hlt⟩))
      · exact List.mem_append_left _ (mem_leftOf.2 ⟨m, rfl, hgt⟩)

/-- **The word of a strand moving to the right across vertical strands.** Let the moving strand
pass over or under the vertical strands listed in `K`, the strand `j` at the height `Z j` only,
these heights increasing along `K`, and let it move to the right there. Then the diagram reads
one crossing for each strand of `K`: the moving strand is its first branch, in front when it is
in front of the vertical strand. -/
theorem isMorseWord_tangle_right (h : IsMover W H c q) (s : Bool) (K : List (Fin c.length))
    (Z : Fin c.length → ℝ) (hK : K.Pairwise fun j k => Z j < Z k)
    (hZ : ∀ j ∈ K, 0 < Z j ∧ Z j < H ∧ (q (Z j)).1 = (c.get j).1 ∧ 0 < (deriv q (Z j)).1)
    (hall : ∀ z ∈ Icc (0 : ℝ) H, ∀ j : Fin c.length, (q z).1 = (c.get j).1 → j ∈ K ∧ z = Z j) :
    (h.isGraphBraid.tangle (moverDirs c s)).IsMorseWord (K.map fun j =>
      ⟨(c.filter fun a => decide (a.1 < (c.get j).1)).map Prod.snd,
        .box (decide ((q (Z j)).2 < 0), s, (c.get j).2),
        (c.filter fun a => decide ((c.get j).1 < a.1)).map Prod.snd⟩) := by
  have hzmem : ∀ j ∈ K, Z j ∈ Icc (0 : ℝ) H := fun j hj => ⟨(hZ j hj).1.le, (hZ j hj).2.1.le⟩
  have key := h.isGraphBraid.isMorseWord_tangle (moverDirs c s)
    (K.map fun j => ⟨Z j, 0, j.succ, leftOf c (c.get j).1, rightOf c (c.get j).1⟩)
    (List.pairwise_map.2 hK) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [List.map_map] at key
    refine (congrArg _ (List.map_congr_left fun j _ => ?_)).mp key
    simp only [Function.comp_apply, map_moverDirs_leftOf, map_moverDirs_rightOf,
      moverStrands_zero, moverStrands_succ, moverDirs_zero, moverDirs_succ]
    rfl
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact ⟨(hZ j hj).1, (hZ j hj).2.1⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact (hZ j hj).2.2.1
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact h.clear _ (hzmem j hj) _ (List.get_mem c j) (hZ j hj).2.2.1
  · intro e he m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    induction m using Fin.cases with
    | zero => exact Or.inl rfl
    | succ k =>
      have e1 : (c.get k).1 = (c.get j).1 := hm.trans (hZ j hj).2.2.1
      exact Or.inr (by rw [h.get_injective e1])
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have e0 : deriv (moverStrands c q j.succ) (Z j) = 0 := deriv_const _ _
    show (deriv (moverStrands c q j.succ) (Z j)).1 < (deriv q (Z j)).1
    rw [e0]
    exact (hZ j hj).2.2.2
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨h.pairwise_leftOf _ _, fun i => ?_⟩
    rw [mem_leftOf]
    show _ ↔ (moverStrands c q i (Z j)).1 < (q (Z j)).1
    rw [(hZ j hj).2.2.1]
    induction i using Fin.cases with
    | zero =>
      refine ⟨fun ⟨m, hm, _⟩ => absurd hm (Fin.succ_ne_zero m).symm, fun hlt => ?_⟩
      rw [moverStrands_zero, (hZ j hj).2.2.1] at hlt
      exact absurd hlt (lt_irrefl _)
    | succ k =>
      exact ⟨fun ⟨m, hm, hlt⟩ => by rw [Fin.succ_injective _ hm]; exact hlt,
        fun hlt => ⟨k, rfl, hlt⟩⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨h.pairwise_rightOf _ _, fun i => ?_⟩
    rw [mem_rightOf]
    show _ ↔ (q (Z j)).1 < (moverStrands c q i (Z j)).1
    rw [(hZ j hj).2.2.1]
    induction i using Fin.cases with
    | zero =>
      refine ⟨fun ⟨m, hm, _⟩ => absurd hm (Fin.succ_ne_zero m).symm, fun hlt => ?_⟩
      rw [moverStrands_zero, (hZ j hj).2.2.1] at hlt
      exact absurd hlt (lt_irrefl _)
    | succ k =>
      exact ⟨fun ⟨m, hm, hlt⟩ => by rw [Fin.succ_injective _ hm]; exact hlt,
        fun hlt => ⟨k, rfl, hlt⟩⟩
  · intro z hz hne i k hik
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        obtain ⟨hk, rfl⟩ := hall z hz k hik
        exact absurd rfl (hne _ (List.mem_map.2 ⟨k, hk, rfl⟩))
    | succ j =>
      induction k using Fin.cases with
      | zero =>
        obtain ⟨hj, rfl⟩ := hall z hz j hik.symm
        exact absurd rfl (hne _ (List.mem_map.2 ⟨j, hj, rfl⟩))
      | succ k => rw [h.get_injective (show (c.get j).1 = (c.get k).1 from hik)]

/-- **The word of a strand moving to the left across vertical strands.** Let the moving strand
pass over or under the vertical strands listed in `K`, the strand `j` at the height `Z j` only,
these heights increasing along `K`, and let it move to the left there. Then the diagram reads
one crossing for each strand of `K`: the vertical strand is its first branch, in front when the
moving strand is behind it. -/
theorem isMorseWord_tangle_left (h : IsMover W H c q) (s : Bool) (K : List (Fin c.length))
    (Z : Fin c.length → ℝ) (hK : K.Pairwise fun j k => Z j < Z k)
    (hZ : ∀ j ∈ K, 0 < Z j ∧ Z j < H ∧ (q (Z j)).1 = (c.get j).1 ∧ (deriv q (Z j)).1 < 0)
    (hall : ∀ z ∈ Icc (0 : ℝ) H, ∀ j : Fin c.length, (q z).1 = (c.get j).1 → j ∈ K ∧ z = Z j) :
    (h.isGraphBraid.tangle (moverDirs c s)).IsMorseWord (K.map fun j =>
      ⟨(c.filter fun a => decide (a.1 < (c.get j).1)).map Prod.snd,
        .box (decide (0 < (q (Z j)).2), (c.get j).2, s),
        (c.filter fun a => decide ((c.get j).1 < a.1)).map Prod.snd⟩) := by
  have hzmem : ∀ j ∈ K, Z j ∈ Icc (0 : ℝ) H := fun j hj => ⟨(hZ j hj).1.le, (hZ j hj).2.1.le⟩
  have key := h.isGraphBraid.isMorseWord_tangle (moverDirs c s)
    (K.map fun j => ⟨Z j, j.succ, 0, leftOf c (c.get j).1, rightOf c (c.get j).1⟩)
    (List.pairwise_map.2 hK) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [List.map_map] at key
    refine (congrArg _ (List.map_congr_left fun j _ => ?_)).mp key
    simp only [Function.comp_apply, map_moverDirs_leftOf, map_moverDirs_rightOf,
      moverStrands_zero, moverStrands_succ, moverDirs_zero, moverDirs_succ]
    rfl
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact ⟨(hZ j hj).1, (hZ j hj).2.1⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact (hZ j hj).2.2.1.symm
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact (h.clear _ (hzmem j hj) _ (List.get_mem c j) (hZ j hj).2.2.1).symm
  · intro e he m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    induction m using Fin.cases with
    | zero => exact Or.inr rfl
    | succ k =>
      exact Or.inl (by rw [h.get_injective (show (c.get k).1 = (c.get j).1 from hm)])
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have e0 : deriv (moverStrands c q j.succ) (Z j) = 0 := deriv_const _ _
    show (deriv q (Z j)).1 < (deriv (moverStrands c q j.succ) (Z j)).1
    rw [e0]
    exact (hZ j hj).2.2.2
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨h.pairwise_leftOf _ _, fun i => ?_⟩
    rw [mem_leftOf]
    show _ ↔ (moverStrands c q i (Z j)).1 < (c.get j).1
    induction i using Fin.cases with
    | zero =>
      refine ⟨fun ⟨m, hm, _⟩ => absurd hm (Fin.succ_ne_zero m).symm, fun hlt => ?_⟩
      rw [moverStrands_zero, (hZ j hj).2.2.1] at hlt
      exact absurd hlt (lt_irrefl _)
    | succ k =>
      exact ⟨fun ⟨m, hm, hlt⟩ => by rw [Fin.succ_injective _ hm]; exact hlt,
        fun hlt => ⟨k, rfl, hlt⟩⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨h.pairwise_rightOf _ _, fun i => ?_⟩
    rw [mem_rightOf]
    show _ ↔ (c.get j).1 < (moverStrands c q i (Z j)).1
    induction i using Fin.cases with
    | zero =>
      refine ⟨fun ⟨m, hm, _⟩ => absurd hm (Fin.succ_ne_zero m).symm, fun hlt => ?_⟩
      rw [moverStrands_zero, (hZ j hj).2.2.1] at hlt
      exact absurd hlt (lt_irrefl _)
    | succ k =>
      exact ⟨fun ⟨m, hm, hlt⟩ => by rw [Fin.succ_injective _ hm]; exact hlt,
        fun hlt => ⟨k, rfl, hlt⟩⟩
  · intro z hz hne i k hik
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        obtain ⟨hk, rfl⟩ := hall z hz k hik
        exact absurd rfl (hne _ (List.mem_map.2 ⟨k, hk, rfl⟩))
    | succ j =>
      induction k using Fin.cases with
      | zero =>
        obtain ⟨hj, rfl⟩ := hall z hz j hik.symm
        exact absurd rfl (hne _ (List.mem_map.2 ⟨j, hj, rfl⟩))
      | succ k => rw [h.get_injective (show (c.get j).1 = (c.get k).1 from hik)]

end IsMover

end TangleB
