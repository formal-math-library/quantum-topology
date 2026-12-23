/-
The intervals and gaps of a design in the standard handle.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Real

/-!
# Intervals and gaps of a design

A design cuts an interval along a tree.  `S n` lists the tori cut at stage `n`, each lying in one
node of stage `n`; a node of stage `n + 1` is a cut torus together with a side of its gap.  The
gaps are middle intervals, staggered so that tori cut at one stage have disjoint gaps and no end
of a gap lies in a later gap.

* `TopologicalFour.Skyscraper.IsGapChoice`: the conditions on the ends of the gaps.
* `TopologicalFour.Skyscraper.exists_isGapChoice`: gaps exist, as short as one likes.
-/

open Set Filter Topology

namespace TopologicalFour.Skyscraper

universe u

/-- The nodes of stage `n`: the root, or a torus cut at stage `n - 1` with a side of its gap
(`false` for the lower side). -/
def DesignNode (S : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => S n × Bool

instance {S : ℕ → Type u} [∀ n, Finite (S n)] : ∀ n, Finite (DesignNode S n)
  | 0 => inferInstanceAs (Finite PUnit)
  | n + 1 => inferInstanceAs (Finite (S n × Bool))

variable {S : ℕ → Type u} (par : ∀ n, S n → DesignNode S n) (a b : ℝ) (l r : ∀ n, S n → ℝ)

/-- The interval of each node, given by its two ends: the root has `(a, b)`, and cutting the
interval of a node at `l n k` and `r n k` leaves the intervals of the two sides of `k`. -/
def nodeInterval : ∀ n, DesignNode S n → ℝ × ℝ
  | 0, _ => (a, b)
  | n + 1, (k, false) => ((nodeInterval n (par n k)).1, l n k)
  | n + 1, (k, true) => (r n k, (nodeInterval n (par n k)).2)

/-- `l` and `r` are the ends of an admissible choice of gaps of lengths at most `ε`. -/
structure IsGapChoice (ε : ℕ → ℝ) : Prop where
  /-- A gap has positive length. -/
  lt : ∀ n k, l n k < r n k
  /-- A gap lies in the middle third of the interval which it cuts. -/
  third_le : ∀ n k, (2 * (nodeInterval par a b l r n (par n k)).1 +
    (nodeInterval par a b l r n (par n k)).2) / 3 ≤ l n k
  /-- A gap lies in the middle third of the interval which it cuts. -/
  le_third : ∀ n k, r n k ≤ ((nodeInterval par a b l r n (par n k)).1 +
    2 * (nodeInterval par a b l r n (par n k)).2) / 3
  /-- Gaps are short. -/
  sub_le : ∀ n k, r n k - l n k ≤ ε n
  /-- Gaps cut at one stage are staggered. -/
  disjoint : ∀ n k k', k ≠ k' → Disjoint (Icc (l n k) (r n k)) (Icc (l n k') (r n k'))
  /-- No lower end lies in a later gap. -/
  left_notMem : ∀ m n, m < n → ∀ j k, l m j ∉ Icc (l n k) (r n k)
  /-- No upper end lies in a later gap. -/
  right_notMem : ∀ m n, m < n → ∀ j k, r m j ∉ Icc (l n k) (r n k)

/-- Finitely many intervals have pairwise disjoint middle gaps, of any small length, which avoid
a given finite set. -/
theorem exists_gaps {ι : Type u} [Finite ι] (I : ι → ℝ × ℝ) (hI : ∀ i, (I i).1 < (I i).2)
    {F : Set ℝ} (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → ℝ × ℝ, ∀ i, (g i).1 < (g i).2 ∧ (2 * (I i).1 + (I i).2) / 3 ≤ (g i).1 ∧
      (g i).2 ≤ ((I i).1 + 2 * (I i).2) / 3 ∧ (g i).2 - (g i).1 ≤ ε ∧
      Disjoint (Icc (g i).1 (g i).2) F ∧
      ∀ j, i ≠ j → Disjoint (Icc (g i).1 (g i).2) (Icc (g j).1 (g j).2) := by
  classical
  cases nonempty_fintype ι
  set M : ι → Set ℝ := fun i => Ioo ((2 * (I i).1 + (I i).2) / 3) (((I i).1 + 2 * (I i).2) / 3)
  -- distinct centres in the middle thirds, outside `F`
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, c i ∈ M i \ F ∧ ∀ j, i ≠ j → c i ≠ c j := by
    suffices ∀ s : Finset ι, ∃ c : ι → ℝ, ∀ i ∈ s, c i ∈ M i \ F ∧
        ∀ j ∈ s, i ≠ j → c i ≠ c j from
      (this Finset.univ).imp fun c h i => ⟨(h i (Finset.mem_univ i)).1,
        fun j => (h i (Finset.mem_univ i)).2 j (Finset.mem_univ j)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨x, hx, hxn⟩ := (((Ioo_infinite (show _ < _ by linarith [hI i])).sdiff hF).sdiff
        (s.finite_toSet.image c)).nonempty (s := (M i \ F) \ c '' s)
      refine ⟨Function.update c i x, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · refine ⟨by rwa [Function.update_self], fun k hk hne he => ?_⟩
        rw [Function.update_self, Function.update_of_ne hne.symm] at he
        exact hxn ⟨k, (Finset.mem_insert.1 hk).resolve_left hne.symm, he.symm⟩
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        refine ⟨by rw [Function.update_of_ne hji]; exact (hc j hj).1, fun k hk hne he => ?_⟩
        rw [Function.update_of_ne hji] at he
        rcases Finset.mem_insert.1 hk with hki | hk
        · rw [hki, Function.update_self] at he
          exact hxn ⟨j, hj, he⟩
        · rw [Function.update_of_ne (fun h : k = i => hi (h ▸ hk))] at he
          exact (hc j hj).2 k hk hne he
  -- all small enough gaps around the centres will do
  have h₁ : ∀ i, ∀ᶠ d in 𝓝[>] (0 : ℝ), Icc (c i - d) (c i + d) ⊆ M i \ F := fun i => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hF.isClosed) (c i) (hc i).1
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd x hx
    refine hball ?_
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hd.2, hx.1], by linarith [hd.2, hx.2]⟩
  have h₂ : ∀ i j, ∀ᶠ d in 𝓝[>] (0 : ℝ), i ≠ j → 2 * d < |c i - c j| := fun i j => by
    rcases eq_or_ne i j with rfl | hne
    · exact Eventually.of_forall fun d h => absurd rfl h
    have hpos : 0 < |c i - c j| / 2 := by
      have := abs_pos.2 (sub_ne_zero.2 ((hc i).2 j hne)); linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with d hd _
    linarith [hd.2]
  obtain ⟨d, hd₁, hd₂, hd0, hdε⟩ := ((eventually_all.2 h₁).and
    ((eventually_all.2 fun i => eventually_all.2 (h₂ i)).and
      (Ioo_mem_nhdsGT (half_pos hε)))).exists
  refine ⟨fun i => (c i - d, c i + d), fun i => ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩⟩
  · exact (hd₁ i (left_mem_Icc.2 (by linarith))).1.1.le
  · exact (hd₁ i (right_mem_Icc.2 (by linarith))).1.2.le
  · exact disjoint_left.2 fun x hx => (hd₁ i hx).2
  · intro j hne
    refine disjoint_left.2 fun x hx hx' => (hd₂ i j hne).not_ge ?_
    rw [abs_le]
    exact ⟨by linarith [hx.1, hx.2, hx'.1, hx'.2], by linarith [hx.1, hx.2, hx'.1, hx'.2]⟩

/-- The intervals of a stage, computed from those of the stage before and the gaps cut in it. -/
theorem nodeInterval_succ (n : ℕ) (k : S n) :
    nodeInterval par a b l r (n + 1) (k, false) = ((nodeInterval par a b l r n (par n k)).1, l n k) ∧
      nodeInterval par a b l r (n + 1) (k, true) =
        (r n k, (nodeInterval par a b l r n (par n k)).2) :=
  ⟨rfl, rfl⟩

/-- Gaps can be chosen of any given short lengths. -/
theorem exists_isGapChoice [∀ n, Finite (S n)] (hab : a < b) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ l r : ∀ n, S n → ℝ, IsGapChoice par a b l r ε := by
  -- a stage: intervals of its nodes, and the finite set of the ends of the earlier gaps
  let St : ℕ → Type u := fun n =>
    { p : (DesignNode S n → ℝ × ℝ) × Set ℝ // (∀ v, (p.1 v).1 < (p.1 v).2) ∧ p.2.Finite }
  choose g hg using fun n (s : St n) =>
    exists_gaps (fun k => s.1.1 (par n k)) (fun k => s.2.1 _) s.2.2 (hε n)
  let next : ∀ n, St n → St (n + 1) := fun n s =>
    ⟨(fun v => bif v.2 then ((g n s v.1).2, (s.1.1 (par n v.1)).2)
        else ((s.1.1 (par n v.1)).1, (g n s v.1).1),
      s.1.2 ∪ (range (fun k => (g n s k).1) ∪ range fun k => (g n s k).2)), by
      rintro ⟨k, _ | _⟩
      · obtain ⟨_, h₂, _⟩ := hg n s k
        exact (show (s.1.1 (par n k)).1 < (g n s k).1 by linarith [s.2.1 (par n k)])
      · obtain ⟨_, _, h₃, _⟩ := hg n s k
        exact (show (g n s k).2 < (s.1.1 (par n k)).2 by linarith [s.2.1 (par n k)]),
      s.2.2.union ((finite_range _).union (finite_range _))⟩
  let st : ∀ n, St n := fun n =>
    Nat.rec (motive := St) ⟨(fun _ => (a, b), ∅), fun _ => hab, finite_empty⟩ next n
  let L : ∀ n, S n → ℝ := fun n k => (g n (st n) k).1
  let R : ∀ n, S n → ℝ := fun n k => (g n (st n) k).2
  have hiv : ∀ n v, nodeInterval par a b L R n v = (st n).1.1 v := by
    intro n
    induction n with
    | zero => exact fun v => rfl
    | succ n ih =>
      rintro ⟨k, _ | _⟩
      · rw [(nodeInterval_succ par a b L R n k).1, ih]; rfl
      · rw [(nodeInterval_succ par a b L R n k).2, ih]; rfl
  have hF : ∀ m n, m < n → ∀ j, L m j ∈ (st n).1.2 ∧ R m j ∈ (st n).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact fun j => ⟨Or.inr (Or.inl ⟨j, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)⟩
    | step _ ih => exact fun j => ⟨Or.inl (ih j).1, Or.inl (ih j).2⟩
  exact ⟨L, R, fun n k => (hg n _ k).1, fun n k => by rw [hiv]; exact (hg n _ k).2.1,
    fun n k => by rw [hiv]; exact (hg n _ k).2.2.1, fun n k => (hg n _ k).2.2.2.1,
    fun n k => (hg n _ k).2.2.2.2.2,
    fun m n h j k hm => (disjoint_left.1 (hg n _ k).2.2.2.2.1 hm) (hF m n h j).1,
    fun m n h j k hm => (disjoint_left.1 (hg n _ k).2.2.2.2.1 hm) (hF m n h j).2⟩

variable {par a b l r} {ε : ℕ → ℝ}

/-- Every interval of a node has positive length and lies between `a` and `b`. -/
theorem IsGapChoice.nodeInterval_mem (h : IsGapChoice par a b l r ε) (hab : a < b) :
    ∀ n v, a ≤ (nodeInterval par a b l r n v).1 ∧
      (nodeInterval par a b l r n v).1 < (nodeInterval par a b l r n v).2 ∧
      (nodeInterval par a b l r n v).2 ≤ b
  | 0, _ => ⟨le_rfl, hab, le_rfl⟩
  | n + 1, (k, s) => by
    obtain ⟨h₁, h₂, h₃⟩ := h.nodeInterval_mem hab n (par n k)
    have e := nodeInterval_succ par a b l r n k
    have := h.third_le n k
    have := h.le_third n k
    have := h.lt n k
    cases s
    · rw [e.1]; exact ⟨h₁, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [e.2]; exact ⟨by dsimp only; linarith, by dsimp only; linarith, h₃⟩

/-- A gap lies strictly inside the interval which it cuts. -/
theorem IsGapChoice.lt_left_and_right_lt (h : IsGapChoice par a b l r ε) (hab : a < b) (n : ℕ)
    (k : S n) : (nodeInterval par a b l r n (par n k)).1 < l n k ∧
      r n k < (nodeInterval par a b l r n (par n k)).2 := by
  have := (h.nodeInterval_mem hab n (par n k)).2.1
  have := h.third_le n k
  have := h.le_third n k
  constructor <;> linarith

/-- The intervals of stage `n` are no longer than `(2/3)ⁿ (b - a)`. -/
theorem IsGapChoice.nodeInterval_length_le (h : IsGapChoice par a b l r ε) :
    ∀ n v, (nodeInterval par a b l r n v).2 - (nodeInterval par a b l r n v).1 ≤
      (2 / 3) ^ n * (b - a)
  | 0, _ => by simp [nodeInterval]
  | n + 1, (k, s) => by
    have h₀ := h.nodeInterval_length_le n (par n k)
    have e := nodeInterval_succ par a b l r n k
    have := h.third_le n k
    have := h.le_third n k
    have := h.lt n k
    rw [pow_succ']
    cases s
    · rw [e.1]; dsimp only; linarith
    · rw [e.2]; dsimp only; linarith

end TopologicalFour.Skyscraper
