import Canon.Lemmas.MicrolocalSheaf.Assembly.CoordinateBoxes
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact

/-!
# Exhaustion of a manifold by finite unions of boxes and of an interval by intervals

A second countable manifold is exhausted by finite unions of relatively compact coordinate boxes,
and an open interval of times containing zero by open intervals around zero with compact closure
in it.

## Main statements

* `MicrolocalSheaf.exists_boxExhaustion`, `MicrolocalSheaf.exists_intervalExhaustion`.
-/

open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

/-- An open interval of times around zero is exhausted by intervals with closure in it. -/
theorem exists_intervalExhaustion {J : Opens ℝ} (hJ : (J : Set ℝ).OrdConnected)
    (h0 : (0 : ℝ) ∈ J) :
    ∃ a b : ℕ → ℝ, Antitone a ∧ Monotone b ∧ (∀ n, a n < 0 ∧ 0 < b n ∧ Icc (a n) (b n) ⊆ J) ∧
      ∀ t ∈ J, ∃ n, t ∈ Ioo (a n) (b n) := by
  have : LocallyCompactSpace J := J.2.locallyCompactSpace
  let K := CompactExhaustion.choice J
  let S : ℕ → Set ℝ := fun n ↦ insert 0 (Subtype.val '' K n)
  have hS : ∀ n, IsCompact (S n) := fun n ↦
    ((K.isCompact n).image continuous_subtype_val).insert 0
  have hSJ : ∀ n, S n ⊆ J := fun n ↦ by
    rintro t (rfl | ⟨s, -, rfl⟩)
    exacts [h0, s.2]
  have hne : ∀ n, (S n).Nonempty := fun n ↦ ⟨0, .inl rfl⟩
  have hS0 : ∀ n, sInf (S n) ≤ 0 ∧ 0 ≤ sSup (S n) := fun n ↦
    ⟨csInf_le (hS n).bddBelow (.inl rfl), le_csSup (hS n).bddAbove (.inl rfl)⟩
  have hlo : ∀ n, ∃ a, a < sInf (S n) ∧ a ∈ J := fun n ↦ by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 J.2 _ (hSJ n ((hS n).sInf_mem (hne n)))
    exact ⟨sInf (S n) - ε / 2, by linarith, hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  have hhi : ∀ n, ∃ b, sSup (S n) < b ∧ b ∈ J := fun n ↦ by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 J.2 _ (hSJ n ((hS n).sSup_mem (hne n)))
    exact ⟨sSup (S n) + ε / 2, by linarith, hsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  choose α hα hαJ using hlo
  choose β hβ hβJ using hhi
  let a : ℕ → ℝ := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one α
  let b : ℕ → ℝ := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one β
  have ha : ∀ n, a n ≤ α n := fun n ↦ Finset.inf'_le _ (Finset.self_mem_range_succ n)
  have hb : ∀ n, β n ≤ b n := fun n ↦ Finset.le_sup' _ (Finset.self_mem_range_succ n)
  refine ⟨a, b, fun m n h ↦ ?_, fun m n h ↦ ?_, fun n ↦ ⟨?_, ?_, ?_⟩, fun t ht ↦ ?_⟩
  · exact Finset.inf'_mono _ (Finset.range_mono (by omega)) Finset.nonempty_range_add_one
  · exact Finset.sup'_mono _ (Finset.range_mono (by omega)) Finset.nonempty_range_add_one
  · exact (ha n).trans_lt ((hα n).trans_le (hS0 n).1)
  · exact ((hS0 n).2.trans_lt (hβ n)).trans_le (hb n)
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n)) α
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n)) β
    exact hJ.out (show a n ∈ (J : Set ℝ) by rw [show a n = α i from hi]; exact hαJ i)
      (show b n ∈ (J : Set ℝ) by rw [show b n = β j from hj]; exact hβJ j)
  · obtain ⟨n, hn⟩ := K.exists_mem ⟨t, ht⟩
    have hm : t ∈ S n := .inr ⟨⟨t, ht⟩, hn, rfl⟩
    exact ⟨n, (ha n).trans_lt ((hα n).trans_le (csInf_le (hS n).bddBelow hm)),
      ((le_csSup (hS n).bddAbove hm).trans_lt (hβ n)).trans_le (hb n)⟩

/-- A manifold is exhausted by finite unions of relatively compact boxes. -/
theorem exists_boxExhaustion {n : ℕ} (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    ∃ (W : ℕ → Opens M) (K : ℕ → Set M), Monotone W ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ i, IsCompact (K i) ∧ (W i : Set M) ⊆ K i) ∧
      ∀ i, ∃ l : List (Opens M), W i = l.foldr (· ⊔ ·) ⊥ ∧
        ∀ U ∈ l, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
          IsChartOntoModel e ∧ IsBox e U := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ ↦ ⊥, fun _ ↦ ∅, monotone_const, isEmptyElim,
      fun _ ↦ ⟨isCompact_empty, fun x _ ↦ (hM.false x).elim⟩,
      fun _ ↦ ⟨[], rfl, by simp⟩⟩
  have hbox : ∀ x : M, ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (U : Opens M),
      IsChartOntoModel e ∧ IsBox e U ∧ x ∈ U ∧ ∃ C : Set M, IsCompact C ∧ (U : Set M) ⊆ C :=
    fun x ↦ by
      obtain ⟨e, he, hxe⟩ := exists_isChartOntoModel (E := EuclideanSpace ℝ (Fin n)) x
      obtain ⟨U, hU, hxU, -, hC⟩ := exists_isBox hxe he.target_eq (Opens.mem_top x)
      exact ⟨e, U, he, hU, hxU, hC⟩
  choose e U he hU hxU C hC hUC using hbox
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds fun x ↦ (U x).2.mem_nhds (hxU x)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ y ∈ s, (U y : Set M))
    exact ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
  let W : ℕ → Opens M := fun i ↦ ((List.range i).map fun j ↦ U (f j)).foldr (· ⊔ ·) ⊥
  have hmem : ∀ {i x}, x ∈ W i ↔ ∃ j < i, x ∈ U (f j) := by
    intro i x
    have h : ∀ l : List ℕ, x ∈ (l.map fun j ↦ U (f j)).foldr (· ⊔ ·) ⊥ ↔
        ∃ j ∈ l, x ∈ U (f j) := by
      intro l
      induction l with
      | nil => simp
      | cons c l ihl => simp [ihl]
    simpa using h (List.range i)
  refine ⟨W, fun i ↦ ⋃ j ∈ Finset.range i, C (f j), fun i j h x hx ↦ ?_, fun x ↦ ?_, fun i ↦ ?_,
    fun i ↦ ⟨_, rfl, fun V hV ↦ ?_⟩⟩
  · obtain ⟨c, hc, hxc⟩ := hmem.1 hx
    exact hmem.2 ⟨c, hc.trans_le h, hxc⟩
  · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_iUnion₂.1
      (hcov.symm ▸ mem_univ x : x ∈ ⋃ y ∈ range f, (U y : Set M))
    exact ⟨j + 1, hmem.2 ⟨j, Nat.lt_succ_self j, hj⟩⟩
  · refine ⟨(Finset.range i).isCompact_biUnion fun j _ ↦ hC (f j), fun x hx ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := hmem.1 hx
    exact mem_biUnion (Finset.mem_range.2 hj) (hUC (f j) hxj)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hV
    exact ⟨e (f j), he _, hU _⟩

end MicrolocalSheaf
