/-
Fine subdivisions of the unit interval.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Fine subdivisions of the unit interval

What one object has near each point of the unit interval, finitely many objects have on the parts of
a subdivision.

## Main result

* `exists_strictMono_forall_mem_Icc_of_eventually`
-/

open Set Topology

/-- What one of the objects `β` has near each point of the unit interval, one of them has on each
part of a subdivision. -/
theorem exists_strictMono_forall_mem_Icc_of_eventually {β : Type*} {S : β → ℝ → Prop}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b, ∀ᶠ s in 𝓝[Icc 0 1] t, S b s) :
    ∃ (N : ℕ) (r : Fin (N + 2) → ℝ) (g : Fin (N + 1) → β), r 0 = 0 ∧ r (Fin.last (N + 1)) = 1 ∧
      StrictMono r ∧ ∀ i : Fin (N + 1), ∀ t ∈ Icc (r i.castSucc) (r i.succ), S (g i) t := by
  choose g hg using fun t : Icc (0 : ℝ) 1 => h t t.2
  choose ε hε hball using fun t => Metric.mem_nhdsWithin_iff.1 (hg t)
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun t : Icc (0 : ℝ) 1 => Metric.ball (t : ℝ) (ε t)) (fun _ => Metric.isOpen_ball)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε ⟨t, ht⟩)⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hpos : (0 : ℝ) < N + 1 := by positivity
  let r : Fin (N + 2) → ℝ := fun i => i / (N + 1)
  have hr : StrictMono r := fun i j hij => div_lt_div_of_pos_right (Nat.cast_lt.2 hij) hpos
  have h0 : r 0 = 0 := by simp [r]
  have h1 : r (Fin.last (N + 1)) = 1 := by simp [r, div_self hpos.ne']
  have hmem (i) : r i ∈ Icc (0 : ℝ) 1 :=
    ⟨h0.symm.trans_le (hr.monotone (Fin.zero_le _)), (hr.monotone (Fin.le_last _)).trans_eq h1⟩
  choose t ht using fun i : Fin (N + 1) => hcov _ (hmem i.castSucc)
  refine ⟨N, r, fun i => g (t i), h0, h1, hr, fun i s hs => hball _ ⟨ht i ?_,
    (hmem _).1.trans hs.1, hs.2.trans (hmem _).2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
  refine (sub_le_sub_right hs.2 _).trans_lt (lt_of_eq_of_lt ?_ hN)
  simp only [r, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring
