import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small moves of the vertices of embedded triangles

Embedded triangles stay embedded under every sufficiently small move of their vertices, so the
interior vertices of a spanning disc may be moved freely by a small amount.

## Main results

* `Canon.PLDisc.IsEmbedded.exists_perturb`
* `Canon.PLDisc.IsSpanningDisc.exists_perturb`
-/

namespace Canon.PLDisc

open Finset TriangleSurface

variable {α E : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Finset (Finset α)} {x : α → E}

/-- A difference of two weights, one on each of two triangles of `T`, scaled to total variation
one: it vanishes off both, is nonnegative off the second and nonpositive off the first. -/
private def differences (T : Finset (Finset α)) : Set (vertices T → ℝ) :=
  {d | ∑ v, |d v| = 1 ∧ ∑ v, d v = 0} ∩
    ⋃ p ∈ T ×ˢ T, {d | ∀ v : vertices T, (v.1 ∉ p.2 → 0 ≤ d v) ∧ (v.1 ∉ p.1 → d v ≤ 0)}

private theorem isCompact_differences : IsCompact (differences T) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_biUnion_finset fun p _ => ?_)
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => ?_
    by_cases h2 : v.1 ∈ p.2 <;> by_cases h1 : v.1 ∈ p.1 <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, true_implies, false_implies,
        true_and, and_true, Set.ofPred_true, Set.ofPred_and]
    · exact isClosed_univ
    · exact isClosed_le (continuous_apply v) continuous_const
    · exact isClosed_le continuous_const (continuous_apply v)
    · exact (isClosed_le continuous_const (continuous_apply v)).inter
        (isClosed_le (continuous_apply v) continuous_const)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun d hd => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun v => (single_le_sum (fun u _ => abs_nonneg (d u)) (mem_univ v)).trans hd.1.1.le

/-- No such difference places to zero on embedded triangles. -/
private theorem sum_ne_zero (h : IsEmbedded T x) {d : vertices T → ℝ} (hd : d ∈ differences T) :
    ∑ v, d v • x v ≠ 0 := by
  obtain ⟨⟨habs, hsum⟩, hp⟩ := hd
  obtain ⟨⟨s, t⟩, hst, hd⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨hs, ht⟩ := mem_product.1 hst
  intro h0
  let D : α → ℝ := fun v => if hv : v ∈ vertices T then d ⟨v, hv⟩ else 0
  have hsub : ∀ {u}, u ∈ T → u ⊆ vertices T := fun hu v hv => mem_vertices.2 ⟨_, hu, hv⟩
  have hD : ∀ v : vertices T, D v = d v := fun v => dif_pos v.2
  have hoff : ∀ v, v ∉ s → D v ≤ 0 := fun v hv => by
    by_cases hvV : v ∈ vertices T
    · simpa [D, hvV] using (hd ⟨v, hvV⟩).2 hv
    · simp [D, hvV]
  have hoff' : ∀ v, v ∉ t → 0 ≤ D v := fun v hv => by
    by_cases hvV : v ∈ vertices T
    · simpa [D, hvV] using (hd ⟨v, hvV⟩).1 hv
    · simp [D, hvV]
  have hpos : ∀ v, 0 ≤ 2 * max (D v) 0 := fun v => by positivity
  have hneg : ∀ v, 0 ≤ 2 * max (-D v) 0 := fun v => by positivity
  have sums : ∀ f : α → ℝ, (∀ v, v ∉ s → f v = 0) → ∑ v ∈ s, f v = ∑ v : vertices T, f v :=
    fun f hf => by rw [sum_coe_sort (vertices T) f, sum_subset (hsub hs) fun v _ hv => hf v hv]
  have hw : IsWeight s fun v => 2 * max (D v) 0 := ⟨hpos, fun v hv => by simp [hoff v hv], by
    rw [sums _ fun v hv => by simp [hoff v hv]]
    have e : ∀ r : ℝ, 2 * max r 0 = |r| + r := fun r => by
      rcases le_total 0 r with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos, two_mul]
    simp only [e, hD, sum_add_distrib, habs, hsum, add_zero]⟩
  have hw' : IsWeight t fun v => 2 * max (-D v) 0 := ⟨hneg, fun v hv => by simp [hoff' v hv], by
    rw [sum_subset (hsub ht) fun v _ hv => by simp [hoff' v hv], ← sum_coe_sort (vertices T)]
    have e : ∀ r : ℝ, 2 * max (-r) 0 = |r| - r := fun r => by
      rcases le_total 0 r with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos, two_mul]; ring
    simp only [e, hD, sum_sub_distrib, habs, hsum, sub_zero]⟩
  have heq := h.weight_eq hs ht hw hw' (by
    rw [sum_subset (hsub hs) fun v _ hv => by simp [hoff v hv],
      sum_subset (hsub ht) fun v _ hv => by simp [hoff' v hv], ← sub_eq_zero, ← sum_sub_distrib,
      ← sum_coe_sort (vertices T)]
    refine Eq.trans (sum_congr rfl fun v _ => ?_)
      ((smul_sum (r := (2 : ℝ)) (f := fun v : vertices T => d v • x v)).symm.trans
        (by rw [h0, smul_zero]))
    rw [← sub_smul, ← mul_sub, max_zero_sub_max_neg_zero_eq_self, hD, smul_smul])
  have : ∀ v : vertices T, d v = 0 := fun v => by
    have := congrFun heq v.1
    simp only [hD] at this
    rcases le_total 0 (d v) with h | h <;> simp [h] at this <;> linarith
  simp [this] at habs

/-- Embedded triangles stay embedded when every vertex moves a little. -/
theorem IsEmbedded.exists_perturb (h : IsEmbedded T x) :
    ∃ ε > 0, ∀ y : α → E, (∀ v ∈ vertices T, ‖y v - x v‖ < ε) → IsEmbedded T y := by
  obtain ⟨c, hc, hle⟩ : ∃ c > 0, ∀ d ∈ differences T, c ≤ ‖∑ v : vertices T, d v • x v‖ :=
    isCompact_differences.exists_forall_le' (a := (0 : ℝ))
      (f := fun d : vertices T → ℝ => ‖∑ v, d v • x v‖) (by fun_prop)
      fun d hd => norm_pos_iff.2 (sum_ne_zero h hd)
  refine ⟨c, hc, fun y hy => .of_weight_eq h.card_eq fun s hs t ht w w' hw hw' e => ?_⟩
  by_contra hne
  have hsub : ∀ {u}, u ∈ T → u ⊆ vertices T := fun hu v hv => mem_vertices.2 ⟨_, hu, hv⟩
  obtain ⟨hwV, hwy⟩ := hw.mono (x := y) (hsub hs)
  obtain ⟨hwV', hwy'⟩ := hw'.mono (x := y) (hsub ht)
  set M := ∑ v : vertices T, |w v - w' v|
  have hM : 0 < M := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
    have hvV : v ∈ vertices T := by
      by_contra hvV
      exact hv (by rw [hwV.eq_zero v hvV, hwV'.eq_zero v hvV])
    exact sum_pos' (fun _ _ => abs_nonneg _)
      ⟨⟨v, hvV⟩, mem_univ _, abs_pos.2 (sub_ne_zero.2 hv)⟩
  have hd : (fun v : vertices T => (w v - w' v) / M) ∈ differences T := by
    refine ⟨⟨?_, ?_⟩, Set.mem_iUnion₂.2 ⟨(s, t), mem_product.2 ⟨hs, ht⟩, fun v => ⟨?_, ?_⟩⟩⟩
    · simp only [abs_div, abs_of_pos hM, ← sum_div]
      exact div_self hM.ne'
    · rw [← sum_div, sum_sub_distrib, sum_coe_sort (vertices T) w,
        sum_coe_sort (vertices T) w', hwV.sum_eq, hwV'.sum_eq, sub_self, zero_div]
    · exact fun hv => div_nonneg (by simp [hw'.eq_zero _ hv, hw.nonneg]) hM.le
    · exact fun hv => div_nonpos_of_nonpos_of_nonneg (by simp [hw.eq_zero _ hv, hw'.nonneg]) hM.le
  have h0 : ∑ v : vertices T, ((w v - w' v) / M) • y v = 0 := by
    simp only [div_eq_inv_mul, mul_smul, ← smul_sum, sub_smul, sum_sub_distrib]
    rw [sum_coe_sort (vertices T) fun v => w v • y v,
      sum_coe_sort (vertices T) fun v => w' v • y v, hwy, hwy', e, sub_self, smul_zero]
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero
    (s := univ) (f := fun v : vertices T => |(w v - w' v) / M|) (by rw [hd.1.1]; exact one_ne_zero)
  refine (hle _ hd).not_gt ?_
  calc ‖∑ v : vertices T, ((w v - w' v) / M) • x v‖
      = ‖∑ v : vertices T, ((w v - w' v) / M) • (x v - y v)‖ := by
        simp only [smul_sub, sum_sub_distrib, h0, sub_zero]
    _ ≤ ∑ v : vertices T, |(w v - w' v) / M| * ‖x v - y v‖ :=
        (norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => by rw [norm_smul, Real.norm_eq_abs])
    _ < ∑ v : vertices T, |(w v - w' v) / M| * c := by
        refine sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left
          (by rw [norm_sub_rev]; exact (hy v v.2).le) (abs_nonneg _)) ⟨u, mem_univ _, ?_⟩
        rw [norm_sub_rev]
        exact mul_lt_mul_of_pos_left (hy u u.2) ((abs_nonneg _).lt_of_ne' hu)
    _ = c := by rw [← sum_mul, hd.1.1, one_mul]

/-- The vertices of a spanning disc off its polygon may be moved freely by a small amount. -/
theorem IsSpanningDisc.exists_perturb {m : ℕ} {p : ℕ → E} (h : IsSpanningDisc T x m p) :
    ∃ ε > 0, ∀ y : α → E, (∀ v ∈ vertices T, ‖y v - x v‖ < ε) →
      (∀ v ∈ vertices (boundary T), y v = x v) → IsSpanningDisc T y m p := by
  obtain ⟨ε, hε, H⟩ := h.toIsEmbedded.exists_perturb
  refine ⟨ε, hε, fun y hy hb => ⟨H y hy, h.degree_le, h.connected, h.acyclic, ?_⟩⟩
  rw [← h.boundary_image]
  exact Set.image_congr fun e he => Set.image_congr fun v hv =>
    hb v (mem_vertices.2 ⟨e, mem_coe.1 he, hv⟩)

end Canon.PLDisc
