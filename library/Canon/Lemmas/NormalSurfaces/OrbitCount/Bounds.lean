/-
Counting the orbits of interval pairings: the sizes of the states.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Sound
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# The sizes of the states

Along the steps the bound and the number of pairings do not grow, the lists of jumps grow by a
bounded number of entries a step, their positions stay below the bound of the start, and the
absolute values of their entries grow by a bounded factor a step.
-/

namespace NormalSurfaces.OrbitCount

/-- The sum of the absolute values of the jumps. -/
def absSum (J : List (ℕ × ℤ)) : ℕ := (J.map fun j => j.2.natAbs).sum

/-- A sum of integers is at most the sum of their absolute values. -/
theorem natAbs_sum_le (l : List ℤ) : l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le a _).trans (Nat.add_le_add_left ih _)

/-- The sum over a filtered list is no larger. -/
theorem absSum_filter_le (J : List (ℕ × ℤ)) (f : ℕ × ℤ → Bool) : absSum (J.filter f) ≤ absSum J :=
  (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- The absolute sum of two lists. -/
theorem absSum_append (J J' : List (ℕ × ℤ)) : absSum (J ++ J') = absSum J + absSum J' := by
  simp [absSum]

/-- A value is at most the absolute sum. -/
theorem natAbs_valueAt_le (J : List (ℕ × ℤ)) (i : ℕ) : (valueAt J i).natAbs ≤ absSum J := by
  refine (natAbs_sum_le _).trans ?_
  rw [List.map_map]
  exact absSum_filter_le J _

/-- A single jump is at most the absolute sum. -/
theorem natAbs_le_absSum {J : List (ℕ × ℤ)} {j : ℕ × ℤ} (hj : j ∈ J) :
    j.2.natAbs ≤ absSum J :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)

/-- A sum of bounded multiples is at most the multiple of the absolute sum. -/
theorem natAbs_sum_smul_le (J : List (ℕ × ℤ)) (c : ℕ × ℤ → ℕ) {C : ℕ} (hc : ∀ j ∈ J, c j ≤ C) :
    ((J.map fun j => c j • j.2).sum).natAbs ≤ C * absSum J := by
  refine (natAbs_sum_le _).trans ?_
  rw [List.map_map, absSum]
  induction J with
  | nil => simp
  | cons j J ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.mul_add, nsmul_eq_mul,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hc j List.mem_cons_self))
      (ih fun x hx => hc x (List.mem_cons_of_mem _ hx))

/-- Folding keeps the positions at most the cut, adds at most three jumps and multiplies the
absolute sum by a bounded factor. -/
theorem fold_bounds {g : Pairing} (hg : g.IsNormal) {e : ℕ} (he : g.high ≤ e) (heN : e ≤ g.top)
    (J : List (ℕ × ℤ)) :
    (fold g e J).length ≤ J.length + 3 ∧ (∀ j ∈ fold g e J, j.1 ≤ e) ∧
      absSum (fold g e J) ≤ (2 * g.top + 5) * absSum J := by
  obtain ⟨hw, hn⟩ := hg
  set items := (e, valueAt J e) ::
    J.filter fun j => decide (e < j.1) && decide (j.1 < g.top) with hitems
  have hlen : (J.filter fun j => j.1 < e).length +
      (J.filter fun j => decide (e < j.1) && decide (j.1 < g.top)).length ≤ J.length := by
    induction J with
    | nil => simp
    | cons j J ih =>
      simp only [List.filter_cons, List.length_cons]
      split_ifs with h₁ h₂ <;> simp_all <;> omega
  have hrange : ∀ j ∈ items, e ≤ j.1 ∧ j.1 ≤ g.top := by
    intro j hj
    simp only [hitems, List.mem_cons, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with rfl | ⟨-, h₁, h₂⟩ <;> omega
  have hsum : absSum items ≤ 2 * absSum J := by
    have h₁ := natAbs_valueAt_le J e
    have h₂ := absSum_filter_le J fun j => decide (e < j.1) && decide (j.1 < g.top)
    simp only [hitems, absSum, List.map_cons, List.sum_cons] at *
    omega
  have htotal : ((items.map Prod.snd).sum).natAbs ≤ 2 * absSum J :=
    (natAbs_sum_le _).trans (by rw [List.map_map]; exact hsum)
  have hkept := absSum_filter_le J fun j => decide (j.1 < e)
  unfold fold
  simp only [← hitems]
  cases hrev : g.rev
  · simp only [hrev, Bool.false_eq_true, if_false] at hn ⊢
    have hts : g.shift = g.high - g.low := rfl
    have ht : 0 < g.shift := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_map, hitems] at *
      omega
    · intro j hj
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons,
        List.mem_map] at hj
      rcases hj with ⟨-, h⟩ | rfl | rfl | ⟨k, hk, rfl⟩
      · omega
      · simp only; omega
      · have := Nat.mod_lt (g.top - e) ht
        simp only; omega
      · have := Nat.mod_lt (k.1 - e) ht
        simp only; omega
    · rw [absSum_append]
      have h₁ : ((items.map fun j : ℕ × ℤ =>
          ((g.top - e) / g.shift - (j.1 - e) / g.shift) • j.2).sum).natAbs ≤
          g.top * (2 * absSum J) := by
        refine (natAbs_sum_smul_le items _ (C := g.top) fun j _ => ?_).trans
          (Nat.mul_le_mul_left _ hsum)
        exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
      simp only [absSum, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        Int.natAbs_neg] at *
      nlinarith
  · simp only [hrev, if_true] at hn ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_map, hitems] at *
      omega
    · intro j hj
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons,
        List.mem_map] at hj
      rcases hj with ⟨-, h⟩ | rfl | ⟨k, hk, rfl⟩
      · omega
      · simp only; omega
      · have := hrange k hk
        simp only [Pairing.top] at *
        omega
    · rw [absSum_append]
      simp only [absSum, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        Int.natAbs_neg] at *
      nlinarith

/-- The jumps of `n` marked intervals inside `[0, B]`. -/
theorem markJumps_bounds (L : List (ℕ × ℕ)) {B : ℕ} (hL : ∀ l ∈ L, l.1 ≤ l.2 ∧ l.2 ≤ B) :
    (markJumps L).length = 2 * L.length ∧ (∀ j ∈ markJumps L, j.1 ≤ B) ∧
      absSum (markJumps L) = 2 * L.length := by
  induction L with
  | nil => simp [markJumps, absSum]
  | cons l L ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hl := hL l List.mem_cons_self
    rw [show markJumps (l :: L) = [(l.1, 1), (l.2, -1)] ++ markJumps L from rfl]
    refine ⟨by simp [h₁]; omega, ?_, by rw [absSum_append, h₃]; simp [absSum]; omega⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro j ((rfl | rfl) | hj)
    · simp only; omega
    · simp only; omega
    · exact h₂ j hj

/-- A normal form marks at most one interval. -/
theorem Pairing.length_normalise_le (p : Pairing) : p.normalise.2.length ≤ 1 := by
  unfold Pairing.normalise
  simp only
  split_ifs <;> simp

/-- A move down marks at most one interval. -/
theorem Pairing.length_transmit_le (g p : Pairing) : (Pairing.transmit g p).2.length ≤ 1 := by
  unfold Pairing.transmit
  split
  · exact Pairing.length_normalise_le _
  · simp

namespace State

/-- The size bounds of a state: `N` bounds the positions, `k` the pairings, `l` the lengths of the
lists of jumps, `L` the number of orbits found and `S` the absolute values. -/
structure Within (s : State ℤ) (N k l L S : ℕ) : Prop where
  /-- The bound does not exceed `N`. -/
  bound_le : s.bound ≤ N
  /-- There are at most `k` pairings. -/
  length_le : s.pairings.length ≤ k
  /-- The jumps of the weight are few. -/
  weight_le : s.weight.length ≤ l
  /-- The jumps of the marks are few. -/
  mark_le : s.mark.length ≤ l
  /-- The jumps of the weight lie at most at `N`. -/
  weight_pos : ∀ j ∈ s.weight, j.1 ≤ N
  /-- The jumps of the marks lie at most at `N`. -/
  mark_pos : ∀ j ∈ s.mark, j.1 ≤ N
  /-- The weights are small. -/
  weight_sum : absSum s.weight < S
  /-- The marks are small. -/
  mark_sum : absSum s.mark < S
  /-- The orbits found are few. -/
  found_le : s.found.length ≤ L
  /-- Their numbers and weights are small. -/
  found_small : ∀ x ∈ s.found, x.1 ≤ N ∧ x.2.1.natAbs < S

variable {s : State ℤ} {N k l L S : ℕ}

/-- Adding `2 k` to a number below `S` and multiplying stays below the next bound. -/
theorem grow_lt {N k S a : ℕ} (ha : a < S) :
    (2 * N + 5) * (a + 2 * k) < (2 * N + 6) * (2 * k + 3) * S := by
  have hk : 2 * k ≤ 2 * k * S := Nat.le_mul_of_pos_right _ (by omega)
  calc (2 * N + 5) * (a + 2 * k) ≤ (2 * N + 6) * (a + 2 * k) :=
        Nat.mul_le_mul_right _ (by omega)
    _ < (2 * N + 6) * (S + 2 * k * S) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ ≤ _ := by
        rw [Nat.mul_assoc (2 * N + 6) (2 * k + 3) S]
        refine Nat.mul_le_mul_left _ ?_
        rw [Nat.add_mul (2 * k) 3 S]
        omega

/-- Moving down by a leader keeps the bounds, with a few more jumps and a bounded factor. -/
theorem Within.leadStep (h : s.Within N k l L S) (hs : s.IsValid) {g : Pairing}
    (hg : g ∈ s.pairings) (hgtop : g.top = s.bound) :
    (s.leadStep g).Within N k (l + 2 * k + 3) (L + 2 * l + 1)
      ((2 * N + 6) * (2 * k + 3) * S) := by
  have hC : S ≤ (2 * N + 6) * (2 * k + 3) * S := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨hgn, -⟩ := hs.1 g hg
  set moved := (s.pairings.erase g).map (Pairing.transmit g) with hmoved
  have hspec : ∀ p ∈ s.pairings.erase g, _ := fun p hp =>
    Pairing.transmit_spec hgn (hs.1 p (List.mem_of_mem_erase hp)).1
      ((hs.1 p (List.mem_of_mem_erase hp)).2.trans hgtop.ge)
  have hps : ∀ q ∈ moved.filterMap Prod.fst, q.top ≤ g.top := by
    intro q hq
    simp only [hmoved, List.mem_filterMap, List.mem_map] at hq
    obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := hq
    exact ((hspec p hp).1 q hpq).2
  have hLv : ∀ x ∈ moved.flatMap Prod.snd, x.1 ≤ x.2 ∧ x.2 ≤ N := by
    intro x hx
    simp only [hmoved, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨p, hp, rfl⟩, hx⟩ := hx
    have := (hspec p hp).2.1 x hx
    have := h.bound_le
    omega
  have hmk : (moved.flatMap Prod.snd).length + 1 ≤ k := by
    have h₁ : (moved.flatMap Prod.snd).length ≤ moved.length := by
      rw [List.length_flatMap]
      refine (List.sum_le_card_nsmul _ 1 ?_).trans (by simp)
      simp only [hmoved, List.map_map, List.mem_map]
      rintro _ ⟨p, -, rfl⟩
      exact Pairing.length_transmit_le g p
    have h₂ : moved.length + 1 = s.pairings.length := by
      rw [hmoved, List.length_map, List.length_erase_of_mem hg]
      have := List.length_pos_of_mem hg
      omega
    have := h.length_le
    omega
  obtain ⟨h₁, h₂, h₃⟩ := markJumps_bounds _ hLv
  set e := max g.high (maxTop (moved.filterMap Prod.fst))
  have hhigh : g.high ≤ e := le_max_left _ _
  have hetop : e ≤ g.top := max_le (Nat.le_add_right _ _) (maxTop_le_iff.2 hps)
  have heN : e ≤ N := (hetop.trans hgtop.le).trans h.bound_le
  have hgN : g.top ≤ N := hgtop.le.trans h.bound_le
  obtain ⟨w₁, w₂, w₃⟩ := fold_bounds hgn hhigh hetop s.weight
  obtain ⟨m₁, m₂, m₃⟩ := fold_bounds hgn hhigh hetop
      (s.mark ++ markJumps (moved.flatMap Prod.snd))
  refine ⟨heN, ?_, ?_, ?_, fun j hj => (w₂ j hj).trans heN, fun j hj => (m₂ j hj).trans heN,
    ?_, ?_, ?_, fun x hx => ⟨(h.found_small x hx).1, (h.found_small x hx).2.trans_le hC⟩⟩
  · show ((g.cut e).toList ++ moved.filterMap Prod.fst).length ≤ k
    rw [List.length_append]
    have h4 : (g.cut e).toList.length ≤ 1 := by cases g.cut e <;> simp
    have h5 := List.length_filterMap_le Prod.fst moved
    have h6 : moved.length = s.pairings.length - 1 := by
      rw [hmoved, List.length_map, List.length_erase_of_mem hg]
    have := List.length_pos_of_mem hg
    have := h.length_le
    omega
  · exact w₁.trans (by have := h.weight_le; omega)
  · refine m₁.trans ?_
    rw [List.length_append, h₁]
    have := h.mark_le
    omega
  · refine lt_of_le_of_lt w₃ ?_
    have := h.weight_sum
    exact (Nat.mul_le_mul (show 2 * g.top + 5 ≤ 2 * N + 5 by omega)
      (Nat.le_add_right _ (2 * k))).trans_lt (grow_lt this)
  · refine lt_of_le_of_lt m₃ ?_
    rw [absSum_append, h₃]
    have := h.mark_sum
    calc (2 * g.top + 5) * (absSum s.mark + 2 * (moved.flatMap Prod.snd).length)
        ≤ (2 * N + 5) * (absSum s.mark + 2 * k) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ < _ := grow_lt this
  · exact h.found_le.trans (by omega)

/-- One step keeps the bounds, with a few more jumps and a bounded factor. -/
theorem Within.step (h : s.Within N k l L S) (hs : s.IsValid) :
    s.step.Within N k (l + 2 * k + 3) (L + 2 * l + 1) ((2 * N + 6) * (2 * k + 3) * S) := by
  have hC : S ≤ (2 * N + 6) * (2 * k + 3) * S := Nat.le_mul_of_pos_left _ (by positivity)
  unfold State.step
  split
  · rename_i r hr
    have hmem := List.mem_of_mem_head? hr
    simp only [mergeable, List.mem_flatMap, List.mem_map, List.mem_filter] at hmem
    obtain ⟨p, hp, q, ⟨hq, hm⟩, rfl⟩ := hmem
    obtain ⟨hpn, hpt⟩ := hs.1 p hp
    obtain ⟨hqn, hqt⟩ := hs.1 q (List.mem_of_mem_erase hq)
    obtain ⟨-, -, hL⟩ := Pairing.merge_valid hpn hqn hm
    have hb := h.bound_le
    obtain ⟨h₁, h₂, h₃⟩ := markJumps_bounds (B := N) _ fun x hx =>
      ⟨(hL x hx).1, (hL x hx).2.trans (by omega)⟩
    have hlen : (Pairing.merge p q).2.length ≤ 1 := by
      simp only [Pairing.merge]
      split <;> simp
    have hk : 0 < k := lt_of_lt_of_le (List.length_pos_of_mem hp) h.length_le
    refine ⟨h.bound_le, ?_, by simp only [mergeStep]; have := h.weight_le; omega, ?_,
      h.weight_pos, ?_, h.weight_sum.trans_le hC, ?_,
      by simp only [mergeStep]; have := h.found_le; omega,
      fun x hx => ⟨(h.found_small x hx).1, (h.found_small x hx).2.trans_le hC⟩⟩
    · simp only [mergeStep, List.length_cons]
      have := h.length_le
      rw [List.length_erase_of_mem hq, List.length_erase_of_mem hp]
      have := List.length_pos_of_mem hp
      have := List.length_pos_of_mem hq
      rw [List.length_erase_of_mem hp] at this
      omega
    · simp only [mergeStep, List.length_append]
      have := h.mark_le
      omega
    · intro j hj
      simp only [mergeStep, List.mem_append] at hj
      exact hj.elim (h.mark_pos j) (h₂ j)
    · simp only [mergeStep, absSum_append]
      have := h.mark_sum
      have h4 := grow_lt (N := N) (k := k) this
      have h5 : absSum s.mark + 2 * k ≤ (2 * N + 5) * (absSum s.mark + 2 * k) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  split
  · rename_i hlt
    refine ⟨le_trans hlt.le h.bound_le, h.length_le, ?_, ?_, fun j hj => h.weight_pos j
      (List.mem_of_mem_filter hj), fun j hj => h.mark_pos j (List.mem_of_mem_filter hj),
      ((absSum_filter_le _ _).trans_lt h.weight_sum).trans_le hC,
      ((absSum_filter_le _ _).trans_lt h.mark_sum).trans_le hC, ?_, ?_⟩
    · simp only [staticStep]
      exact (List.length_filter_le _ _).trans (by have := h.weight_le; omega)
    · simp only [staticStep]
      exact (List.length_filter_le _ _).trans (by have := h.mark_le; omega)
    · simp only [staticStep, List.length_append, List.length_map]
      have hd : ∀ l : List ℕ, l.dedup.length ≤ l.length := fun l =>
        (List.dedup_sublist l).length_le
      have h₄ := h.found_le
      refine le_trans (Nat.add_le_add h₄ ((hd _).trans
        (Nat.succ_le_succ (List.length_filter_le _ _)))) ?_
      simp only [List.length_append, List.length_map]
      have := h.weight_le
      have := h.mark_le
      omega
    · simp only [staticStep, List.mem_append, List.mem_map]
      rintro x (hx | ⟨b, -, rfl⟩)
      · exact ⟨(h.found_small x hx).1, (h.found_small x hx).2.trans_le hC⟩
      · refine ⟨(Nat.sub_le _ _).trans ?_,
          ((natAbs_valueAt_le _ _).trans_lt h.weight_sum).trans_le hC⟩
        exact (Nat.le_of_not_lt fun h' => lt_irrefl _ ((lt_foldl_min_iff _ _ _).1 h').1).trans
          h.bound_le
  split
  · rename_i g hg
    exact h.leadStep hs (leader_eq_some hg).1 (leader_eq_some hg).2.1
  · exact ⟨h.bound_le, h.length_le, h.weight_le.trans (by omega), h.mark_le.trans (by omega),
      h.weight_pos, h.mark_pos, h.weight_sum.trans_le hC, h.mark_sum.trans_le hC,
      h.found_le.trans (by omega),
      fun x hx => ⟨(h.found_small x hx).1, (h.found_small x hx).2.trans_le hC⟩⟩

/-- The bounds after any number of steps. -/
theorem Within.iterate (h : s.Within N k l L S) (hs : s.IsValid) (m : ℕ) :
    (State.step^[m] s).Within N k (l + m * (2 * k + 3)) (L + m * (2 * (l + m * (2 * k + 3)) + 1))
      (((2 * N + 6) * (2 * k + 3)) ^ m * S) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨b, p, w, mk, wp, mp, ws, ms, f, fs⟩ := ih.step (iterate_step_spec hs m).1
    have hpow : (2 * N + 6) * (2 * k + 3) * (((2 * N + 6) * (2 * k + 3)) ^ m * S) =
        ((2 * N + 6) * (2 * k + 3)) ^ (m + 1) * S := by ring
    have hl : l + m * (2 * k + 3) + 2 * k + 3 = l + (m + 1) * (2 * k + 3) := by ring
    rw [hpow] at ws ms fs
    rw [hl] at w mk
    refine ⟨b, p, w, mk, wp, mp, ws, ms, f.trans ?_, fs⟩
    nlinarith

/-- The bounds at the start, from bounds on the given jumps. -/
theorem within_start {ps : List Pairing}
    (hps : ∀ p ∈ ps, p.low + p.width ≤ N ∧ p.high + p.width ≤ N) {weight mark : List (ℕ × ℤ)}
    (hw : ∀ j ∈ weight, j.1 ≤ N) (hm : ∀ j ∈ mark, j.1 ≤ N) :
    (start N ps weight mark).Within N ps.length (weight.length + mark.length + 2 * ps.length) 0
      (absSum weight + absSum mark + 2 * ps.length + 1) := by
  set L := (ps.map Pairing.normalise).flatMap Prod.snd with hL
  have hlen : L.length ≤ ps.length := by
    rw [hL, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 1 ?_).trans (by simp)
    simp only [List.map_map, List.mem_map]
    rintro _ ⟨p, -, rfl⟩
    exact Pairing.length_normalise_le p
  obtain ⟨h₁, h₂, h₃⟩ := markJumps_bounds (B := N) L fun x hx => by
    simp only [hL, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨q, hq, rfl⟩, hx⟩ := hx
    exact (Pairing.normalise_valid (hps q hq).1 (hps q hq).2).2 x hx
  refine ⟨le_rfl, ?_, ?_, ?_, hw, ?_, ?_, ?_, Nat.le_refl 0, fun x hx => by simp [start] at hx⟩
  · exact (List.length_filterMap_le _ _).trans (List.length_map ..).le
  · simp only [start]; omega
  · simp only [start, List.length_append, ← hL]; omega
  · intro j hj
    simp only [start, List.mem_append, ← hL] at hj
    exact hj.elim (hm j) (h₂ j)
  · simp only [start]; omega
  · simp only [start, absSum_append, ← hL]; omega

/-- The numbers in the pairings of a valid state are at most the bound. -/
theorem IsValid.fields_le (hs : s.IsValid) {p : Pairing} (hp : p ∈ s.pairings) :
    p.low ≤ s.bound ∧ p.high ≤ s.bound ∧ p.width ≤ s.bound := by
  obtain ⟨hn, htop⟩ := hs.1 p hp
  have := hn.low_lt_high
  simp only [Pairing.top] at htop
  omega

end State

end NormalSurfaces.OrbitCount
