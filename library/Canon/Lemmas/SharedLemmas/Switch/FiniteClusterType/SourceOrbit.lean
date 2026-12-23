import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.PositivePoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A periodic orbit of the source sequence

If the coordinates of a positive real point take finitely many values under mutations, then mutating
again and again at the sources of an acyclic part gives a periodic sequence, and the sums of the
logarithms over a period form a positive vector that shows the part to be dominant.

## Main declarations

* `SharedLemmas.ClusterType.foldl_mutate_round`: one round of mutations at the sources.
* `SharedLemmas.ClusterType.dominantOn_of_finite_coord`: an acyclic part is dominant when the
  coordinates take finitely many values.
-/

open Cluster Cluster.FiniteType

namespace SharedLemmas.ClusterType

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- One round of mutations at the indices of an acyclic part, taken in the order of a rank:
the matrix on the part comes back, and the logarithms follow the source recurrence. -/
theorem foldl_mutate_round (hB : Symmetrizes d B) {S : Finset ι} (r : ι → ℤ)
    (hr : ∀ i ∈ S, ∀ j ∈ S, 0 < B i j → r i < r j) :
    ∀ (l : List ι) (P : Finset ι) (p : PositivePoint ι),
      l.Nodup → l.Pairwise (fun a b => r a ≤ r b) → (∀ k ∈ l, k ∉ P) →
      (∀ i, i ∈ S ↔ i ∈ P ∨ i ∈ l) → (∀ i ∈ P, ∀ k ∈ l, r i ≤ r k) →
      (∀ i ∈ S, ∀ j ∈ S, p.matrix i j = if i ∈ P ↔ j ∈ P then B i j else -B i j) →
      (∀ i, i ∉ S → p.coord i = 1) →
      (∀ i ∈ S, ∀ j ∈ S, (l.foldl PositivePoint.mutate p).matrix i j = B i j) ∧
      (∀ i, i ∉ l → (l.foldl PositivePoint.mutate p).coord i = p.coord i) ∧
      ∀ k ∈ l, Real.log ((l.foldl PositivePoint.mutate p).coord k) + Real.log (p.coord k) =
        Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| *
          Real.log (if r i < r k then (l.foldl PositivePoint.mutate p).coord i
            else p.coord i))) := by
  intro l
  induction l with
  | nil =>
    intro P p _ _ _ hS _ hp _
    refine ⟨fun i hi j hj => ?_, fun _ _ => rfl, fun k hk => absurd hk List.not_mem_nil⟩
    have hiP : i ∈ P := ((hS i).1 hi).resolve_right List.not_mem_nil
    have hjP : j ∈ P := ((hS j).1 hj).resolve_right List.not_mem_nil
    exact (hp i hi j hj).trans (if_pos (iff_of_true hiP hjP))
  | cons k l ih =>
    intro P p hnd hpw hdisj hS hPl hp hp1
    obtain ⟨hkl, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hkr, hpw'⟩ := List.pairwise_cons.1 hpw
    have hkP : k ∉ P := hdisj k List.mem_cons_self
    have hkS : k ∈ S := (hS k).2 (Or.inr List.mem_cons_self)
    -- `k` is a source of the current matrix on `S`
    have hsrc : ∀ j ∈ S, p.matrix j k ≤ 0 := by
      intro j hj
      rw [hp j hj k hkS]
      by_cases hjP : j ∈ P
      · rw [if_neg fun h => hkP (h.1 hjP)]
        have : ¬ 0 < B k j := fun hp => absurd (hr k hkS j hj hp)
          (not_lt.2 (hPl j hjP k List.mem_cons_self))
        have := hB.pos_iff k j
        omega
      · rw [if_pos (iff_of_false hjP hkP)]
        by_contra hc
        have hlt := hr j hj k hkS (by omega)
        rcases List.mem_cons.1 (((hS j).1 hj).resolve_left hjP) with rfl | hjl
        · exact lt_irrefl _ hlt
        · exact absurd (hkr j hjl) (not_le.2 hlt)
    have habs : ∀ j ∈ S, ((-p.matrix j k).toNat : ℝ) = |(B j k : ℝ)| := by
      intro j hj
      have h1 : ((-p.matrix j k).toNat : ℤ) = |B j k| := by
        have h0 := hsrc j hj
        rw [Int.toNat_of_nonneg (by omega), ← abs_of_nonpos h0, hp j hj k hkS]
        split_ifs <;> simp
      rw [← Int.cast_abs, ← h1]
      norm_cast
    have hne : ∀ i, i ≠ k → (p.mutate k).coord i = p.coord i := fun i => p.coord_mutate_of_ne k
    have hlog : Real.log ((p.mutate k).coord k) + Real.log (p.coord k) =
        Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| * Real.log (p.coord i))) := by
      have hp1' : ∏ j, p.coord j ^ (p.matrix j k).toNat = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hj : j ∈ S
        · rw [Int.toNat_of_nonpos (hsrc j hj), pow_zero]
        · rw [hp1 j hj, one_pow]
      have hp2 : ∏ j, p.coord j ^ (-p.matrix j k).toNat =
          ∏ j ∈ S, p.coord j ^ (-p.matrix j k).toNat := by
        refine (Finset.prod_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
        rw [hp1 j hj, one_pow]
      have hp3 : 0 < ∏ j ∈ S, p.coord j ^ (-p.matrix j k).toNat :=
        Finset.prod_pos fun j _ => pow_pos (p.coord_pos j) _
      rw [p.coord_mutate_self, hp1', hp2, Real.log_div (by positivity) (p.coord_pos k).ne',
        sub_add_cancel]
      congr 2
      rw [← Real.exp_log hp3, Real.log_prod fun j _ => (pow_pos (p.coord_pos j) _).ne']
      refine congrArg Real.exp (Finset.sum_congr rfl fun j hj => ?_)
      rw [Real.log_pow, habs j hj]
    obtain ⟨hM, hout, hrec⟩ := ih (insert k P) (p.mutate k) hnd' hpw'
      (fun x hx h => (Finset.mem_insert.1 h).elim (fun h => hkl (h ▸ hx))
        (hdisj x (List.mem_cons_of_mem _ hx)))
      (fun i => by rw [hS i, List.mem_cons, Finset.mem_insert]; tauto)
      (fun i hi x hx => (Finset.mem_insert.1 hi).elim (fun h => h ▸ hkr x hx)
        (fun h => hPl i h x (List.mem_cons_of_mem _ hx)))
      (fun i hi j hj => by
        rw [p.matrix_mutate]
        by_cases hik : i = k
        · rw [matrixMutation_of_eq id _ k i j (Or.inl hik), hp i hi j hj, hik]
          by_cases hjk : j = k
          · simp [hjk, hB.diag]
          · by_cases hjP : j ∈ P <;> simp [hjP, hkP, hjk]
        · by_cases hjk : j = k
          · rw [matrixMutation_of_eq id _ k i j (Or.inr hjk), hp i hi j hj, hjk]
            by_cases hiP : i ∈ P <;> simp [hiP, hkP, hik]
          · rw [matrixMutation_of_ne id _ k i j hik hjk, hp i hi j hj]
            have h1 : max (p.matrix i k) 0 = 0 := max_eq_right (hsrc i hi)
            have h2 : max (-p.matrix k j) 0 = 0 := by
              refine max_eq_right ?_
              have := hsrc j hj
              rw [hp k hkS j hj]
              rw [hp j hj k hkS] at this
              have := hB.pos_iff j k
              have := hB.pos_iff k j
              by_cases hjP : j ∈ P <;> simp [hjP, hkP] at * <;> omega
            simp [h1, h2, hik, hjk])
      (fun i hi => by rw [hne i fun h => hi (h ▸ hkS), hp1 i hi])
    refine ⟨hM, fun i hi => ?_, fun m hm => ?_⟩
    · rw [List.mem_cons, not_or] at hi
      exact (hout i hi.2).trans (hne i hi.1)
    · rw [List.foldl_cons]
      rcases List.mem_cons.1 hm with rfl | hml
      · rw [hout m hkl, hlog]
        congr 3
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases him : r i < r m
        · have hil : i ∉ l := fun h => absurd (hkr i h) (not_le.2 him)
          rw [if_pos him, hout i hil, hne i fun h => lt_irrefl _ (h ▸ him)]
        · rw [if_neg him]
      · rw [← hne m fun h => hkl (h ▸ hml), hrec m hml]
        congr 3
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases him : r i < r m
        · rw [if_pos him, if_pos him]
        · rw [if_neg him, if_neg him]
          by_cases hik : i = k
          · have hz0 : B i m = 0 := by
              by_contra hne
              have hmS : m ∈ S := (hS m).2 (Or.inr hm)
              rcases lt_or_gt_of_ne hne with hneg | hpos'
              · have := hr m hmS i hi ((hB.pos_iff m i).2 hneg)
                have := hkr m hml
                rw [hik] at *
                omega
              · exact him (hr i hi m hmS hpos')
            simp [hz0]
          · rw [hne i hik]

/-- An acyclic part is dominant when the coordinates of the point with all coordinates `1` take
finitely many values under mutations. -/
theorem dominantOn_of_finite_coord (hB : Symmetrizes d B) {S : Finset ι} (hS : AcyclicOn B S)
    {p : PositivePoint ι} (hp : p.matrix = B) (hp1 : ∀ i, p.coord i = 1)
    (hfin : (Set.range fun ks : List ι => (ks.foldl PositivePoint.mutate p).coord).Finite) :
    DominantOn B S := by
  obtain ⟨r, hr⟩ := hS
  set l := S.toList.mergeSort (fun a b => decide (r a ≤ r b)) with hl
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hmem : ∀ i, i ∈ l ↔ i ∈ S := fun i => by rw [hperm.mem_iff, Finset.mem_toList]
  have hnd : l.Nodup := hperm.nodup_iff.2 S.nodup_toList
  have hpw : l.Pairwise (fun a b => r a ≤ r b) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (r a ≤ r b))
      (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
      (fun a b => by simp; omega) S.toList
    exact this.imp fun h => by simpa using h
  set seq : ℕ → PositivePoint ι := fun t =>
    (List.replicate t l).flatten.foldl PositivePoint.mutate p with hseq
  have hstep : ∀ t, seq (t + 1) = l.foldl PositivePoint.mutate (seq t) := fun t => by
    simp only [hseq, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      List.foldl_append]
  have hround := fun (q : PositivePoint ι) (h : ∀ i ∈ S, ∀ j ∈ S, q.matrix i j = B i j) =>
    foldl_mutate_round hB r hr l ∅ q hnd hpw (by simp) (fun i => by simp [hmem i]) (by simp)
      fun i hi j hj => by simp [h i hi j hj]
  have hinv : ∀ t, (∀ i ∈ S, ∀ j ∈ S, (seq t).matrix i j = B i j) ∧
      ∀ i, i ∉ S → (seq t).coord i = 1 := by
    intro t
    induction t with
    | zero => exact ⟨fun i _ j _ => congrFun (congrFun hp i) j, fun i _ => hp1 i⟩
    | succ t ih =>
      obtain ⟨h1, h3, -⟩ := hround (seq t) ih.1 ih.2
      rw [hstep]
      exact ⟨h1, fun i hi => (h3 i fun h => hi ((hmem i).1 h)).trans (ih.2 i hi)⟩
  have hrec : ∀ t, ∀ k ∈ S, Real.log ((seq (t + 1)).coord k) + Real.log ((seq t).coord k) =
      Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| *
        Real.log (if r i < r k then (seq (t + 1)).coord i else (seq t).coord i))) := by
    intro t k hk
    rw [hstep]
    exact (hround (seq t) (hinv t).1 (hinv t).2).2.2 k ((hmem k).2 hk)
  have hval : ∀ t, (seq t).coord ∈
      Set.range fun ks : List ι => (ks.foldl PositivePoint.mutate p).coord := fun t => ⟨_, rfl⟩
  obtain ⟨a, b, hab, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hval hfin
  set W : ι → ℝ := fun i => ∑ t ∈ Finset.Ico a b, Real.log ((seq t).coord i) with hW
  have hW' : ∀ i, ∑ t ∈ Finset.Ico a b, Real.log ((seq (t + 1)).coord i) = W i := by
    intro i
    have h := Finset.sum_Ico_sub (fun t => Real.log ((seq t).coord i)) hab.le
    rw [Finset.sum_sub_distrib] at h
    have h0 : Real.log ((seq b).coord i) - Real.log ((seq a).coord i) = 0 := by
      rw [congrFun heq i, sub_self]
    linarith
  have hkey : ∀ k ∈ S, 0 < W k ∧ ∑ i ∈ S, |(B i k : ℝ)| * W i < 2 * W k := by
    intro k hk
    have hne : (Finset.Ico a b).Nonempty := Finset.nonempty_Ico.2 hab
    have h2 : 2 * W k = ∑ t ∈ Finset.Ico a b,
        Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| *
          Real.log (if r i < r k then (seq (t + 1)).coord i else (seq t).coord i))) := by
      rw [← Finset.sum_congr rfl fun t _ => hrec t k hk, Finset.sum_add_distrib, hW' k]
      ring
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < 2 * W k := by
        rw [h2]
        exact Finset.sum_pos (fun t _ => Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))) hne
      linarith
    · have h3 : ∑ i ∈ S, |(B i k : ℝ)| * W i = ∑ t ∈ Finset.Ico a b, ∑ i ∈ S, |(B i k : ℝ)| *
          Real.log (if r i < r k then (seq (t + 1)).coord i else (seq t).coord i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        by_cases him : r i < r k
        · simp only [if_pos him, hW']
        · simp only [if_neg him, hW]
      rw [h2, h3]
      refine Finset.sum_lt_sum_of_nonempty hne fun t _ => ?_
      calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
        _ < _ := Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_left _ zero_lt_one)
  refine ⟨fun i => if i ∈ S then W i / d i else 1, fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : i ∈ S
    · simp only [if_pos hi]
      exact div_pos (hkey i hi).1 (by exact_mod_cast hB.1 i)
    · simp only [if_neg hi, zero_lt_one]
  · have hdi : (0 : ℝ) < d i := by exact_mod_cast hB.1 i
    simp only [if_pos hi]
    rw [← mul_div_assoc, lt_div_iff₀ hdi, Finset.sum_mul]
    refine lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (hkey i hi).2
    have hdj : (0 : ℝ) < d j := by exact_mod_cast hB.1 j
    simp only [if_pos hj]
    have he : (d i : ℝ) * |(B i j : ℝ)| = d j * |(B j i : ℝ)| := by
      have := congrArg abs (hB.2 i j)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hB.1 i), abs_of_pos (hB.1 j)] at this
      exact_mod_cast this
    field_simp
    linear_combination W j * he

end SharedLemmas.ClusterType
