/-
Where conjugates of the base and of pairs of reflections meet in a mirror group.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Reflection

/-!
# Meeting conjugates in a mirror group

The word of an element of the group of two reflections uses only their two letters.  So a power
of a product of two reflections has a conjugate in the group of two reflections only if they are
the same two and the conjugating word lies in that group.  A base element that a word carries
into the base fixes every letter of the word.

## Main results

* `LowDimensionalTopology.MirrorGroup.eq_and_mem_of_conj_pair`, `LowDimensionalTopology.MirrorGroup.eq_and_mem_of_conj`
* `LowDimensionalTopology.MirrorGroup.smulLetter_eq_of_conj_mem_range`
-/

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- The word of an element of the group of two reflections has only their letters. -/
theorem eq_or_eq_of_mem_word {s t : Letter H} {x : MirrorGroup H}
    (hx : x ∈ Subgroup.closure {reflection H s, reflection H t}) :
    ∀ u ∈ word x, u = s ∨ u = t := by
  have key : ∀ e : Letter H, (e = s ∨ e = t) → ∀ y : MirrorGroup H,
      (∀ u ∈ word y, u = s ∨ u = t) → ∀ u ∈ word (reflection H e * y), u = s ∨ u = t := by
    intro e he y hy u hu
    rw [word_reflection_mul] at hu
    cases hw : word y with
    | nil =>
      rw [hw] at hu
      simp only [toggle, List.mem_singleton] at hu
      exact hu ▸ he
    | cons a l =>
      rw [hw] at hu hy
      simp only [toggle] at hu
      split at hu
      · exact hy u (List.mem_cons_of_mem _ hu)
      · rcases List.mem_cons.1 hu with rfl | hu
        exacts [he, hy u hu]
  refine Subgroup.closure_induction_left (p := fun y _ => ∀ u ∈ word y, u = s ∨ u = t) ?_ ?_ ?_ hx
  · rw [← map_one (incl H), word_incl]
    simp
  · rintro a (rfl | rfl) y _ hy
    exacts [key s (Or.inl rfl) y hy, key t (Or.inr rfl) y hy]
  · rintro a (rfl | rfl) y _ hy <;> rw [inv_eq_of_mul_eq_one_right (reflection_mul_self _)]
    exacts [key s (Or.inl rfl) y hy, key t (Or.inr rfl) y hy]

/-- The value of a word in two letters lies in their group. -/
theorem wordVal_mem_closure {s t : Letter H} {l : List (Letter H)}
    (hl : ∀ u ∈ l, u = s ∨ u = t) :
    wordVal H l ∈ Subgroup.closure {reflection H s, reflection H t} := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    rw [wordVal_cons]
    refine mul_mem (Subgroup.subset_closure ?_) (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
    rcases hl a List.mem_cons_self with rfl | rfl <;> simp

/-- **Conjugate pairs of reflections meet only in themselves.** -/
theorem eq_and_mem_of_conj_pair {u v s t : Letter H} (huv : u ≠ v) {k : ℤ} (hk : k ≠ 0)
    (l : List (Letter H)) (hl : IsReducedWord l)
    (h : wordVal H l * (reflection H u * reflection H v) ^ k * (wordVal H l)⁻¹ ∈
      Subgroup.closure {reflection H s, reflection H t}) :
    (u = s ∧ v = t ∨ u = t ∧ v = s) ∧
      wordVal H l ∈ Subgroup.closure {reflection H s, reflection H t} := by
  classical
  induction l using List.reverseRecOn generalizing k with
  | nil =>
    refine ⟨?_, one_mem _⟩
    rw [wordVal_nil, one_mul, inv_one, mul_one] at h
    have hpow : (reflection H u * reflection H v) ^ k.natAbs ∈
        Subgroup.closure {reflection H s, reflection H t} := by
      rcases Int.natAbs_eq k with e | e <;> rw [e] at h
      · rwa [zpow_natCast] at h
      · rw [zpow_neg, zpow_natCast] at h
        exact inv_mem_iff.1 h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hk)
    have hred : ∀ n, IsReducedWord ((List.replicate n [u, v]).flatten) := fun n => by
      induction n with
      | zero => exact List.isChain_nil
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons]
        refine List.isChain_append.2 ⟨List.isChain_pair.2 huv, ih, fun a ha b hb => ?_⟩
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha
        cases n with
        | zero => simp at hb
        | succ n =>
          simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hb
          exact ha ▸ hb ▸ huv.symm
    have hval : ∀ n, wordVal H (List.replicate n [u, v]).flatten =
        (reflection H u * reflection H v) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, wordVal_append, ih, pow_succ']
        simp
    have hmem := eq_or_eq_of_mem_word hpow
    rw [← hval, ← mul_one (wordVal H _), ← map_one (incl H), word_wordVal_mul_incl (hred _), hn]
      at hmem
    have hu := hmem u (by simp [List.replicate_succ])
    have hv := hmem v (by simp [List.replicate_succ])
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (hu.trans hv.symm) huv
  | append_singleton l e ih =>
    rw [wordVal_append, wordVal_cons, wordVal_nil, mul_one] at h ⊢
    have hl' : IsReducedWord l := hl.prefix ⟨[e], rfl⟩
    set R := reflection H u * reflection H v
    by_cases he : e = u ∨ e = v
    · have hflip : reflection H e * R ^ k * (reflection H e)⁻¹ = R ^ (-k) := by
        rw [← conj_zpow, zpow_neg, ← inv_zpow]
        congr 1
        simp only [R, inv_eq_of_mul_eq_one_right (reflection_mul_self e), mul_inv_rev,
          inv_eq_of_mul_eq_one_right (reflection_mul_self u),
          inv_eq_of_mul_eq_one_right (reflection_mul_self v)]
        rcases he with rfl | rfl
        · simp [← mul_assoc]
        · simp [mul_assoc]
      obtain ⟨hset, hmem⟩ := ih (k := -k) (neg_ne_zero.2 hk) hl' (by
        rw [← hflip]
        simpa only [mul_inv_rev, mul_assoc] using h)
      refine ⟨hset, mul_mem hmem (Subgroup.subset_closure ?_)⟩
      rcases he with rfl | rfl <;> rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · push Not at he
      set n := k.natAbs
      have hpow : wordVal H (l ++ [e]) * R ^ n * (wordVal H (l ++ [e]))⁻¹ ∈
          Subgroup.closure {reflection H s, reflection H t} := by
        rw [wordVal_append, wordVal_cons, wordVal_nil, mul_one]
        rcases Int.natAbs_eq k with e' | e' <;> rw [e'] at h
        · rwa [zpow_natCast] at h
        · rw [zpow_neg, zpow_natCast, ← conj_inv] at h
          exact inv_mem_iff.1 h
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hk)
      have hmid : ∀ n, IsReducedWord ((l ++ [e]) ++ ((List.replicate n [u, v]).flatten ++
          [u, v] ++ (l ++ [e]).reverse)) := fun n => by
        induction n with
        | zero =>
          refine List.isChain_append.2 ⟨hl, List.isChain_append.2 ⟨List.isChain_pair.2 huv,
            List.isChain_reverse.2 (hl.imp fun _ _ h => h.symm), ?_⟩, ?_⟩
          · simp [he.2.symm]
          · simp [he.1]
        | succ n ih =>
          obtain ⟨-, hrest, hjoin⟩ := List.isChain_append.1 ih
          rw [List.replicate_succ, List.flatten_cons, List.append_assoc [u, v],
            List.append_assoc [u, v]]
          refine List.isChain_append.2 ⟨hl, List.isChain_append.2 ⟨List.isChain_pair.2 huv,
            hrest, ?_⟩, ?_⟩
          · intro a ha b hb
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
              Option.some.injEq] at ha
            have hb' : b = u := by
              cases n <;> simp [List.replicate_succ] at hb <;> exact hb.symm
            exact ha ▸ hb' ▸ huv.symm
          · simp [he.1]
      have hval : ∀ n, wordVal H ((l ++ [e]) ++ ((List.replicate n [u, v]).flatten ++
          [u, v] ++ (l ++ [e]).reverse)) =
          wordVal H (l ++ [e]) * R ^ (n + 1) * (wordVal H (l ++ [e]))⁻¹ := fun n => by
        have hflat : wordVal H (List.replicate n [u, v]).flatten = R ^ n := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [List.replicate_succ, List.flatten_cons, wordVal_append, ih, pow_succ']
            simp [R]
        rw [wordVal_append, wordVal_append (_ ++ _), wordVal_append _ [u, v], wordVal_reverse,
          hflat, pow_succ]
        simp [R, mul_assoc]
      rw [show n = n' + 1 from hn', ← hval, ← mul_one (wordVal H _), ← map_one (incl H)] at hpow
      have hmem := eq_or_eq_of_mem_word hpow
      rw [word_wordVal_mul_incl (hmid n')] at hmem
      have hu := hmem u (by simp)
      have hv := hmem v (by simp)
      refine ⟨?_, ?_⟩
      · rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact absurd (hu.trans hv.symm) huv
      · have := wordVal_mem_closure (H := H) (s := s) (t := t) (l := l ++ [e])
          fun a ha => hmem a (List.mem_append_left _ ha)
        rwa [wordVal_append, wordVal_cons, wordVal_nil, mul_one] at this

/-- **Conjugate pairs of reflections meet only in themselves**, for any conjugating element: its
base part moves one pair to the other and its word lies in their group. -/
theorem eq_and_mem_of_conj {u v s t : Letter H} (huv : u ≠ v) {k : ℤ} (hk : k ≠ 0)
    (x : MirrorGroup H)
    (h : x * (reflection H u * reflection H v) ^ k * x⁻¹ ∈
      Subgroup.closure {reflection H s, reflection H t}) :
    (smulLetter (toBase H x) u = s ∧ smulLetter (toBase H x) v = t ∨
        smulLetter (toBase H x) u = t ∧ smulLetter (toBase H x) v = s) ∧
      wordVal H (word x) ∈ Subgroup.closure {reflection H s, reflection H t} := by
  refine eq_and_mem_of_conj_pair ((injective_smulLetter _).ne huv) hk (word x)
    (isReducedWord_word x) ?_
  have hR : incl H (toBase H x) * (reflection H u * reflection H v) ^ k * (incl H (toBase H x))⁻¹ =
      (reflection H (smulLetter (toBase H x) u) * reflection H (smulLetter (toBase H x) v)) ^ k :=
    by
    rw [← conj_zpow, ← mul_assoc, incl_mul_reflection, mul_assoc (reflection H _),
      incl_mul_reflection, ← mul_assoc, mul_inv_cancel_right]
  rw [← hR]
  convert h using 1
  conv_rhs => rw [← wordVal_word_mul_incl x]
  simp only [mul_inv_rev, mul_assoc]

/-- **A word that carries a base element into the base has its letters fixed by it.** -/
theorem smulLetter_eq_of_conj_mem_range {l : List (Letter H)} (hl : IsReducedWord l) {b : G}
    (h : wordVal H l * incl H b * (wordVal H l)⁻¹ ∈ (incl H).range) :
    ∀ e ∈ l, smulLetter b e = e := by
  obtain ⟨c, hc⟩ := h
  have hcb : c = b := by simpa using congrArg (toBase H) hc
  subst hcb
  rw [eq_mul_inv_iff_mul_eq, incl_mul_wordVal] at hc
  have hl2 := congrArg word hc
  rw [word_wordVal_mul_incl (hl.map_smulLetter c), word_wordVal_mul_incl hl] at hl2
  exact fun e he => List.map_inj_left.1 (hl2.trans (List.map_id l).symm) e he

end LowDimensionalTopology.MirrorGroup

end
