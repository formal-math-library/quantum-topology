import Canon.Lemmas.Links3.Proofs.StableMappingClass.AbelianisedTorelli
import Canon.Lemmas.StableMappingClass.Torelli.MembershipChecks

/-!
# The check of a table for the Torelli group

An automorphism of the free group on `a 0, …, b 0, …` can be given by a table, the list of the
images of the generators as words in numbered letters. The check
`StableMappingClass.WordTable.isTorelliTable` substitutes the table into the boundary word, reduces,
and compares the lists; it also counts the letters of the images. It succeeds exactly when the
automorphism is in the official Torelli group `Published3.BoundaryAut.torelli`. The words are to use
the letters of the generators only, since further letters stand for the unit.

## Main results

* `Published3.Links.TorelliTable.isTorelliTable_iff`: the check decides the Torelli group.
* `Published3.Links.TorelliTable.isTorelliTable_eq_false`: an example with a further letter.
-/

noncomputable section

open StableMappingClass StableMappingClass.WordTable
open Surface (surfaceRelator)
open Surface.Johnson (expo)

namespace Published3.Links.TorelliTable

variable {k : ℕ} {t : List (List ℕ)} {v w : List ℕ}

/-! ### Reduced words -/

/-- A word in which no letter is followed by its opposite. -/
def Reduced (w : List ℕ) : Prop := w.IsChain fun c d => WordTable.flip c ≠ d

/-- A letter put before a reduced word gives a reduced word. -/
theorem Reduced.consReduced (h : Reduced w) (c : ℕ) : Reduced (consReduced c w) := by
  cases w with
  | nil => exact List.isChain_singleton _
  | cons d w =>
    change Reduced (if WordTable.flip c = d then w else c :: d :: w)
    split_ifs with hd
    exacts [List.IsChain.tail h, List.isChain_cons_cons.2 ⟨hd, h⟩]

/-- A word put before a reduced word gives a reduced word. -/
theorem Reduced.cat (h : Reduced v) (u : List ℕ) : Reduced (cat u v) := by
  induction u with
  | nil => exact h
  | cons c u ih => exact ih.consReduced c

/-- Substitution gives reduced words. -/
theorem reduced_subst (t : List (List ℕ)) (w : List ℕ) : Reduced (subst t w) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons c w ih => exact ih.cat _

/-- The boundary word is reduced. -/
theorem reduced_surfaceWord (k : ℕ) : Reduced (surfaceWord k) := by
  refine (List.isChain_flatten (by simp [commWord])).2 ⟨?_, (List.isChain_map _).2 ?_⟩
  · simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i
    have := i.2
    simp [commWord, WordTable.flip]
    omega
  · refine List.Pairwise.isChain (List.pairwise_of_forall fun i j => ?_)
    have := j.2
    simp [commWord, WordTable.flip]
    omega

/-- A letter as a generator with a sign. -/
def signed (c : ℕ) : ℕ × Bool := (c / 2, c % 2 == 0)

/-- The element of a word in the free group on the numbers. -/
theorem eval_of (w : List ℕ) : eval FreeGroup.of w = FreeGroup.mk (w.map signed) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [eval_cons, ih, List.map_cons, ← List.singleton_append, ← FreeGroup.mul_mk]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;>
      simp [letter, signed, h, FreeGroup.of, FreeGroup.invRev]

/-- Reduced words with the same element are equal. -/
theorem eq_of_eval_eq (hv : Reduced v) (hw : Reduced w)
    (h : eval FreeGroup.of v = eval FreeGroup.of w) : v = w := by
  have hr {u : List ℕ} (hu : Reduced u) : FreeGroup.IsReduced (u.map signed) := by
    refine (List.isChain_map _).2 (hu.imp fun c d hcd hs => ?_)
    by_contra hne
    simp only [signed, WordTable.flip] at hcd hs hne
    split_ifs at hcd with hc <;> simp [hc] at hne <;> omega
  rw [eval_of, eval_of] at h
  have h' := congrArg FreeGroup.toWord h
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (hr hv).reduce_eq, (hr hw).reduce_eq] at h'
  refine List.map_injective_iff.2 (fun c d hcd => ?_) h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj hcd
  have h3 : c % 2 = 0 ↔ d % 2 = 0 := by simpa using congrArg (· = true) h2
  omega

/-! ### Letters of the generators -/

/-- Passing to the free group on the numbers keeps the words in the letters of the generators. -/
theorem map_index_eval (hw : ∀ c ∈ w, c < 4 * k) :
    FreeGroup.map (index k) (eval (gen k) w) = eval FreeGroup.of w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨hc, hw⟩ := List.forall_mem_cons.1 hw
    obtain ⟨y, hy⟩ := exists_index (k := k) (i := c / 2) (by omega)
    rw [eval_cons, eval_cons, map_mul, ih hw, letter, letter, ← hy, gen_index]
    split_ifs <;> simp

/-- The letters of a reduced product are letters of the factors. -/
theorem lt_of_mem_cat {n : ℕ} (hv : ∀ c ∈ v, c < n) {u : List ℕ} (hu : ∀ c ∈ u, c < n) :
    ∀ c ∈ cat u v, c < n := by
  induction u with
  | nil => exact hv
  | cons d u ih =>
    obtain ⟨hd, hu⟩ := List.forall_mem_cons.1 hu
    have ih := ih hu
    change ∀ c ∈ consReduced d (cat u v), c < n
    cases h : cat u v with
    | nil => simpa [consReduced] using hd
    | cons e w =>
      rw [h] at ih
      change ∀ c ∈ (if WordTable.flip d = e then w else d :: e :: w), c < n
      split_ifs
      exacts [fun c hc => ih c (List.mem_cons_of_mem _ hc), List.forall_mem_cons.2 ⟨hd, ih⟩]

/-- A table in the letters of the generators gives words in these letters. -/
theorem lt_of_mem_subst (ht : ∀ u ∈ t, ∀ c ∈ u, c < 4 * k) (w : List ℕ) :
    ∀ c ∈ subst t w, c < 4 * k := by
  have hg (i : ℕ) : ∀ c ∈ t.getD i [], c < 4 * k := by
    rw [List.getD_eq_getElem?_getD]
    cases h : t[i]? with
    | none => simp
    | some u => exact ht u (List.mem_of_getElem? h)
  induction w with
  | nil => simp [subst]
  | cons d w ih =>
    refine lt_of_mem_cat ih ?_
    unfold WordTable.image
    split_ifs
    · exact hg _
    · simp only [invWord, List.mem_reverse, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro c hc
      have := hg _ c hc
      unfold WordTable.flip
      split_ifs <;> omega

/-- The boundary word is written in the letters of the generators. -/
theorem lt_of_mem_surfaceWord (k : ℕ) : ∀ c ∈ surfaceWord k, c < 4 * k := by
  intro c hc
  obtain ⟨u, hu, hc⟩ := List.mem_flatten.1 hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
  have := i.2
  simp [commWord] at hc
  omega

/-! ### The check -/

/-- **The check of a table decides the Torelli group.** Let an automorphism be given by a table in
the letters of the generators. The table passes the check exactly when the automorphism, with the
generators renamed, is in the official Torelli group. -/
theorem isTorelliTable_iff {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    (hα : Represents (gen k) t α.toMonoidHom) (ht : ∀ u ∈ t, ∀ c ∈ u, c < 4 * k) :
    isTorelliTable k t = true ↔
      MulAut.congr (AbelianisedTorelli.rename k) α ∈ BoundaryAut.torelli k := by
  rw [AbelianisedTorelli.congr_mem_torelli_iff]
  refine ⟨mem_wordTorelli_of_table hα, fun h => ?_⟩
  obtain ⟨hw, he⟩ := Johnson.mem_wordTorelli_iff.1 h
  simp only [isTorelliTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  refine ⟨eq_of_eval_eq (reduced_subst _ _) (reduced_surfaceWord k) ?_, fun i hi j hj => ?_⟩
  · rw [← map_index_eval (lt_of_mem_subst ht _), ← map_index_eval (lt_of_mem_surfaceWord k),
      hα.eval_subst, eval_surfaceWord]
    exact congrArg _ hw
  · obtain ⟨x, rfl⟩ := exists_index hi
    obtain ⟨y, rfl⟩ := exists_index hj
    have h1 := DFunLike.congr_fun (he (FreeGroup.of x)) y
    have h2 : α (FreeGroup.of x) = _ := (congrArg α (gen_index x)).symm.trans (hα (index k x))
    rw [h2, expo_eval_apply, Surface.Johnson.expo_of, Finsupp.single_apply, netExponent] at h1
    have h3 : index k x = index k y ↔ x = y :=
      ⟨fun h => FreeGroup.of_injective (by rw [← gen_index, h, gen_index]), congrArg _⟩
    simp only [h3]
    split_ifs at h1 ⊢ <;> omega

/-- In genus one, a table of the identity with a letter beyond the generators fails the check. -/
theorem isTorelliTable_eq_false :
    Represents (gen 1) [[0, 4], [2]] (1 : MulAut (FreeGroup (Fin 1 ⊕ Fin 1))).toMonoidHom ∧
      isTorelliTable 1 [[0, 4], [2]] = false := by
  refine ⟨fun i => ?_, by decide⟩
  match i with
  | 0 => simp [letter, gen_eq_one (k := 1) (i := 2) le_rfl]
  | 1 => simp [letter]
  | i + 2 => simp [gen_eq_one (k := 1) (i := i + 2) (by omega)]

end Published3.Links.TorelliTable
