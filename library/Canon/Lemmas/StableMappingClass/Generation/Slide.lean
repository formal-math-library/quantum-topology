/-
Slides keep the handles of a diagram up to moves.
-/
import Canon.Lemmas.StableMappingClass.Generation.Invariance

/-!
# Slides of chord diagrams

When two neighbouring letters `l m` belong to different chords, `l` slides over `m`: the pair
becomes one letter, `m` reappears in front of the inverse of `l`, and the chord of `l` gets the
value of `l m`.  This keeps the value of the word, its non-degeneracy and its handles up to moves.

## Main definitions

* `StableMappingClass.Generation.Slide`: one slide of a diagram with values.

## Main results

* `StableMappingClass.Generation.Slide.related`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι G : Type*} [DecidableEq ι]

/-- The two shapes of a slid word. -/
theorem mem_slideWords {A C W' : List (ι × Bool)} {l m : ι × Bool} :
    W' ∈ slideWords A C l m ↔
      (∃ Q R, C = Q ++ flipLetter l :: R ∧ W' = A ++ l :: Q ++ m :: flipLetter l :: R) ∨
        ∃ P Q, A = P ++ flipLetter l :: Q ∧ W' = P ++ m :: flipLetter l :: Q ++ l :: C := by
  simp only [slideWords, List.mem_append, List.mem_filterMap]
  refine or_congr ?_ ?_ <;> constructor
  · rintro ⟨⟨Q, z, R⟩, hs, h⟩
    split_ifs at h with hz
    simp only at hz
    exact ⟨Q, R, by rw [← mem_splits.1 hs, hz], (Option.some_inj.1 h).symm⟩
  · rintro ⟨Q, R, hC, rfl⟩
    exact ⟨(Q, flipLetter l, R), mem_splits.2 hC.symm, by simp⟩
  · rintro ⟨⟨P, z, Q⟩, hs, h⟩
    split_ifs at h with hz
    simp only at hz
    exact ⟨P, Q, by rw [← mem_splits.1 hs, hz], (Option.some_inj.1 h).symm⟩
  · rintro ⟨P, Q, hA, rfl⟩
    exact ⟨(P, flipLetter l, Q), mem_splits.2 hA.symm, by simp⟩

/-- One slide of a diagram with values. -/
def Slide [Group G] (f : ι → G) (W : List (ι × Bool)) (f' : ι → G)
    (W' : List (ι × Bool)) : Prop :=
  ∃ A C l m, W = A ++ l :: m :: C ∧ l.1 ≠ m.1 ∧ W' ∈ slideWords A C l m ∧
    f' = Function.update f l.1 (slideValue f l m)

variable {A C W W' : List (ι × Bool)} {l m : ι × Bool}

/-- A slid word has the same letters. -/
theorem perm_slideWords (h : W' ∈ slideWords A C l m) : W'.Perm (A ++ l :: m :: C) := by
  rw [List.perm_iff_count]
  intro z
  rcases mem_slideWords.1 h with ⟨Q, R, rfl, rfl⟩ | ⟨P, Q, rfl, rfl⟩ <;>
    simp only [List.count_append, List.count_cons] <;> omega

/-- The value of the slid letter. -/
theorem letterValue_update_slide [Group G] (f : ι → G) :
    letterValue (Function.update f l.1 (slideValue f l m)) l =
      letterValue f l * letterValue f m := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [letterValue, slideValue]

/-- The values of the other letters are kept. -/
theorem letterValue_update_of_ne [Group G] (f : ι → G) (v : G) {z : ι × Bool} (h : z.1 ≠ l.1) :
    letterValue (Function.update f l.1 v) z = letterValue f z := by
  simp [letterValue, Function.update_of_ne h]

/-- The value of a word without the chord is kept. -/
theorem wordValue_update_of_ne [Group G] (f : ι → G) (v : G) {V : List (ι × Bool)}
    (h : ∀ z ∈ V, z.1 ≠ l.1) : wordValue (Function.update f l.1 v) V = wordValue f V :=
  wordValue_congr _ fun z hz => Function.update_of_ne (h z hz) _ _

/-- A slide keeps the value of the word. -/
theorem wordValue_slide [Group G] (f : ι → G) (hW : (A ++ l :: m :: C).Nodup)
    (hlm : l.1 ≠ m.1) (h : W' ∈ slideWords A C l m) :
    wordValue (Function.update f l.1 (slideValue f l m)) W' =
      wordValue f (A ++ l :: m :: C) := by
  have hne : ∀ z ∈ A ++ l :: m :: C, z ≠ l → z ≠ flipLetter l → z.1 ≠ l.1 := fun z _ h₁ h₂ h =>
    (fst_eq_fst_iff.1 h).elim h₁ h₂
  have hm := letterValue_update_of_ne (l := l) f (slideValue f l m) hlm.symm
  rcases mem_slideWords.1 h with ⟨Q, R, rfl, rfl⟩ | ⟨P, Q, rfl, rfl⟩
  · have hnd : (l :: flipLetter l :: (A ++ Q ++ R ++ [m])).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 hW
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    have hfree : ∀ z, (z ∈ A ∨ z ∈ Q) ∨ z ∈ R → z.1 ≠ l.1 := fun z hz he => by
      rcases fst_eq_fst_iff.1 he with rfl | rfl <;> tauto
    simp only [wordValue_append, wordValue_cons, letterValue_flip, letterValue_update_slide, hm,
      List.append_assoc, List.cons_append]
    rw [wordValue_update_of_ne f _ (fun z hz => hfree z (.inl (.inl hz))),
      wordValue_update_of_ne f _ (fun z hz => hfree z (.inl (.inr hz))),
      wordValue_update_of_ne f _ (fun z hz => hfree z (.inr hz))]
    group
  · have hnd : (l :: flipLetter l :: (P ++ Q ++ C ++ [m])).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 hW
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    have hfree : ∀ z, (z ∈ P ∨ z ∈ Q) ∨ z ∈ C → z.1 ≠ l.1 := fun z hz he => by
      rcases fst_eq_fst_iff.1 he with rfl | rfl <;> tauto
    simp only [wordValue_append, wordValue_cons, letterValue_flip, letterValue_update_slide, hm,
      List.append_assoc, List.cons_append]
    rw [wordValue_update_of_ne f _ (fun z hz => hfree z (.inl (.inl hz))),
      wordValue_update_of_ne f _ (fun z hz => hfree z (.inl (.inr hz))),
      wordValue_update_of_ne f _ (fun z hz => hfree z (.inr hz))]
    group

/-- A slide keeps non-degeneracy. -/
theorem Nondegenerate.slide (h : Nondegenerate (A ++ l :: m :: C)) (hlm : l.1 ≠ m.1)
    (hW' : W' ∈ slideWords A C l m) : Nondegenerate W' := by
  have hperm := perm_slideWords hW'
  refine ⟨⟨hperm.nodup_iff.2 h.1.1, fun z hz => hperm.mem_iff.2 (h.1.2 z (hperm.mem_iff.1 hz))⟩,
    fun φ hφ => ?_⟩
  let ψ := Function.update φ l.1 (φ l.1 + φ m.1)
  obtain ⟨z, hz, hzφ⟩ := hφ
  have hψ : ∃ x ∈ A ++ l :: m :: C, ψ x.1 ≠ 0 := by
    by_cases hm0 : φ m.1 = 0
    · refine ⟨z, hperm.mem_iff.1 hz, ?_⟩
      by_cases hzl : z.1 = l.1
      · simp only [ψ, hzl, Function.update_self, hm0, add_zero]
        rwa [← hzl]
      · simpa [ψ, Function.update_of_ne hzl] using hzφ
    · exact ⟨m, by simp, by simpa [ψ, Function.update_of_ne hlm.symm] using hm0⟩
  obtain ⟨f, hf, hne⟩ := h.2 ψ hψ
  refine ⟨Function.update f l.1 (slideValue f l m), fun i => ?_, ?_⟩
  · by_cases hi : i = l.1
    · subst hi
      rw [Function.update_self]
      have key : ∀ z : ι × Bool, (letterValue f z).a = ψ z.1 := fun z => by
        rcases z with ⟨j, b⟩
        cases b <;> simp [letterValue, hf, Heisenberg.a_inv, ZMod.neg_eq_self_mod_two]
      have : (slideValue f l m).a = ψ l.1 + ψ m.1 := by
        rcases l with ⟨i, b⟩
        cases b <;> simp [slideValue, Heisenberg.a_mul, Heisenberg.a_inv, key,
          ZMod.neg_eq_self_mod_two, add_comm]
      rw [this]
      simp only [ψ, Function.update_self, Function.update_of_ne hlm.symm]
      rw [add_assoc, ZModModule.add_self, add_zero]
    · simp [Function.update_of_ne hi, hf, ψ]
  · rwa [wordValue_slide f h.1.1 hlm hW']

/-- The value of the slid chord on symbolic words. -/
theorem Sym.eval_update_slide [Group G] (F : ℕ → G) (l m : ℕ × Bool) (k : ℕ) :
    Sym.eval F (Function.update Sym.atom l.1 (slideValue Sym.atom l m) k) =
      Function.update F l.1 (slideValue F l m) k := by
  by_cases hk : k = l.1
  · subst hk
    rw [Function.update_self, Function.update_self]
    rcases l with ⟨i, b⟩
    cases b <;> simp [slideValue, Sym.eval_letterValue]
  · simp [Function.update_of_ne hk]

omit [DecidableEq ι] in
/-- A chord code and its letter have one value. -/
theorem IsInstance.letterValue_chord [Group G] {p : ι → Prop} {n : ℕ} {χ : ℕ → ι × Bool}
    {σ : ℕ → List (ι × Bool)} {S : List (ℕ × Bool)} (h : IsInstance p n χ σ S) (f : ι → G)
    {c : ℕ × Bool} (hc : c.1 < n) :
    letterValue f (chordLetter χ c) = letterValue (fun k => wordValue f (σ k)) c := by
  have := wordValue_instWord σ f [c]
  rw [instWord_cons, h.instLetter_chord hc] at this
  simpa using this

/-- A slide keeps the handles up to moves. -/
theorem Slide.related [Group G] {f f' : ι → G} {H H' : List (G × G)} (hs : Slide f W f' W')
    (hW : Nondegenerate W) (hH : Reduces f W H) (hH' : Reduces f' W' H') : Related H H' := by
  obtain ⟨A, C, l, m, hWdef, hlm, hmem, hf'⟩ := hs
  have hW' : Nondegenerate W' := (hWdef ▸ hW).slide hlm hmem
  -- the chords of the comparison
  obtain ⟨e, he, hel⟩ := hW.exists_partner (x := l) (by simp [hWdef])
  obtain ⟨j, L, es, hj, hes, hlen, hL, hLn, hLm, hp, hlL, hmL⟩ :
      ∃ (j : ℕ) (L : List ι) (es : List (Cut ι)), (j = 1 ∨ j = 2) ∧ IsCutChain W es ∧
        es.length = j ∧ L.Nodup ∧ L.length = 2 * j ∧ (∀ i ∈ L, ∃ z ∈ W, z.1 = i) ∧
        (∀ c ∈ es, c.x.1 ∈ L ∧ c.y.1 ∈ L) ∧ l.1 ∈ L ∧ m.1 ∈ L := by
    obtain ⟨hnd, hmem₁⟩ := e.chords_spec (he ▸ hW.1)
    have hlc : l.1 ∈ e.chords := by rcases hel with h | h <;> simp [Cut.chords, h]
    by_cases hm : m.1 ∈ e.chords
    · exact ⟨1, e.chords, [e], .inl rfl, ⟨he, trivial⟩, rfl, hnd, rfl, he ▸ hmem₁,
        by simp [Cut.chords], hlc, hm⟩
    have hmr : m ∈ e.rest := by
      have hm' : m ∈ e.word := by rw [he, hWdef]; simp
      have := e.word_perm.mem_iff.1 hm'
      simp only [List.mem_cons] at this
      rcases this with rfl | rfl | rfl | rfl | this
      all_goals try exact this
      all_goals simp [Cut.chords, flipLetter] at hm
    obtain ⟨r, hr, hrm⟩ := (Nondegenerate.rest (e := e) (he ▸ hW)).exists_partner hmr
    obtain ⟨hnd₂, hmem₂⟩ := e.chords_two_spec (he ▸ hW.1) hr
    refine ⟨2, e.chords ++ r.chords, [e, r], .inr rfl, ⟨he, hr, trivial⟩, rfl, hnd₂, rfl,
      he ▸ hmem₂, by simp [Cut.chords], List.mem_append_left _ hlc, List.mem_append_right _ ?_⟩
    rcases hrm with h | h <;> simp [Cut.chords, h]
  obtain ⟨χ, σ, T, hT, hins, hinst, hall⟩ := exists_instance hW.1 hL (by omega) hLm
  rw [hLn] at hT hins hinst hall
  -- the letters on the symbolic word
  obtain ⟨A', l', S₁, hS, hl', hll, hA, h₁⟩ :=
    hins.exists_split hins.nodup (show instWord σ (symWord (2 * j) T) = A ++ l :: (m :: C) by
      rw [hinst, hWdef]) (show l.1 ∈ L from hlL)
  have hn₁ : (instWord σ S₁).Nodup := by
    refine hins.nodup.sublist ?_
    rw [hS, instWord_append, instWord_cons]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  obtain ⟨B, m', C', hS₁, hm', hmm, hB, hC⟩ :=
    hins.exists_split hn₁ (P := []) h₁ (show m.1 ∈ L from hmL)
  have hBseg : ∀ z ∈ B, 2 * j ≤ z.1 := fun z hz => by
    by_contra hz'
    have : chordLetter χ z ∈ instWord σ B :=
      List.mem_flatMap.2 ⟨z, hz, by rw [hins.instLetter_chord (not_le.1 hz')]; simp⟩
    simp [hB] at this
  have hne' : l'.1 ≠ m'.1 := fun h => by
    refine hlm ?_
    rw [← hll, ← hmm]
    rcases hlb : l'.2 <;> rcases hmb : m'.2 <;> simp [chordLetter, hlb, hmb, h, flipLetter]
  obtain ⟨certs, hc⟩ := exists_checkSlides hj hT
  have hc₁ := List.all_eq_true.1 (List.all_eq_true.1 hc (A', l', S₁) (mem_splits.2 hS.symm))
    (B, m', C') (mem_splits.2 hS₁.symm)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.all_eq_false, decide_eq_true_eq] at hc₁
  rcases hc₁ with (((h | h) | h) | ⟨z, hz, h⟩) | hc₁
  · exact absurd hl' h
  · exact absurd hm' h
  · exact absurd hne' h
  · exact absurd (hBseg z hz) h
  -- the symbolic word without the empty segment
  set S₀ := A' ++ l' :: m' :: C' with hS₀
  have hinst₀ : instWord σ S₀ = W := by
    rw [hS₀, hWdef]
    simp [hins.instLetter_chord hl', hins.instLetter_chord hm', hll, hmm, hA, hC]
  have hkeep : ∀ c ∈ symWord (2 * j) T, c.1 < 2 * j → c ∈ S₀ := fun c hc hcn => by
    rw [hS, hS₁] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    simp only [hS₀, List.mem_append, List.mem_cons]
    rcases hc with hc | hc | hc | hc | hc
    exacts [.inl hc, .inr (.inl hc), absurd hcn (not_lt.2 (hBseg c hc)), .inr (.inr (.inl hc)),
      .inr (.inr (.inr hc))]
  have hsub : ∀ c ∈ S₀, c ∈ symWord (2 * j) T := fun c hc => by
    rw [hS, hS₁]
    simp only [hS₀, List.mem_append, List.mem_cons] at hc ⊢
    tauto
  have hins₀ : IsInstance (· ∈ L) (2 * j) χ σ S₀ :=
    ⟨hins.chord_eq, hins.chord_mem, hins.segment,
      fun c hc hcn => hkeep _ (hins.closed c (hsub c hc) hcn) hcn, hinst₀ ▸ hW.1.1⟩
  -- the slid symbolic word
  have hflip : chordLetter χ (flipLetter l') = flipLetter l := by rw [chordLetter_flip, hll]
  obtain ⟨W'', hW''mem, hW''⟩ : ∃ W'' ∈ slideWords A' C' l' m', instWord σ W'' = W' := by
    have hlf : (flipLetter l).1 ∈ L := hlL
    have hid : ∀ c ∈ S₀, c.1 < 2 * j → chordLetter χ c = flipLetter l → c = flipLetter l' :=
      fun c hc hcn he => hins₀.chord_injective hc (hins₀.closed l' (by simp [hS₀]) hl') hcn hl'
        (he.trans hflip.symm)
    have hlf' : instLetter σ (flipLetter l') = [flipLetter l] := by
      rw [hins.instLetter_chord (c := flipLetter l') hl', hflip]
    rcases mem_slideWords.1 hmem with ⟨Q, R, hCQ, rfl⟩ | ⟨P, Q, hAP, rfl⟩
    · have hnC : (instWord σ C').Nodup := by
        rw [hC]
        exact (hWdef ▸ hW.1.1).sublist ((List.sublist_cons_self _ _).trans
          ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)))
      obtain ⟨Q', c, R', hC', hcn, hcl, hQ', hR'⟩ :=
        hins₀.exists_split hnC (hC.trans hCQ) hlf
      obtain rfl := hid c (by simp [hS₀, hC']) hcn hcl
      refine ⟨A' ++ l' :: Q' ++ m' :: flipLetter l' :: R',
        mem_slideWords.2 (.inl ⟨Q', R', hC', rfl⟩), ?_⟩
      simp [hins.instLetter_chord hl', hins.instLetter_chord hm', hlf', hll, hmm, hA, hQ', hR']
    · have hnA : (instWord σ A').Nodup := by
        rw [hA]
        exact (hWdef ▸ hW.1.1).sublist (List.sublist_append_left _ _)
      obtain ⟨P', c, Q', hA', hcn, hcl, hP', hQ'⟩ :=
        hins₀.exists_split hnA (hA.trans hAP) hlf
      obtain rfl := hid c (by simp [hS₀, hA']) hcn hcl
      refine ⟨P' ++ m' :: flipLetter l' :: Q' ++ l' :: C',
        mem_slideWords.2 (.inr ⟨P', Q', hA', rfl⟩), ?_⟩
      simp [hins.instLetter_chord hl', hins.instLetter_chord hm', hlf', hll, hmm, hC, hP', hQ']
  have hins' : IsInstance (· ∈ L) (2 * j) χ σ W'' :=
    ⟨hins.chord_eq, hins.chord_mem, hins.segment, fun c hc hcn =>
      (perm_slideWords hW''mem).mem_iff.2
        (hins₀.closed c ((perm_slideWords hW''mem).mem_iff.1 hc) hcn), hW'' ▸ hW'.1.1⟩
  -- the check
  set F := fun k => wordValue f (σ k) with hFdef
  have hF : ∀ k, wordValue f' (σ k) = Function.update F l'.1 (slideValue F l' m') k := by
    have hl1 : l.1 = (χ l'.1).1 := by
      rw [← hll]
      rcases hb : l'.2 <;> simp [chordLetter, hb, flipLetter]
    intro k
    by_cases hk : k = l'.1
    · subst hk
      rw [Function.update_self, hins.chord_eq _ hl']
      have h₀ : letterValue f' l = letterValue f l * letterValue f m :=
        hf' ▸ letterValue_update_slide f
      have hl₂ : letterValue f l = letterValue F l' := by
        rw [← hll]; exact hins.letterValue_chord f hl'
      have hm₂ : letterValue f m = letterValue F m' := by
        rw [← hmm]; exact hins.letterValue_chord f hm'
      rw [wordValue_cons, wordValue_nil, mul_one]
      rw [← hll] at h₀
      rcases hb : l'.2
      · simp only [chordLetter, hb, cond_false, letterValue_flip, inv_eq_iff_eq_inv] at h₀
        simp only [slideValue, hb, cond_false, h₀, hm₂]
        rw [← hl₂, ← hll]
        simp [chordLetter, hb]
      · simp only [chordLetter, hb, cond_true] at h₀
        simp only [slideValue, hb, cond_true, h₀]
        rw [← hl₂, ← hm₂, ← hll]
        simp [chordLetter, hb]
    · rw [Function.update_of_ne hk]
      have hlσ : ∀ z ∈ σ k, z.1 ≠ l.1 := fun z hz hzl => by
        by_cases hkn : k < 2 * j
        · rw [hins.chord_eq k hkn, List.mem_singleton] at hz
          subst hz
          have hkm : ∀ k < 2 * j, ∀ b, (k, b) ∈ symWord (2 * j) T := fun k hk b => by
            have h := hall k hk
            cases b
            · exact hins.closed _ h hk
            · exact h
          have hxl : χ k = χ l'.1 ∨ χ k = flipLetter (χ l'.1) :=
            fst_eq_fst_iff.1 (hzl.trans hl1)
          rcases hxl with h | h
          · exact hk (Prod.mk.inj (hins.chord_injective (hkm k hkn true) (hkm _ hl' true) hkn hl'
              (by simpa [chordLetter] using h))).1
          · exact hk (Prod.mk.inj (hins.chord_injective (hkm k hkn true) (hkm _ hl' false) hkn hl'
              (by simpa [chordLetter] using h))).1
        · exact hins.segment k (not_lt.1 hkn) z hz (hzl ▸ hlL)
      rw [hf']
      exact wordValue_update_of_ne f _ hlσ
  rw [checkSlide] at hc₁
  rw [← hinst₀] at hes
  obtain ⟨d₀, hd₀, -⟩ := hins₀.exists_mem_chains hes hp
  rw [hlen] at hd₀
  rcases hds : chains (2 * j) j S₀ with - | ⟨d, ds⟩
  · rw [hds] at hd₀; simp at hd₀
  simp only [hS₀] at hds
  simp only [hds, List.all_eq_true] at hc₁
  have hc₂ := hc₁ W'' hW''mem
  rcases hds' : chains (2 * j) j W'' with - | ⟨d', ds'⟩
  · rw [hds'] at hc₂; simp at hc₂
  simp only [hds', Bool.and_eq_true, beq_iff_eq] at hc₂
  obtain ⟨hrest, hcert⟩ := hc₂
  have hrel := related_map F _ hcert
  rw [map_chainHandles, map_chainHandles] at hrel
  simp only [Sym.eval_atom, Sym.eval_update_slide] at hrel
  obtain ⟨hchain, hr, hv⟩ := hins₀.of_mem_chains (d := d)
    (show d ∈ chains (2 * j) j S₀ by rw [hS₀, hds]; simp)
  obtain ⟨hchain', hr', hv'⟩ := hins'.of_mem_chains (d := d')
    (show d' ∈ chains (2 * j) j W'' by rw [hds']; simp)
  rw [hinst₀] at hchain hr
  rw [hW''] at hchain' hr'
  obtain ⟨H₂, hH₂⟩ := (hchain.nondegenerate hW).exists_reduces f
  -- the rest is untouched
  have hR₂ : chainRest W' (d'.map (IsInstance.instCut χ σ)) =
      chainRest W (d.map (IsInstance.instCut χ σ)) := by
    rw [hr, hr']
    exact congrArg (instWord σ) hrest.symm
  have hH₂' : Reduces f' (chainRest W' (d'.map (IsInstance.instCut χ σ))) H₂ := by
    rw [hR₂]
    refine hH₂.congr fun z hz => ?_
    rw [hf', Function.update_of_ne]
    intro hzl
    obtain ⟨hlenz, hdc⟩ :=
      length_of_mem_chains (show d ∈ chains (2 * j) j S₀ by rw [hS₀, hds]; simp)
    obtain ⟨hzW, hzc⟩ := hchain.fst_ne hW.1 z hz
    -- the chord of `z` would be one of the chosen ones and is taken out
    have hp' : ∀ c ∈ d.map (IsInstance.instCut χ σ), c.x.1 ∈ L ∧ c.y.1 ∈ L := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      have hec : IsChordCut (2 * j) e := hdc e he
      constructor
      · have := hins.chord_mem e.x.1 hec.1
        rcases hx : e.x.2 <;> simpa [IsInstance.instCut, chordLetter, hx, flipLetter] using this
      · have := hins.chord_mem e.y.1 hec.2
        rcases hy : e.y.2 <;> simpa [IsInstance.instCut, chordLetter, hy, flipLetter] using this
    -- counting: the chords of the cuts are all of the chosen ones
    have hcover : ∀ i ∈ L, ∃ c ∈ d.map (IsInstance.instCut χ σ), i = c.x.1 ∨ i = c.y.1 := by
      have hK : ((d.map (IsInstance.instCut χ σ)).flatMap Cut.chords).Nodup := by
        rcases hj with rfl | rfl
        · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlenz
          have := (IsInstance.instCut χ σ a).chords_spec (hchain.1 ▸ hW.1)
          simpa [List.flatMap] using this.1
        · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlenz
          have := (IsInstance.instCut χ σ a).chords_two_spec (hchain.1 ▸ hW.1) hchain.2.1
          simpa [List.flatMap] using this.1
      have hsubset : ((d.map (IsInstance.instCut χ σ)).flatMap Cut.chords) ⊆ L := by
        intro i hi
        obtain ⟨c, hc, hic⟩ := List.mem_flatMap.1 hi
        simp only [Cut.chords, List.mem_cons, List.not_mem_nil, or_false] at hic
        rcases hic with rfl | rfl
        exacts [(hp' c hc).1, (hp' c hc).2]
      have hlenK : L.length ≤ ((d.map (IsInstance.instCut χ σ)).flatMap Cut.chords).length := by
        rw [hLn, List.length_flatMap]
        simp [Cut.chords, hlenz, List.sum_replicate, Function.comp_def, List.map_const',
          mul_comm]
      intro i hi
      have : i ∈ (d.map (IsInstance.instCut χ σ)).flatMap Cut.chords :=
        ((hK.subperm hsubset).perm_of_length_le hlenK).mem_iff.2 hi
      obtain ⟨c, hc, hic⟩ := List.mem_flatMap.1 this
      exact ⟨c, hc, by simpa [Cut.chords] using hic⟩
    obtain ⟨c, hc, hic⟩ := hcover l.1 hlL
    rcases hic with h | h
    exacts [(hzc c hc).1 (hzl.trans h), (hzc c hc).2 (hzl.trans h)]
  have key₁ := related_of_reduces hW hH (hchain.reduces hH₂)
  have key₂ := related_of_reduces hW' hH' (hchain'.reduces hH₂')
  rw [hv] at key₁
  rw [hv' f', show (fun k => wordValue f' (σ k)) = Function.update F l'.1 (slideValue F l' m') from
    funext hF] at key₂
  exact key₁.trans ((hrel.append [] H₂).trans key₂.symm)

end StableMappingClass.Generation
