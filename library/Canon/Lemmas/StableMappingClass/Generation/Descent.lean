/-
Slides lower the size of free values until the standard ones are reached.
-/
import Canon.Lemmas.StableMappingClass.Generation.Middle
import Canon.Lemmas.StableMappingClass.Generation.Slide

/-!
# Descent of free values by slides

The size of a diagram with values in a free group is the total length of the values of its letters
and then the sum of the codes of their first halves.  If two neighbouring values are not a good
pair, a slide forwards or backwards lowers the size.  If all neighbours are good pairs and the
value of the diagram is the standard word, then the values are the generators themselves.  So
every diagram of free values with this value has the standard handles up to moves.

## Main results

* `StableMappingClass.Generation.related_standard_of_isFree`
* `StableMappingClass.Generation.related_of_fixes`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι G α : Type*} [DecidableEq ι] [Group G]

/-- A slide can be undone. -/
theorem update_slideValue_cancel (f : ι → G) {l m : ι × Bool} (hlm : l.1 ≠ m.1) :
    Function.update (Function.update f l.1 (slideValue f l (flipLetter m))) l.1
      (slideValue (Function.update f l.1 (slideValue f l (flipLetter m))) l m) = f := by
  funext i
  by_cases hi : i = l.1
  · subst hi
    rw [Function.update_self]
    rcases l with ⟨i, b⟩
    cases b <;>
      simp [slideValue, letterValue, Function.update_of_ne hlm.symm, flipLetter] <;>
      cases m.2 <;> simp [mul_assoc]
  · simp [Function.update_of_ne hi]

/-- Slid free values are free. -/
theorem IsFree.slide {f : ι → G} (hf : IsFree f) {l m : ι × Bool} (hlm : l.1 ≠ m.1) :
    IsFree (Function.update f l.1 (slideValue f l m)) := by
  intro v
  obtain ⟨ρ, hρ⟩ := hf (Function.update v l.1 (slideValue v l (flipLetter m)))
  refine ⟨ρ, fun i => ?_⟩
  have hlet : ∀ z, ρ (letterValue f z) =
      letterValue (Function.update v l.1 (slideValue v l (flipLetter m))) z := fun z => by
    rcases z with ⟨j, b⟩
    cases b <;> simp [letterValue, hρ]
  have key := congrFun (update_slideValue_cancel v hlm) i
  rw [← key]
  by_cases hi : i = l.1
  · subst hi
    rw [Function.update_self, Function.update_self]
    rcases l with ⟨j, b⟩
    cases b <;> simp only [slideValue, cond_true, cond_false, _root_.map_inv, _root_.map_mul, hlet]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, hρ]

variable {A C W : List (ι × Bool)} {l m : ι × Bool}

/-- Neighbours of different chords can be slid. -/
theorem exists_slide (f : ι → G) (hW : Quadratic (A ++ l :: m :: C)) (hlm : l.1 ≠ m.1) :
    ∃ W', Slide f (A ++ l :: m :: C) (Function.update f l.1 (slideValue f l m)) W' := by
  have hmem := hW.2 l (by simp)
  simp only [List.mem_append, List.mem_cons, flipLetter_ne, false_or] at hmem
  rcases hmem with h | h | h
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
    exact ⟨_, _, _, l, m, rfl, hlm, mem_slideWords.2 (.inr ⟨P, Q, rfl, rfl⟩), rfl⟩
  · exact absurd (congrArg Prod.fst h) hlm
  · obtain ⟨Q, R, rfl⟩ := List.append_of_mem h
    exact ⟨_, _, _, l, m, rfl, hlm, mem_slideWords.2 (.inl ⟨Q, R, rfl, rfl⟩), rfl⟩

/-- Neighbours of different chords are the outcome of a slide. -/
theorem exists_slide_back (f : ι → G) (hW : Quadratic (A ++ l :: m :: C)) (hlm : l.1 ≠ m.1) :
    ∃ W', Slide (Function.update f m.1 (slideValue f (flipLetter m) (flipLetter l))) W' f
      (A ++ l :: m :: C) := by
  have hne : (flipLetter m).1 ≠ l.1 := hlm.symm
  have hf : f = Function.update (Function.update f m.1
      (slideValue f (flipLetter m) (flipLetter l))) (flipLetter m).1
      (slideValue (Function.update f m.1 (slideValue f (flipLetter m) (flipLetter l)))
        (flipLetter m) l) :=
    (update_slideValue_cancel f hne).symm
  have hmem := hW.2 m (by simp)
  simp only [List.mem_append, List.mem_cons, flipLetter_ne, false_or] at hmem
  rcases hmem with h | h | h
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
    refine ⟨P ++ flipLetter m :: l :: (Q ++ m :: C), P, Q ++ m :: C, flipLetter m, l, rfl, hne,
      mem_slideWords.2 (.inl ⟨Q, C, by rw [flipLetter_flipLetter], ?_⟩), hf⟩
    simp
  · exact absurd (congrArg Prod.fst h).symm hlm
  · obtain ⟨Q, R, rfl⟩ := List.append_of_mem h
    refine ⟨(A ++ m :: Q) ++ flipLetter m :: l :: R, A ++ m :: Q, R, flipLetter m, l, rfl, hne,
      mem_slideWords.2 (.inr ⟨A, Q, by rw [flipLetter_flipLetter], ?_⟩), hf⟩
    simp

/-- Slides keep the letters. -/
theorem Slide.perm {f f' : ι → G} {W' : List (ι × Bool)} (h : Slide f W f' W') : W'.Perm W := by
  obtain ⟨A, C, l, m, rfl, -, hmem, -⟩ := h
  exact perm_slideWords hmem

/-- Slides keep the value. -/
theorem Slide.wordValue_eq {f f' : ι → G} {W' : List (ι × Bool)} (h : Slide f W f' W')
    (hW : W.Nodup) : wordValue f' W' = wordValue f W := by
  obtain ⟨A, C, l, m, rfl, hlm, hmem, rfl⟩ := h
  exact wordValue_slide f hW hlm hmem

/-- Neighbours in a non-degenerate diagram are of different chords. -/
theorem Nondegenerate.fst_ne (h : Nondegenerate (A ++ l :: m :: C)) : l.1 ≠ m.1 := by
  intro he
  obtain ⟨f, hf, hne⟩ := h.2 (fun i => if i = l.1 then 1 else 0) ⟨l, by simp, by simp⟩
  have hnd : (l :: m :: (A ++ C)).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 h.1.1
    rw [List.perm_iff_count]
    intro z
    simp only [List.count_append, List.count_cons]
    omega
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain rfl : m = flipLetter l := (fst_eq_fst_iff.1 he.symm).resolve_left (Ne.symm hnd.1.1)
  have hfree : ∀ z ∈ A ++ C, z.1 ≠ l.1 := fun z hz he => by
    rcases fst_eq_fst_iff.1 he with rfl | rfl
    exacts [hnd.1.2 hz, hnd.2.1 hz]
  have hkeep : ∀ g : ι → Heisenberg,
      wordValue g (A ++ l :: flipLetter l :: C) = wordValue g (A ++ C) := fun g => by simp
  refine hne ?_
  rw [hkeep, ← wordValue_update_of_ne (l := l) f 1 hfree, ← hkeep]
  refine wordValue_eq_one_of_commute _ h.1 fun u _ v _ => Heisenberg.commute_of_a_eq_zero ?_ ?_
  all_goals
    simp only [letterValue, Function.update_apply]
    split_ifs with hu <;>
      simp [Heisenberg.one_def, Heisenberg.inv_def, Bool.apply_cond Heisenberg.a, hf, hu]

variable [DecidableEq α] {B : ℕ}

/-- The length of an element and the codes of the first halves of it and its inverse. -/
def factorSize (e : α × Bool → Fin B) (u : FreeGroup α) : ℕ ×ₗ ℕ :=
  toLex (norm u, wordCode e (firstHalf u) + wordCode e (firstHalf u⁻¹))

/-- The total length of the values and the sum of the codes of their first halves. -/
def size (e : α × Bool → Fin B) (f : ι → FreeGroup α) (W : List (ι × Bool)) : ℕ ×ₗ ℕ :=
  toLex ((W.map fun z => norm (letterValue f z)).sum,
    (W.map fun z => wordCode e (firstHalf (letterValue f z))).sum)

/-- A product that is as long as its first factor, and that is not shorter, begins like it. -/
theorem firstHalf_mul {u w : FreeGroup α} (h₁ : norm w ≤ norm u) (h₂ : norm (u * w) = norm u) :
    firstHalf (u * w) = firstHalf u := by
  obtain ⟨hku, -, hnorm, -, hprod⟩ := toWord_mul_eq u w
  have hlen : (u.toWord.take (norm u - overlap u w)).length = norm u - overlap u w := by
    rw [List.length_take]
    simp only [norm]
    omega
  rw [firstHalf, firstHalf, h₂, hprod, List.take_append_of_le_length (by omega), List.take_take,
    min_eq_left (by omega)]

/-- Factors that are not a good pair have a product smaller than one of them. -/
theorem factorSize_lt_of_not_goodPair {e : α × Bool → Fin B} {u w : FreeGroup α}
    (h : ¬GoodPair e u w) :
    factorSize e (u * w) < factorSize e u ∨ factorSize e (u * w) < factorSize e w := by
  simp only [factorSize, Prod.Lex.toLex_lt_toLex]
  by_cases h₁ : norm u ≤ norm (u * w)
  swap
  · exact .inl (.inl (by omega))
  by_cases h₂ : norm w ≤ norm (u * w)
  swap
  · exact .inr (.inl (by omega))
  by_cases h₃ : norm (u * w) = norm u →
      wordCode e (firstHalf u⁻¹) ≤ wordCode e (firstHalf (u * w)⁻¹)
  · by_cases h₄ : norm (u * w) = norm w →
        wordCode e (firstHalf w) ≤ wordCode e (firstHalf (u * w))
    · exact absurd ⟨h₁, h₂, h₃, h₄⟩ h
    · simp only [not_forall, not_le] at h₄
      obtain ⟨hn, hlt⟩ := h₄
      refine .inr (.inr ⟨hn, ?_⟩)
      have := firstHalf_mul (u := w⁻¹) (w := u⁻¹) (by simp only [norm_inv_eq]; omega)
        (by rw [← mul_inv_rev, norm_inv_eq, norm_inv_eq, hn])
      rw [mul_inv_rev, this]
      omega
  · simp only [not_forall, not_le] at h₃
    obtain ⟨hn, hlt⟩ := h₃
    refine .inl (.inr ⟨hn, ?_⟩)
    rw [firstHalf_mul (by omega) hn]
    omega

/-- A smaller value of one chord makes the size smaller. -/
theorem size_lt {e : α × Bool → Fin B} {f f' : ι → FreeGroup α} {W W' : List (ι × Bool)}
    (hperm : W'.Perm W) (hW : Quadratic W) {x : ι × Bool} (hx : x ∈ W)
    (ho : ∀ i, i ≠ x.1 → f' i = f i)
    (h : factorSize e (letterValue f' x) < factorSize e (letterValue f x)) :
    size e f' W' < size e f W := by
  obtain ⟨rest, hrest⟩ : ∃ rest, W.Perm (x :: flipLetter x :: rest) :=
    ⟨(W.erase x).erase (flipLetter x), (List.perm_cons_erase hx).trans <| List.Perm.cons _ <|
      List.perm_cons_erase <| (List.mem_erase_of_ne (flipLetter_ne x)).2 (hW.2 x hx)⟩
  have hnd := hrest.nodup_iff.1 hW.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hsame : ∀ z ∈ rest, letterValue f' z = letterValue f z := fun z hz => by
    have : z.1 ≠ x.1 := fun he => by
      rcases fst_eq_fst_iff.1 he with rfl | rfl
      exacts [hnd.1.2 hz, hnd.2.1 hz]
    simp [letterValue, ho z.1 this]
  have key : ∀ F : FreeGroup α → ℕ, (rest.map fun z => F (letterValue f' z)).sum =
      (rest.map fun z => F (letterValue f z)).sum := fun F =>
    congrArg List.sum (List.map_congr_left fun z hz => by rw [hsame z hz])
  simp only [size, factorSize, Prod.Lex.toLex_lt_toLex] at h ⊢
  rw [((hperm.trans hrest).map _).sum_eq, (hrest.map _).sum_eq,
    ((hperm.trans hrest).map _).sum_eq, (hrest.map _).sum_eq]
  simp only [List.map_cons, List.sum_cons, letterValue_flip, norm_inv_eq, key norm,
    key fun v => wordCode e (firstHalf v)]
  omega

/-- Neighbours that are not a good pair allow a slide to a smaller size. -/
theorem exists_slide_size_lt {e : α × Bool → Fin B} {f : ι → FreeGroup α}
    (hf : IsFree f) (hW : Quadratic (A ++ l :: m :: C)) (hlm : l.1 ≠ m.1)
    (h : ¬GoodPair e (letterValue f l) (letterValue f m)) :
    ∃ (f' : ι → FreeGroup α) (W' : List (ι × Bool)),
      (Slide f (A ++ l :: m :: C) f' W' ∨ Slide f' W' f (A ++ l :: m :: C)) ∧ IsFree f' ∧
        W'.Perm (A ++ l :: m :: C) ∧ wordValue f' W' = wordValue f (A ++ l :: m :: C) ∧
        size e f' W' < size e f (A ++ l :: m :: C) := by
  rcases factorSize_lt_of_not_goodPair h with hlt | hlt
  · obtain ⟨W', hs⟩ := exists_slide f hW hlm
    refine ⟨_, W', .inl hs, hf.slide hlm, hs.perm, hs.wordValue_eq hW.1,
      size_lt hs.perm hW (x := l) (by simp) (fun i hi => Function.update_of_ne hi _ _) ?_⟩
    rwa [letterValue_update_slide]
  · obtain ⟨W', hs⟩ := exists_slide_back f hW hlm
    refine ⟨_, W', .inr hs, hf.slide (l := flipLetter m) (m := flipLetter l) hlm.symm,
      hs.perm.symm, ((hs.wordValue_eq (hs.perm.nodup_iff.1 hW.1)).symm),
      size_lt hs.perm.symm hW (x := m) (by simp) (fun i hi => Function.update_of_ne hi _ _) ?_⟩
    have hm : letterValue (Function.update f (flipLetter m).1
        (slideValue f (flipLetter m) (flipLetter l))) (flipLetter m) =
        letterValue f (flipLetter m) * letterValue f (flipLetter l) := letterValue_update_slide f
    rw [letterValue_flip, letterValue_flip, letterValue_flip, ← mul_inv_rev, inv_inj] at hm
    rw [show m.1 = (flipLetter m).1 from rfl, hm]
    exact hlt

/-- Middle letters of inverse elements are inverse. -/
theorem middleLetter_inv {e : α × Bool → Fin B}
    {c : FreeGroup α → α × Bool}
    (hc : ∀ v, v ≠ 1 → v.toWord = preMiddle e v ++ c v :: invRev (preMiddle e v⁻¹))
    {v : FreeGroup α} (hv : v ≠ 1) : c v⁻¹ = flipLetter (c v) := by
  have h := hc v⁻¹ (inv_ne_one.2 hv)
  rw [inv_inv, toWord_inv, hc v hv, invRev_append] at h
  have hlen : (invRev (invRev (preMiddle e v⁻¹))).length = (preMiddle e v⁻¹).length := by simp
  rw [invRev, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h
  have := (List.append_inj h hlen).2
  exact (List.cons.inj this).1.symm

omit [DecidableEq ι] in
/-- Values that keep the letters of the standard word in order, with nothing in between, are the
generators. -/
theorem reduces_of_middleLetters {e : α × Bool → Fin B}
    {c : FreeGroup α → α × Bool}
    (hc : ∀ v, v ≠ 1 → v.toWord = preMiddle e v ++ c v :: invRev (preMiddle e v⁻¹))
    {f : ι → FreeGroup α} (hf : ∀ z, letterValue f z ≠ 1) :
    ∀ (hs : List (α × α)) (W : List (ι × Bool)), (blockNames hs).Nodup → Quadratic W →
      W.map (fun z => c (letterValue f z)) = blocks hs → Glued e (W.map (letterValue f)) →
      (∀ z ∈ W.head?, preMiddle e (letterValue f z) = []) →
      Reduces f W (hs.map fun p => (of p.1, of p.2))
  | [], W, _, _, hmap, _, _ => by
    obtain rfl : W = [] := by simpa [blocks] using hmap
    exact .nil
  | p :: hs, W, hnd, hW, hmap, hglue, hhead => by
    rw [blocks_cons] at hmap
    obtain ⟨z₁, W₁, rfl, h₁, hmap₁⟩ := List.map_eq_cons_iff.1 hmap
    obtain ⟨z₂, W₂, rfl, h₂, hmap₂⟩ := List.map_eq_cons_iff.1 hmap₁
    obtain ⟨z₃, W₃, rfl, h₃, hmap₃⟩ := List.map_eq_cons_iff.1 hmap₂
    obtain ⟨z₄, V, rfl, h₄, hmapV⟩ := List.map_eq_cons_iff.1 hmap₃
    -- the chords of the block
    have hinj : ∀ z ∈ z₁ :: z₂ :: z₃ :: z₄ :: V, ∀ z' ∈ z₁ :: z₂ :: z₃ :: z₄ :: V,
        c (letterValue f z) = c (letterValue f z') → z = z' := by
      intro z hz z' hz'
      refine List.inj_on_of_nodup_map (f := fun z => c (letterValue f z)) ?_ hz hz'
      rw [hmap, ← blocks_cons]
      exact (quadratic_blocks hnd).1
    have hflip : ∀ z, c (letterValue f (flipLetter z)) = flipLetter (c (letterValue f z)) :=
      fun z => by rw [letterValue_flip, middleLetter_inv hc (hf z)]
    obtain rfl : z₃ = flipLetter z₁ :=
      hinj _ (by simp) _ (hW.2 z₁ (by simp)) (by rw [hflip, h₃, h₁]; rfl)
    obtain rfl : z₄ = flipLetter z₂ :=
      hinj _ (by simp) _ (hW.2 z₂ (by simp)) (by rw [hflip, h₄, h₂]; rfl)
    -- nothing before and after the middle letters
    simp only [List.map_cons, letterValue_flip, Glued, inv_inv] at hglue
    obtain ⟨g₁₂, g₂₃, g₃₄, hglue⟩ := hglue
    have hp₁ : preMiddle e (letterValue f z₁) = [] := hhead z₁ (by simp)
    have hp₂' : preMiddle e (letterValue f z₂)⁻¹ = [] := g₃₄.trans hp₁
    have hp₁' : preMiddle e (letterValue f z₁)⁻¹ = [] := g₂₃.trans hp₂'
    have hp₂ : preMiddle e (letterValue f z₂) = [] := g₁₂.trans hp₁'
    have hval : ∀ z a, c (letterValue f z) = (a, true) → preMiddle e (letterValue f z) = [] →
        preMiddle e (letterValue f z)⁻¹ = [] → letterValue f z = of a := fun z a hca h h' => by
      rw [← mk_toWord (x := letterValue f z), hc _ (hf z), h, h', hca]
      rfl
    have hv₁ := hval z₁ p.1 h₁ hp₁ hp₁'
    have hv₂ := hval z₂ p.2 h₂ hp₂ hp₂'
    -- the other blocks
    rw [blockNames_cons] at hnd
    have hnd' : (blockNames hs).Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
    let cut : Cut ι := ⟨z₁, z₂, [], [], [], [], V⟩
    have hV : Quadratic V := by
      simpa [cut, Cut.rest] using
        Quadratic.rest (e := cut) (by simpa [cut, Cut.word] using hW)
    have hglue' : Glued e (V.map (letterValue f)) ∧
        ∀ z ∈ V.head?, preMiddle e (letterValue f z) = [] := by
      rcases V with - | ⟨z₅, V⟩
      · simp [Glued]
      · simp only [List.map_cons, Glued, inv_inv] at hglue
        refine ⟨hglue.2, fun z hz => ?_⟩
        obtain rfl : z₅ = z := by simpa using hz
        exact hglue.1.trans hp₂
    have hred := Reduces.cons cut (f := f) (H := hs.map fun p => (of p.1, of p.2)) (by
      simpa [cut, Cut.rest] using
        reduces_of_middleLetters hc hf hs V hnd' hV hmapV hglue'.1 hglue'.2)
    simpa [cut, Cut.word, Cut.handle, hv₁, hv₂] using hred

omit [DecidableEq ι] in
/-- If all neighbours are good pairs, the values are the generators. -/
theorem reduces_of_isChain {e : α × Bool → Fin B} (he : Function.Injective e)
    {hs : List (α × α)} (hnd : (blockNames hs).Nodup) {f : ι → FreeGroup α} (hf : IsFree f)
    (hW : Quadratic W) (hlen : W.length = (blocks hs).length)
    (hv : wordValue f W = mk (blocks hs))
    (hchain : (W.map (letterValue f)).IsChain (GoodPair e)) :
    Reduces f W (hs.map fun p => (of p.1, of p.2)) := by
  rcases hWeq : W with - | ⟨z, W₁⟩
  · obtain rfl : hs = [] := by
      rw [hWeq, length_blocks] at hlen
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hlen; omega)
    exact .nil
  subst hWeq
  obtain ⟨p, -⟩ : ∃ p, p ∈ blocks hs :=
    List.exists_mem_of_ne_nil _ fun h => by simp [h] at hlen
  have : ∀ v : FreeGroup α, ∃ x, v ≠ 1 →
      v.toWord = preMiddle e v ++ x :: invRev (preMiddle e v⁻¹) := fun v => by
    by_cases hv : v = 1
    · exact ⟨p, fun h => absurd hv h⟩
    · obtain ⟨x, hx⟩ := exists_middle he hv
      exact ⟨x, fun _ => hx⟩
  choose c hc using this
  rw [List.map_cons] at hchain
  obtain ⟨S, hprod, hred, hle, heq⟩ := exists_word_of_goodPair he hc
    (W₁.map (letterValue f)) (letterValue f z)
    (fun u hu => by
      rw [← List.map_cons, List.mem_map] at hu
      obtain ⟨x, -, rfl⟩ := hu
      exact hf.letterValue_ne_one x) hchain
  rw [← List.map_cons, ← wordValue_eq_prod, hv] at hprod
  have hwords := congrArg toWord hprod
  rw [toWord_mk, toWord_mk, (isReduced_blocks hnd).reduce_eq, hred.reduce_eq] at hwords
  have hl := congrArg List.length hwords
  simp only [List.length_append, List.length_cons, List.length_map] at hl hle hlen heq
  obtain ⟨hS, hglue⟩ := heq (by omega)
  have hpre : preMiddle e (letterValue f z) = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine reduces_of_middleLetters hc hf.letterValue_ne_one hs _ hnd hW ?_
    (by simpa using hglue) (by simpa using hpre)
  rw [hwords, hpre, hS]
  simp [List.map_map, Function.comp_def]

variable [Finite α]

/-- **Free values of the standard word have the standard handles up to moves.** -/
theorem related_standard_of_isFree {hs : List (α × α)} (hnd : (blockNames hs).Nodup)
    (hcover : ∀ a, a ∈ blockNames hs) {f : ι → FreeGroup α} (hf : IsFree f)
    (hW : Quadratic W) (hlen : W.length = (blocks hs).length)
    (hv : wordValue f W = mk (blocks hs)) {H : List (FreeGroup α × FreeGroup α)}
    (hH : Reduces f W H) : Related H (hs.map fun p => (of p.1, of p.2)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (α × Bool)
  have key : ∀ (s : ℕ ×ₗ ℕ) (f : ι → FreeGroup α) (W : List (ι × Bool)), size e f W = s →
      IsFree f → Quadratic W → W.length = (blocks hs).length →
      wordValue f W = mk (blocks hs) → ∀ H, Reduces f W H →
        Related H (hs.map fun p => (of p.1, of p.2)) := by
    intro s
    induction s using WellFoundedLT.induction with
    | _ s ih =>
      intro f W hs' hf hW hlen hv H hH
      have hnW := nondegenerate_of_isFree hnd hcover hW hf hv
      by_cases hchain : (W.map (letterValue f)).IsChain (GoodPair e)
      · exact related_of_reduces hnW hH (reduces_of_isChain e.injective hnd hf hW hlen hv hchain)
      rw [List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons] at hchain
      simp only [not_forall] at hchain
      obtain ⟨l, m, A, C, rfl, hbad⟩ := hchain
      obtain ⟨f', W', hs'', hf', hperm, hv', hlt⟩ := exists_slide_size_lt hf hW hnW.fst_ne hbad
      have hW' : Quadratic W' :=
        ⟨hperm.nodup_iff.2 hW.1, fun z hz => hperm.mem_iff.2 (hW.2 z (hperm.mem_iff.1 hz))⟩
      have hnW' := nondegenerate_of_isFree hnd hcover hW' hf' (hv'.trans hv)
      obtain ⟨H', hH'⟩ := hnW'.exists_reduces f'
      refine Related.trans ?_
        (ih _ (hs' ▸ hlt) f' W' rfl hf' hW' (hperm.length_eq.trans hlen) (hv'.trans hv) H' hH')
      rcases hs'' with h | h
      · exact h.related hnW hH hH'
      · exact (h.related hnW' hH' hH).symm
  exact key _ f W rfl hf hW hlen hv H hH

/-- **An automorphism that fixes the standard word moves the standard handles by moves.** -/
theorem related_of_fixes {hs : List (α × α)} (hnd : (blockNames hs).Nodup)
    (hcover : ∀ a, a ∈ blockNames hs) (θ : MulAut (FreeGroup α))
    (hθ : θ (mk (blocks hs)) = mk (blocks hs)) :
    Related (hs.map fun p => (θ (of p.1), θ (of p.2))) (hs.map fun p => (of p.1, of p.2)) := by
  refine related_standard_of_isFree hnd hcover (isFree_aut θ) (quadratic_blocks hnd) rfl ?_
    (reduces_blocks _ hs)
  rw [← hθ, ← wordValue_of, wordValue_eq_prod, wordValue_eq_prod, map_list_prod, List.map_map]
  refine congrArg _ (List.map_congr_left fun z _ => ?_)
  rcases z with ⟨a, b⟩
  cases b <;> simp [letterValue]

end StableMappingClass.Generation
