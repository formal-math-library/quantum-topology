import Canon.Lemmas.WKnot.ArrowClass
import Canon.Lemmas.WKnot.ExpSum

/-!
# The terms of the expansion by cabling, parallel arrows and kinks

* The term of degree `n` of the expansion of a signed word (`WKnot.expansionTerm`): the
  weighted sum of the classes of its cablings.
* Parallel arrows: two arrows with consecutive tails and consecutive heads cable like one
  arrow (`WKnot.ArrowSpace.ofWord_cable_parallel`), for the second Reidemeister move.
* Isolated arrows are central, so that a block of kinks may be turned over
  (`WKnot.ArrowSpace.ofWord_kink_block`), for the spun first Reidemeister move and for the
  relation that overcrossings commute.
-/

section

/-!
## The terms of the expansion of a signed word by cabling

The term of degree `n` of the expansion of a signed word: the sum over all ways of giving a
number of copies `k a` to every arrow `a`, with total `n`, of the class of the cabled word,
weighted by `∏ sign a ^ k a / (k a)!`. It lies in degree `n`, does not depend on the names
of the arrows, and the alternating sum over the ways of removing marked arrows vanishes
below the number of marked arrows and is the class of the word of the marked arrows in that
degree.
-/

namespace WKnot

open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The term of degree `n` of the expansion of a signed word. -/
noncomputable def expansionTerm (n : ℕ) (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) : ArrowSpace :=
  expSum sgn (tails x).toFinset n fun k => ArrowSpace.ofWord (x.flatMap (cableBlock k))

/-- The term of degree `n` of the expansion of a valid signed word lies in degree `n`: a
cabling with `n` copies in total has `n` arrows. -/
theorem expansionTerm_mem_degreePart (n : ℕ) {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x) :
    expansionTerm n x ∈ ArrowSpace.degreePart n := by
  unfold expansionTerm expSum
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  have h := ArrowSpace.ofWord_mem_degreePart (valid_flatMap_cableBlock hv k)
  have e : (tails (x.flatMap (cableBlock k))).length = n := by
    rw [length_tails_flatMap_cableBlock, ← List.sum_toFinset k hv.nodup_tails]
    exact (mem_piAntidiag.1 hk).1
  rwa [e] at h

omit [DecidableEq ι] [DecidableEq κ] in
/-- The sign of a signed arrow does not change under a renaming that keeps the signs. -/
theorem sgn_comp_of_snd_eq (f : ι × ℤˣ → κ × ℤˣ) (hs : ∀ a, (f a).2 = a.2) :
    (sgn ∘ f : ι × ℤˣ → ℚ) = sgn := by
  funext a
  show sgn (f a) = sgn a
  unfold sgn
  rw [hs]

/-- The expansion does not depend on the names of the arrows. -/
theorem expansionTerm_map (f : ι × ℤˣ → κ × ℤˣ) (hs : ∀ a, (f a).2 = a.2) (n : ℕ)
    (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) (hf : Set.InjOn f (arrows x)) :
    expansionTerm n (x.map (Sum.map f f)) = expansionTerm n x := by
  have hfs : Set.InjOn f ((tails x).toFinset : Set (ι × ℤˣ)) := hf.mono fun a ha =>
    mem_arrows_of_mem_tails (List.mem_toFinset.1 ha)
  -- the class of the cabled word, the multiplicities being read on the tails only
  obtain ⟨G, hG⟩ : ∃ G : (ι × ℤˣ → ℕ) → ArrowSpace, G = fun j =>
      ArrowSpace.ofWord
        (x.flatMap (cableBlock fun a => if a ∈ (tails x).toFinset then j a else 0)) :=
    ⟨_, rfl⟩
  have hGc : ∀ k k' : ι × ℤˣ → ℕ, (∀ a ∈ (tails x).toFinset, k a = k' a) → G k = G k' := by
    intro k k' h
    rw [hG]
    show ArrowSpace.ofWord _ = ArrowSpace.ofWord _
    congr 1
    refine flatMap_cableBlock_congr fun y _ => ?_
    show (if arrowOf y ∈ (tails x).toFinset then k (arrowOf y) else 0) =
      if arrowOf y ∈ (tails x).toFinset then k' (arrowOf y) else 0
    split_ifs with hy
    · exact h _ hy
    · rfl
  have himg : ((tails x).map f).toFinset = (tails x).toFinset.image f := by
    ext b
    simp
  unfold expansionTerm
  rw [tails_map, himg]
  have h1 : expSum sgn ((tails x).toFinset.image f) n
      (fun k => ArrowSpace.ofWord ((x.map (Sum.map f f)).flatMap (cableBlock k))) =
      expSum sgn ((tails x).toFinset.image f) n fun k => G (k ∘ f) := by
    refine expSum_congr fun k hk => ?_
    have hinj : Set.InjOn (Prod.map f (id : ℕ → ℕ)) (arrows (x.flatMap (cableBlock (k ∘ f)))) := by
      intro p hp q hq e
      have hp1 : p.1 ∈ arrows x := arrows_flatMap_cableBlock_subset _ _ hp
      have hq1 : q.1 ∈ arrows x := arrows_flatMap_cableBlock_subset _ _ hq
      have e1 : (Prod.map f (id : ℕ → ℕ) p).1 = (Prod.map f (id : ℕ → ℕ) q).1 := by rw [e]
      have e2 : (Prod.map f (id : ℕ → ℕ) p).2 = (Prod.map f (id : ℕ → ℕ) q).2 := by rw [e]
      exact Prod.ext (hf hp1 hq1 e1) e2
    rw [flatMap_cableBlock_map, ArrowSpace.ofWord_map _ _ hinj, hG]
    show ArrowSpace.ofWord _ = ArrowSpace.ofWord _
    congr 1
    refine flatMap_cableBlock_congr fun y hy => ?_
    show k (f (arrowOf y)) = if arrowOf y ∈ (tails x).toFinset then k (f (arrowOf y)) else 0
    split_ifs with hys
    · rfl
    · by_contra hne
      have hmem : f (arrowOf y) ∈ (tails x).toFinset.image f := (mem_piAntidiag.1 hk).2 _ hne
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hmem
      have hb' : b ∈ arrows x := mem_arrows_of_mem_tails (List.mem_toFinset.1 hb)
      have : b = arrowOf y := hf hb' (arrowOf_mem_arrows hy) hba
      exact hys (this ▸ hb)
  have h2 : expSum sgn (tails x).toFinset n G =
      expSum sgn (tails x).toFinset n
        fun k => ArrowSpace.ofWord (x.flatMap (cableBlock k)) := by
    refine expSum_congr fun k hk => ?_
    rw [hG]
    show ArrowSpace.ofWord _ = ArrowSpace.ofWord _
    congr 1
    refine flatMap_cableBlock_congr fun y _ => ?_
    show (if arrowOf y ∈ (tails x).toFinset then k (arrowOf y) else 0) = k (arrowOf y)
    split_ifs with hys
    · rfl
    · by_contra hne
      exact hys ((mem_piAntidiag.1 hk).2 _ (Ne.symm hne))
  rw [h1, expSum_image hfs sgn n G hGc, sgn_comp_of_snd_eq f hs, h2]

/-- The expansion of the word of the Gauss diagram of a valid signed word is the expansion of
the word: the diagram only renumbers the arrows. -/
theorem expansionTerm_word_ofWord (n : ℕ) {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x) :
    expansionTerm n (LongGaussDiagram.ofWord x).word = expansionTerm n x := by
  rw [LongGaussDiagram.word_ofWord_eq_map hv]
  exact expansionTerm_map (fun a : ι × ℤˣ => ((tails x).idxOf a, a.2)) (fun _ => rfl) n x
    (renumberSigned_injOn hv)

/-- The expansion of the word without the arrows of `T`: only the arrows outside `T` are
cabled. -/
theorem expansionTerm_eraseArrows (n : ℕ) (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ)))
    (T : Finset (ι × ℤˣ)) :
    expansionTerm n (eraseArrows T x) =
      expSum sgn ((tails x).toFinset \ T) n
        fun k => ArrowSpace.ofWord (x.flatMap (cableBlock k)) := by
  have hs : (tails (eraseArrows T x)).toFinset = (tails x).toFinset \ T := by
    rw [tails_eraseArrows]
    ext a
    simp
  unfold expansionTerm
  rw [hs]
  refine expSum_congr fun k hk => ?_
  have hT : ∀ a ∈ T, k a = 0 := fun a ha => by
    by_contra hne
    exact (Finset.mem_sdiff.1 ((mem_piAntidiag.1 hk).2 a hne)).2 ha
  rw [flatMap_cableBlock_eraseArrows hT]

/-- Universality, below the number of marked arrows. -/
theorem sum_powerset_expansionTerm_of_lt {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}
    {M : Finset (ι × ℤˣ)} (hM : ∀ a ∈ M, a ∈ tails x) {n : ℕ} (hn : n < M.card) :
    ∑ S ∈ M.powerset, ((∏ a ∈ S, sgn a) * ∏ a ∈ M \ S, (-sgn a)) •
      expansionTerm n (eraseArrows (M \ S) x) = 0 := by
  have hsub : M ⊆ (tails x).toFinset := fun a ha => List.mem_toFinset.2 (hM a ha)
  simp only [expansionTerm_eraseArrows]
  exact sum_powerset_expSum_sdiff_of_lt hsub sgn hn _

/-- Cabling with one copy of the arrows of `M` and no copy of the other arrows keeps the
letters of the arrows of `M`, each under the name of its only copy. -/
theorem flatMap_cableBlock_indicator (M : Finset ι) (w : List (ι ⊕ ι)) :
    w.flatMap (cableBlock fun a => if a ∈ M then 1 else 0) =
      (w.filter fun l => decide (arrowOf l ∈ M)).map
        (Sum.map (fun a => (a, 0)) fun a => (a, 0)) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.flatMap_cons, ih]
    by_cases hl : arrowOf l ∈ M
    · rw [List.filter_cons_of_pos (by simpa using hl), List.map_cons]
      simp [cableBlock, hl]
    · rw [List.filter_cons_of_neg (by simpa using hl)]
      simp [cableBlock, hl]

/-- Universality, in the degree equal to the number of marked arrows: what is left is the
class of the word of the marked arrows. -/
theorem sum_powerset_expansionTerm_card {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}
    {M : Finset (ι × ℤˣ)} (hM : ∀ a ∈ M, a ∈ tails x) :
    ∑ S ∈ M.powerset, ((∏ a ∈ S, sgn a) * ∏ a ∈ M \ S, (-sgn a)) •
      expansionTerm M.card (eraseArrows (M \ S) x) =
        ArrowSpace.ofWord (x.filter fun l => decide (arrowOf l ∈ M)) := by
  have hsub : M ⊆ (tails x).toFinset := fun a ha => List.mem_toFinset.2 (hM a ha)
  have hone : ∏ a ∈ M, sgn a ^ 2 = 1 :=
    Finset.prod_eq_one fun a _ => by rw [pow_two, sgn_mul_self]
  simp only [expansionTerm_eraseArrows]
  rw [sum_powerset_expSum_sdiff_card hsub sgn, hone, one_smul, flatMap_cableBlock_indicator]
  exact ArrowSpace.ofWord_map _ _ fun a _ b _ e => congrArg Prod.fst e

end WKnot


end

section

/-!
## Parallel arrows

Two arrows `a`, `b` of a word whose tails are consecutive and whose heads are consecutive are
parallel. Cabling with `k a` copies of `a` and `k b` copies of `b` then gives the same class in
the space of arrow diagrams as deleting `b` and cabling with `k a + k b` copies of `a`
(`WKnot.ArrowSpace.ofWord_cable_parallel`): the copies of `b` are renamed as further copies of
`a`, and the block of tails is put in order by the TC relation.
-/

namespace WKnot

open List

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The copies of an arrow `a` in a cabled word are numbered below `k a`. -/
theorem lt_of_mem_arrows_flatMap_cableBlock (k : ι → ℕ) (w : List (ι ⊕ ι)) {p : ι × ℕ}
    (hp : p ∈ arrows (w.flatMap (cableBlock k))) : p.2 < k p.1 := by
  have hp' : Sum.inl p ∈ w.flatMap (cableBlock k) ∨ Sum.inr p ∈ w.flatMap (cableBlock k) := hp
  simp only [mem_flatMap, cableBlock, List.mem_map, List.mem_range] at hp'
  rcases hp' with ⟨x, -, c, hc, e⟩ | ⟨x, -, c, hc, e⟩
  · cases x with
    | inl a => simp only [Sum.map_inl, Sum.inl.injEq] at e; subst e; exact hc
    | inr a => simp at e
  · cases x with
    | inl a => simp at e
    | inr a => simp only [Sum.map_inr, Sum.inr.injEq] at e; subst e; exact hc

namespace ArrowSpace

/-- Two substitutions into a word without repeated letters that agree off two pairs of
consecutive letters, put the same word at the first pair, and put at the second pair blocks of
tails that are rearrangements of each other, give words of the same class. -/
theorem ofWord_flatMap_eq_of_pairs {α : Type*} {x : List α} (hx : x.Nodup) {p q p' q' : α}
    (hpq : [p, q] <:+: x) (hpq' : [p', q'] <:+: x)
    (hne : p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q') {σ τ : α → List (κ ⊕ κ)}
    (hσ : Valid (x.flatMap σ))
    (hoff : ∀ l ∈ x, l ≠ p → l ≠ q → l ≠ p' → l ≠ q' → τ l = σ l)
    (hheads : σ p ++ σ q = τ p ++ τ q) {s t : List κ}
    (hs : σ p' ++ σ q' = s.map Sum.inl) (ht : τ p' ++ τ q' = t.map Sum.inl) (hst : s ~ t) :
    ofWord (x.flatMap σ) = ofWord (x.flatMap τ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hne
  set σ' : α → List (κ ⊕ κ) := fun l => if l = p' ∨ l = q' then τ l else σ l with hσ'
  obtain ⟨u, v, e1, e2⟩ := flatMap_pair_infix hpq' σ
  have e3 := e2 σ' (fun l _ hl1 hl2 => by simp [hσ', hl1, hl2]) hx
  have hp' : σ' p' = τ p' := by simp [hσ']
  have hq' : σ' q' = τ q' := by simp [hσ']
  rw [hp', hq', append_assoc u, ht] at e3
  rw [append_assoc u, hs] at e1
  obtain ⟨u₂, v₂, e4, e5⟩ := flatMap_pair_infix hpq σ'
  have e6 := e5 τ (fun l hl hl1 hl2 => by
    by_cases hl3 : l = p' ∨ l = q'
    · simp [hσ', hl3]
    · rw [not_or] at hl3
      simp [hσ', hl3.1, hl3.2, hoff l hl hl1 hl2 hl3.1 hl3.2]) hx
  have hp : σ' p = σ p := by simp [hσ', h1, h2]
  have hq : σ' q = σ q := by simp [hσ', h3, h4]
  rw [hp, hq, append_assoc u₂, hheads, ← append_assoc u₂] at e4
  rw [e6, ← e4, e3, e1]
  exact ofWord_perm_tails hst (e1 ▸ hσ)

/-- Cabling a word in which the heads of the arrows `c` and `d` are consecutive, in this order,
and their tails are consecutive: the copies of `c` and `d` may be replaced by `k c + k d`
copies of one of the two, in one block of heads and one block of tails. -/
theorem ofWord_cable_eq_of_parallel {x : List (ι ⊕ ι)} (hv : Valid x) {c d : ι} (hcd : c ≠ d)
    (hh : [Sum.inr c, Sum.inr d] <:+: x) (ht : Adjacent x (Sum.inl c) (Sum.inl d)) (k : ι → ℕ)
    {e : ι} (he : e = c ∨ e = d) {τ : ι ⊕ ι → List ((ι × ℕ) ⊕ (ι × ℕ))}
    (hτ : ∀ l ∈ x, arrowOf l ≠ c → arrowOf l ≠ d → τ l = cableBlock k l)
    (hτh : τ (Sum.inr c) ++ τ (Sum.inr d) =
      ((range (k c + k d)).map fun n => (e, n)).map Sum.inr)
    (hτt : τ (Sum.inl c) ++ τ (Sum.inl d) =
      ((range (k c + k d)).map fun n => (e, n)).map Sum.inl)
    (hτt' : τ (Sum.inl d) ++ τ (Sum.inl c) =
      ((range (k c + k d)).map fun n => (e, n)).map Sum.inl) :
    ofWord (x.flatMap (cableBlock k)) = ofWord (x.flatMap τ) := by
  set f : ι × ℕ → ι × ℕ := fun p =>
    if p.1 = c then (e, p.2) else if p.1 = d then (e, k c + p.2) else p with hf
  have hfc : ∀ n, f (c, n) = (e, n) := fun n => by simp [hf]
  have hfd : ∀ n, f (d, n) = (e, k c + n) := fun n => by simp [hf, hcd.symm]
  have hfo : ∀ p : ι × ℕ, p.1 ≠ c → p.1 ≠ d → f p = p := fun p h1 h2 => by simp [hf, h1, h2]
  have hinj : Set.InjOn f (arrows (x.flatMap (cableBlock k))) := by
    refine Set.LeftInvOn.injOn (f₁' := fun y : ι × ℕ =>
      if y.1 = e then (if y.2 < k c then (c, y.2) else (d, y.2 - k c)) else y) ?_
    rintro ⟨p1, p2⟩ hp
    have hlt : p2 < k p1 := lt_of_mem_arrows_flatMap_cableBlock k x hp
    by_cases h1 : p1 = c
    · subst h1; simp [hfc, hlt]
    · by_cases h2 : p1 = d
      · subst h2; simp [hfd]
      · have h3 : p1 ≠ e := by rcases he with rfl | rfl <;> assumption
        simp [hfo (p1, p2) h1 h2, h3]
  have hσ : (x.flatMap (cableBlock k)).map (Sum.map f f) =
      x.flatMap fun l => (cableBlock k l).map (Sum.map f f) := map_flatMap
  have hval : Valid (x.flatMap fun l => (cableBlock k l).map (Sum.map f f)) :=
    hσ ▸ (valid_flatMap_cableBlock hv k).map_injOn hinj
  rw [← ofWord_map f _ hinj, hσ]
  have hinr : ∀ c', (cableBlock k (Sum.inr c')).map (Sum.map f f) =
      ((range (k c')).map fun n => f (c', n)).map Sum.inr := fun c' => by
    simp [cableBlock_inr, Function.comp_def]
  have hinl : ∀ c', (cableBlock k (Sum.inl c')).map (Sum.map f f) =
      ((range (k c')).map fun n => f (c', n)).map Sum.inl := fun c' => by
    simp [cableBlock_inl, Function.comp_def]
  have hsplit : ((range (k c)).map fun n => f (c, n)) ++ ((range (k d)).map fun n => f (d, n)) =
      (range (k c + k d)).map fun n => (e, n) := by
    simp only [hfc, hfd]
    rw [range_add, map_append, map_map]
    rfl
  have hoff : ∀ l ∈ x, l ≠ Sum.inr c → l ≠ Sum.inr d → l ≠ Sum.inl c → l ≠ Sum.inl d →
      τ l = (cableBlock k l).map (Sum.map f f) := by
    intro l hl h1 h2 h3 h4
    have hc : arrowOf l ≠ c := by cases l <;> simp_all
    have hd : arrowOf l ≠ d := by cases l <;> simp_all
    rw [hτ l hl hc hd]
    unfold cableBlock
    rw [map_map]
    refine map_congr_left fun n _ => ?_
    cases l with
    | inl a' => simp [hfo (a', n) hc hd]
    | inr a' => simp [hfo (a', n) hc hd]
  have hheads : (cableBlock k (Sum.inr c)).map (Sum.map f f) ++
      (cableBlock k (Sum.inr d)).map (Sum.map f f) = τ (Sum.inr c) ++ τ (Sum.inr d) := by
    rw [hinr, hinr, ← map_append, hsplit, hτh]
  rcases ht with ht | ht
  · refine ofWord_flatMap_eq_of_pairs hv.nodup hh ht (by simp) hval
      (fun l hl h1 h2 h3 h4 => hoff l hl h1 h2 h3 h4) hheads ?_ hτt (Perm.refl _)
    rw [hinl, hinl, ← map_append, hsplit]
  · refine ofWord_flatMap_eq_of_pairs hv.nodup hh ht (by simp) hval
      (fun l hl h1 h2 h3 h4 => hoff l hl h1 h2 h4 h3) hheads ?_ hτt'
      (perm_append_comm.trans (Perm.of_eq hsplit))
    rw [hinl, hinl, ← map_append]

/-- Two arrows `a`, `b` whose tails are consecutive and whose heads are consecutive: the
cabling with `k a` copies of `a` and `k b` copies of `b` has the same class as the cabling
of the word without `b` with `k a + k b` copies of `a`. -/
theorem ofWord_cable_parallel {x : List (ι ⊕ ι)} (hv : Valid x) {a b : ι} (hab : a ≠ b)
    (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inr b))
    (k : ι → ℕ) :
    ofWord (x.flatMap (cableBlock k)) =
      ofWord ((deleteArrow b x).flatMap (cableBlock (Function.update k a (k a + k b)))) := by
  set k' := Function.update k a (k a + k b) with hk'
  set τ : ι ⊕ ι → List ((ι × ℕ) ⊕ (ι × ℕ)) := fun l =>
    if arrowOf l = b then [] else cableBlock k' l with hτ
  have hR : (deleteArrow b x).flatMap (cableBlock k') = x.flatMap τ := by
    rw [← flatMap_filter_of_eq_nil (fun l => decide (arrowOf l ≠ b)) τ x
      (fun l _ hl => by
        have : arrowOf l = b := by simpa using hl
        simp [hτ, this])]
    exact flatMap_congr fun l hl => by
      have : arrowOf l ≠ b := by simpa using (mem_filter.1 hl).2
      simp [hτ, this]
  rw [hR]
  have hk'a : k' a = k a + k b := by simp [hk']
  have hτo : ∀ l ∈ x, arrowOf l ≠ a → arrowOf l ≠ b → τ l = cableBlock k l := by
    intro l _ h3 h4
    simp [hτ, h4, cableBlock, hk', Function.update_of_ne h3]
  have hra : τ (Sum.inr a) = ((range (k a + k b)).map fun n => (a, n)).map Sum.inr := by
    simp [hτ, hab, cableBlock_inr, hk'a]
  have hrb : τ (Sum.inr b) = [] := by simp [hτ]
  have hla : τ (Sum.inl a) = ((range (k a + k b)).map fun n => (a, n)).map Sum.inl := by
    simp [hτ, hab, cableBlock_inl, hk'a]
  have hlb : τ (Sum.inl b) = [] := by simp [hτ]
  rcases h2 with h2 | h2
  · exact ofWord_cable_eq_of_parallel hv hab h2 h1 k (Or.inl rfl) hτo
      (by rw [hra, hrb, append_nil]) (by rw [hla, hlb, append_nil])
      (by rw [hla, hlb, nil_append])
  · exact ofWord_cable_eq_of_parallel hv hab.symm h2 h1.symm k (Or.inr rfl)
      (fun l hl h3 h4 => hτo l hl h4 h3)
      (by rw [hra, hrb, nil_append, add_comm]) (by rw [hla, hlb, nil_append, add_comm])
      (by rw [hla, hlb, append_nil, add_comm])

end ArrowSpace

end WKnot


end

section

/-!
## Isolated arrows are central: a block of kinks may be turned over

In the space of arrow diagrams (words of arrow ends modulo TC, RI and 6T) an isolated arrow,
that is a tail immediately followed by its own head, passes a tail standing next to it
(`ArrowSpace.ofWord_kink_tail`): add one more arrow whose tail follows the tail of the isolated
arrow and whose head precedes the head of the other arrow, and use the 6T relation of the
triangle so obtained. Hence a block of tails followed by the block of the heads of the same
arrows in the same order has the class of a row of isolated arrows, and so has the block of
heads followed by the block of tails: a block of kinks may be turned over
(`ArrowSpace.ofWord_kink_block`). For cablings this gives that exchanging two consecutive tails
of a word, or the two ends of an isolated arrow, does not change the class of any cabling of
the word (`ArrowSpace.ofWord_cable_swap_tails`, `ArrowSpace.ofWord_cable_swap_kink`).
-/

namespace WKnot

open List

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- A word without repeated letters in which tails and heads belong to the same arrows is
valid. -/
theorem valid_of_nodup {w : List (ι ⊕ ι)} (hn : w.Nodup)
    (hm : ∀ b, Sum.inr b ∈ w ↔ Sum.inl b ∈ w) : Valid w := by
  have ht : (tails w).Nodup := hn.filterMap fun x y b hx hy => by
    rw [Option.mem_def, Sum.getLeft?_eq_some_iff] at hx hy
    rw [hx, hy]
  have hh : (heads w).Nodup := hn.filterMap fun x y b hx hy => by
    rw [Option.mem_def, Sum.getRight?_eq_some_iff] at hx hy
    rw [hx, hy]
  refine ⟨ht, (perm_ext_iff_of_nodup hh ht).2 fun b => ?_⟩
  rw [mem_heads, mem_tails, hm]

/-- The substitution that adds a new arrow `none` to a word: its tail stands right after the
tail of `a` and its head right before the head of `y`. -/
def kinkSubst (a y : κ) : κ ⊕ κ → List (Option κ ⊕ Option κ)
  | Sum.inl b => if b = a then [Sum.inl (some a), Sum.inl none] else [Sum.inl (some b)]
  | Sum.inr b => if b = y then [Sum.inr none, Sum.inr (some y)] else [Sum.inr (some b)]

/-- The letter of the original word from which a letter of a substituted word comes. -/
def kinkOrigin (a y : κ) : Option κ ⊕ Option κ → κ ⊕ κ
  | Sum.inl (some b) => Sum.inl b
  | Sum.inl none => Sum.inl a
  | Sum.inr (some b) => Sum.inr b
  | Sum.inr none => Sum.inr y

/-- Every letter of the block substituted for a letter comes from that letter. -/
theorem kinkOrigin_of_mem {a y : κ} {x : κ ⊕ κ} {z : Option κ ⊕ Option κ}
    (hz : z ∈ kinkSubst a y x) : kinkOrigin a y z = x := by
  cases x with
  | inl b =>
    by_cases hb : b = a
    · subst hb
      simp only [kinkSubst, if_true, mem_cons, not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rfl
    · simp only [kinkSubst, if_neg hb, mem_cons, not_mem_nil, or_false] at hz
      subst hz
      rfl
  | inr b =>
    by_cases hb : b = y
    · subst hb
      simp only [kinkSubst, if_true, mem_cons, not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> rfl
    · simp only [kinkSubst, if_neg hb, mem_cons, not_mem_nil, or_false] at hz
      subst hz
      rfl

/-- Every letter stands in the block substituted for the letter it comes from. -/
theorem mem_kinkSubst_kinkOrigin (a y : κ) (z : Option κ ⊕ Option κ) :
    z ∈ kinkSubst a y (kinkOrigin a y z) := by
  rcases z with (_ | b) | (_ | b)
  · simp [kinkOrigin, kinkSubst]
  · by_cases hb : b = a <;> simp [kinkOrigin, kinkSubst, hb]
  · simp [kinkOrigin, kinkSubst]
  · by_cases hb : b = y <;> simp [kinkOrigin, kinkSubst, hb]

/-- A letter occurs in the substituted word exactly when the letter it comes from occurs in
the original word. -/
theorem mem_flatMap_kinkSubst {a y : κ} {w : List (κ ⊕ κ)} {z : Option κ ⊕ Option κ} :
    z ∈ w.flatMap (kinkSubst a y) ↔ kinkOrigin a y z ∈ w := by
  rw [mem_flatMap]
  constructor
  · rintro ⟨x, hx, hz⟩
    rwa [kinkOrigin_of_mem hz]
  · intro h
    exact ⟨_, h, mem_kinkSubst_kinkOrigin a y z⟩

/-- The word with the new arrow is valid. -/
theorem valid_flatMap_kinkSubst {a y : κ} {w : List (κ ⊕ κ)} (hw : Valid w)
    (ha : Sum.inl a ∈ w) (hy : Sum.inl y ∈ w) : Valid (w.flatMap (kinkSubst a y)) := by
  refine valid_of_nodup ?_ fun c => ?_
  · rw [nodup_flatMap]
    refine ⟨fun x _ => ?_, hw.nodup.imp fun {x x'} hne z hz hz' => ?_⟩
    · cases x with
      | inl b => by_cases hb : b = a <;> simp [kinkSubst, hb]
      | inr b => by_cases hb : b = y <;> simp [kinkSubst, hb]
    · exact hne ((kinkOrigin_of_mem hz).symm.trans (kinkOrigin_of_mem hz'))
  · rw [mem_flatMap_kinkSubst, mem_flatMap_kinkSubst]
    cases c with
    | none =>
      change Sum.inr y ∈ w ↔ Sum.inl a ∈ w
      exact ⟨fun _ => ha, fun _ => hw.inr_mem_iff.2 hy⟩
    | some b => exact hw.inr_mem_iff

/-- The substitution `kinkSubst a y` followed by the exchange of letters of a third
Reidemeister move on the triangle of the arrows `some a`, `none`, `some y`. -/
def kinkSubstSwap (a y : κ) : κ ⊕ κ → List (Option κ ⊕ Option κ)
  | Sum.inl b =>
    if b = a then [Sum.inl none, Sum.inl (some a)]
    else if b = y then [Sum.inr (some a)] else [Sum.inl (some b)]
  | Sum.inr b =>
    if b = y then [Sum.inr (some y), Sum.inr none]
    else if b = a then [Sum.inl (some y)] else [Sum.inr (some b)]

/-- The exchange of letters of the third Reidemeister move on the triangle `some a`, `none`,
`some y` turns the substitution `kinkSubst a y` into `kinkSubstSwap a y`. -/
theorem triangleSwap_flatMap_kinkSubst {a y : κ} (hay : a ≠ y) (w : List (κ ⊕ κ)) :
    triangleSwap (some a) none (some y) (w.flatMap (kinkSubst a y)) =
      w.flatMap (kinkSubstSwap a y) := by
  unfold triangleSwap swapLetters
  rw [map_map, map_map, map_flatMap]
  refine flatMap_congr fun x _ => ?_
  have hya : y ≠ a := hay.symm
  cases x with
  | inl b =>
    by_cases h1 : b = a
    · subst h1
      simp [kinkSubst, kinkSubstSwap, Equiv.swap_apply_def, hay]
    · by_cases h2 : b = y
      · subst h2
        simp [kinkSubst, kinkSubstSwap, Equiv.swap_apply_def, h1]
      · simp [kinkSubst, kinkSubstSwap, Equiv.swap_apply_def, h1, h2]
  | inr b =>
    by_cases h2 : b = y
    · subst h2
      simp [kinkSubst, kinkSubstSwap, Equiv.swap_apply_def, hya]
    · by_cases h1 : b = a
      · subst h1
        simp [kinkSubst, kinkSubstSwap, Equiv.swap_apply_def, h2, hya]
      · simp [kinkSubst, kinkSubstSwap, Equiv.swap_apply_def, h1, h2]

/-- Three consecutive letters of a word without repetitions are distinct and occur nowhere
else. -/
theorem nodup_triple {α : Type*} {x y z : α} {u v : List α}
    (h : (u ++ x :: y :: z :: v).Nodup) :
    x ∉ u ∧ y ∉ u ∧ z ∉ u ∧ x ∉ v ∧ y ∉ v ∧ z ∉ v ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨h1, h2, h3, -, h5⟩ := nodup_pair h
  have h' : ((u ++ [x]) ++ y :: z :: v).Nodup := by simpa using h
  obtain ⟨-, k2, k3, k4, k5⟩ := nodup_pair h'
  refine ⟨h1, h2, fun hz => k2 (mem_append_left _ hz), fun hx => h3 (mem_cons_of_mem _ hx), k3,
    k4, h5, fun e => h3 (e ▸ mem_cons_self), k5⟩

/-- Deleting an arrow from a substituted word deletes it from every substituted block. -/
theorem deleteArrow_flatMap {α : Type*} (c : κ) (τ : α → List (κ ⊕ κ)) (l : List α) :
    deleteArrow c (l.flatMap τ) = l.flatMap fun x => deleteArrow c (τ x) :=
  filter_flatMap ..

/-- Deleting the new arrow gives the original word back. -/
theorem deleteArrow_none_flatMap_kinkSubst (a y : κ) (w : List (κ ⊕ κ)) :
    deleteArrow none (w.flatMap (kinkSubst a y)) = w.map (Sum.map some some) := by
  rw [deleteArrow_flatMap, map_eq_flatMap]
  refine flatMap_congr fun x _ => ?_
  cases x with
  | inl b => by_cases h1 : b = a <;> simp [kinkSubst, deleteArrow, arrowOf, h1]
  | inr b => by_cases h2 : b = y <;> simp [kinkSubst, deleteArrow, arrowOf, h2]

/-- Deleting the new arrow after the exchange of letters of the third Reidemeister move gives
the original word with the head of `a` and the tail of `y` exchanged. -/
theorem deleteArrow_none_flatMap_kinkSubstSwap {a y : κ} (hay : a ≠ y) (w : List (κ ⊕ κ)) :
    deleteArrow none (w.flatMap (kinkSubstSwap a y)) =
      (swapLetters (Sum.inr a) (Sum.inl y) w).map (Sum.map some some) := by
  unfold swapLetters
  rw [deleteArrow_flatMap, map_map, map_eq_flatMap]
  refine flatMap_congr fun x _ => ?_
  have hya : y ≠ a := hay.symm
  cases x with
  | inl b =>
    by_cases h1 : b = a
    · subst h1
      simp [kinkSubstSwap, deleteArrow, arrowOf, Equiv.swap_apply_def, hay]
    · by_cases h2 : b = y
      · subst h2
        simp [kinkSubstSwap, deleteArrow, arrowOf, h1]
      · simp [kinkSubstSwap, deleteArrow, arrowOf, Equiv.swap_apply_def, h1, h2]
  | inr b =>
    by_cases h2 : b = y
    · subst h2
      simp [kinkSubstSwap, deleteArrow, arrowOf, Equiv.swap_apply_def, hya]
    · by_cases h1 : b = a
      · subst h1
        simp [kinkSubstSwap, deleteArrow, arrowOf, h2]
      · simp [kinkSubstSwap, deleteArrow, arrowOf, Equiv.swap_apply_def, h1, h2]

/-- Away from the tail and the head of `a` and the tail of `y`, the two substitutions agree
once the arrow `some y` is deleted. -/
theorem flatMap_deleteArrow_kinkSubstSwap_of_not_mem {a y : κ} {l : List (κ ⊕ κ)}
    (h1 : Sum.inl a ∉ l) (h2 : Sum.inr a ∉ l) (h3 : Sum.inl y ∉ l) :
    (l.flatMap fun x => deleteArrow (some y) (kinkSubstSwap a y x)) =
      l.flatMap fun x => deleteArrow (some y) (kinkSubst a y x) := by
  refine flatMap_congr fun x hx => ?_
  cases x with
  | inl b =>
    have hba : b ≠ a := fun e => h1 (e ▸ hx)
    have hby : b ≠ y := fun e => h3 (e ▸ hx)
    simp [kinkSubst, kinkSubstSwap, hba, hby]
  | inr b =>
    have hba : b ≠ a := fun e => h2 (e ▸ hx)
    by_cases hby : b = y
    · subst hby
      simp [kinkSubst, kinkSubstSwap, deleteArrow, arrowOf]
    · simp [kinkSubst, kinkSubstSwap, hba, hby]

/-- Away from the tail and the head of `a` and the tail of `y`, the two substitutions agree
once the arrow `some a` is deleted, up to the exchange of the names `none` and `some y`. -/
theorem map_flatMap_deleteArrow_kinkSubstSwap_of_not_mem {a y : κ} (hay : a ≠ y)
    {l : List (κ ⊕ κ)} (h1 : Sum.inl a ∉ l) (h2 : Sum.inr a ∉ l) (h3 : Sum.inl y ∉ l) :
    (l.flatMap fun x => deleteArrow (some a) (kinkSubstSwap a y x)).map
        (Sum.map (Equiv.swap none (some y)) (Equiv.swap none (some y))) =
      l.flatMap fun x => deleteArrow (some a) (kinkSubst a y x) := by
  rw [map_flatMap]
  refine flatMap_congr fun x hx => ?_
  have hya : y ≠ a := hay.symm
  cases x with
  | inl b =>
    have hba : b ≠ a := fun e => h1 (e ▸ hx)
    have hby : b ≠ y := fun e => h3 (e ▸ hx)
    simp [kinkSubst, kinkSubstSwap, deleteArrow, arrowOf, Equiv.swap_apply_def, hba, hby]
  | inr b =>
    have hba : b ≠ a := fun e => h2 (e ▸ hx)
    by_cases hby : b = y
    · subst hby
      simp [kinkSubst, kinkSubstSwap, deleteArrow, arrowOf, hba]
    · simp [kinkSubst, kinkSubstSwap, deleteArrow, arrowOf, Equiv.swap_apply_def, hba, hby]


namespace ArrowSpace

/-- An isolated arrow passes a tail (6T with one more arrow, TC and RI). -/
theorem ofWord_kink_tail {u v : List (κ ⊕ κ)} {a y : κ}
    (h : Valid (u ++ Sum.inl a :: Sum.inr a :: Sum.inl y :: v)) :
    ofWord (u ++ Sum.inl a :: Sum.inr a :: Sum.inl y :: v) =
      ofWord (u ++ Sum.inl y :: Sum.inl a :: Sum.inr a :: v) := by
  obtain ⟨hau, hau', hyu, hav, hav', hyv, -, hay', -⟩ := nodup_triple h.nodup
  have hay : a ≠ y := fun e => hay' (by rw [e])
  have hya : y ≠ a := hay.symm
  set w0 := u ++ Sum.inl a :: Sum.inr a :: Sum.inl y :: v with hw0
  have ha0 : Sum.inl a ∈ w0 := by simp [hw0]
  have hy0 : Sum.inl y ∈ w0 := by simp [hw0]
  have hW : Valid (w0.flatMap (kinkSubst a y)) := valid_flatMap_kinkSubst h ha0 hy0
  have eW : w0.flatMap (kinkSubst a y) = u.flatMap (kinkSubst a y) ++ Sum.inl (some a) ::
      Sum.inl none :: Sum.inr (some a) :: Sum.inl (some y) :: v.flatMap (kinkSubst a y) := by
    simp [hw0, flatMap_append, kinkSubst, hay, hya]
  have h1 : [Sum.inl (some a), Sum.inl none] <:+: w0.flatMap (kinkSubst a y) :=
    pair_infix_iff.2 ⟨u.flatMap (kinkSubst a y), _, eW⟩
  have h2 : [Sum.inr (some a), Sum.inl (some y)] <:+: w0.flatMap (kinkSubst a y) :=
    pair_infix_iff.2 ⟨u.flatMap (kinkSubst a y) ++ [Sum.inl (some a), Sum.inl none],
      v.flatMap (kinkSubst a y), by rw [eW]; simp⟩
  have h3 : [Sum.inr none, Sum.inr (some y)] <:+: w0.flatMap (kinkSubst a y) := by
    obtain ⟨p, q, e⟩ := append_of_mem (h.inr_mem_iff.2 hy0)
    refine pair_infix_iff.2 ⟨p.flatMap (kinkSubst a y), q.flatMap (kinkSubst a y), ?_⟩
    rw [e]
    simp [flatMap_append, kinkSubst]
  have key := ofWord_sixTerm hW (a := some a) (b := none) (c := some y) (by simpa using hay)
    h1 h2 h3
  rw [triangleSwap_flatMap_kinkSubst hay] at key
  have eA : ofWord (deleteArrow (some y) (w0.flatMap (kinkSubst a y))) =
      ofWord (deleteArrow (some y) (w0.flatMap (kinkSubstSwap a y))) := by
    have e1 : deleteArrow (some y) (w0.flatMap (kinkSubst a y)) =
        (u.flatMap fun x => deleteArrow (some y) (kinkSubst a y x)) ++ Sum.inl (some a) ::
          Sum.inl none :: (Sum.inr (some a) ::
            v.flatMap fun x => deleteArrow (some y) (kinkSubst a y x)) := by
      rw [deleteArrow_flatMap, hw0, flatMap_append, flatMap_cons, flatMap_cons, flatMap_cons]
      have c1 : deleteArrow (some y) (kinkSubst a y (Sum.inl a)) =
          [Sum.inl (some a), Sum.inl none] := by
        simp [kinkSubst, deleteArrow, arrowOf, hay]
      have c2 : deleteArrow (some y) (kinkSubst a y (Sum.inr a)) = [Sum.inr (some a)] := by
        simp [kinkSubst, deleteArrow, arrowOf, hay]
      have c3 : deleteArrow (some y) (kinkSubst a y (Sum.inl y)) = [] := by
        simp [kinkSubst, deleteArrow, arrowOf, hya]
      rw [c1, c2, c3]
      rfl
    have e2 : deleteArrow (some y) (w0.flatMap (kinkSubstSwap a y)) =
        (u.flatMap fun x => deleteArrow (some y) (kinkSubst a y x)) ++ Sum.inl none ::
          Sum.inl (some a) :: (Sum.inr (some a) ::
            v.flatMap fun x => deleteArrow (some y) (kinkSubst a y x)) := by
      rw [deleteArrow_flatMap, hw0, flatMap_append, flatMap_cons, flatMap_cons, flatMap_cons,
        flatMap_deleteArrow_kinkSubstSwap_of_not_mem hau hau' hyu,
        flatMap_deleteArrow_kinkSubstSwap_of_not_mem hav hav' hyv]
      have c1 : deleteArrow (some y) (kinkSubstSwap a y (Sum.inl a)) =
          [Sum.inl none, Sum.inl (some a)] := by
        simp [kinkSubstSwap, deleteArrow, arrowOf, hay]
      have c2 : deleteArrow (some y) (kinkSubstSwap a y (Sum.inr a)) = [] := by
        simp [kinkSubstSwap, deleteArrow, arrowOf, hay]
      have c3 : deleteArrow (some y) (kinkSubstSwap a y (Sum.inl y)) = [Sum.inr (some a)] := by
        simp [kinkSubstSwap, deleteArrow, arrowOf, hay, hya]
      rw [c1, c2, c3]
      rfl
    rw [e1, e2]
    refine ofWord_swap_tails ?_
    rw [← e1]
    exact hW.deleteArrow _
  have eC : ofWord (deleteArrow (some a) (w0.flatMap (kinkSubst a y))) =
      ofWord (deleteArrow (some a) (w0.flatMap (kinkSubstSwap a y))) := by
    have e1 : deleteArrow (some a) (w0.flatMap (kinkSubst a y)) =
        (u.flatMap fun x => deleteArrow (some a) (kinkSubst a y x)) ++ Sum.inl none ::
          Sum.inl (some y) :: v.flatMap fun x => deleteArrow (some a) (kinkSubst a y x) := by
      rw [deleteArrow_flatMap, hw0, flatMap_append, flatMap_cons, flatMap_cons, flatMap_cons]
      have c1 : deleteArrow (some a) (kinkSubst a y (Sum.inl a)) = [Sum.inl none] := by
        simp [kinkSubst, deleteArrow, arrowOf]
      have c2 : deleteArrow (some a) (kinkSubst a y (Sum.inr a)) = [] := by
        simp [kinkSubst, deleteArrow, arrowOf, hay]
      have c3 : deleteArrow (some a) (kinkSubst a y (Sum.inl y)) = [Sum.inl (some y)] := by
        simp [kinkSubst, deleteArrow, arrowOf, hya]
      rw [c1, c2, c3]
      rfl
    have e2 : (deleteArrow (some a) (w0.flatMap (kinkSubstSwap a y))).map
        (Sum.map (Equiv.swap none (some y)) (Equiv.swap none (some y))) =
        (u.flatMap fun x => deleteArrow (some a) (kinkSubst a y x)) ++ Sum.inl (some y) ::
          Sum.inl none :: v.flatMap fun x => deleteArrow (some a) (kinkSubst a y x) := by
      rw [deleteArrow_flatMap, hw0, flatMap_append, flatMap_cons, flatMap_cons, flatMap_cons,
        map_append, map_append, map_append, map_append,
        map_flatMap_deleteArrow_kinkSubstSwap_of_not_mem hay hau hau' hyu,
        map_flatMap_deleteArrow_kinkSubstSwap_of_not_mem hay hav hav' hyv]
      have c1 : deleteArrow (some a) (kinkSubstSwap a y (Sum.inl a)) = [Sum.inl none] := by
        simp [kinkSubstSwap, deleteArrow, arrowOf]
      have c2 : deleteArrow (some a) (kinkSubstSwap a y (Sum.inr a)) = [Sum.inl (some y)] := by
        simp [kinkSubstSwap, deleteArrow, arrowOf, hay, hya]
      have c3 : deleteArrow (some a) (kinkSubstSwap a y (Sum.inl y)) = [] := by
        simp [kinkSubstSwap, deleteArrow, arrowOf, hya]
      rw [c1, c2, c3]
      simp
    rw [← ofWord_map (Equiv.swap none (some y))
      (deleteArrow (some a) (w0.flatMap (kinkSubstSwap a y))) (Equiv.injective _).injOn, e2, e1]
    refine ofWord_swap_tails ?_
    rw [← e1]
    exact hW.deleteArrow _
  have eB : ofWord (deleteArrow none (w0.flatMap (kinkSubst a y))) =
      ofWord (deleteArrow none (w0.flatMap (kinkSubstSwap a y))) := by
    rw [eA, eC] at key
    exact add_left_cancel (add_right_cancel key)
  rw [deleteArrow_none_flatMap_kinkSubst, deleteArrow_none_flatMap_kinkSubstSwap hay,
    ofWord_map some _ (Option.some_injective _).injOn,
    ofWord_map some _ (Option.some_injective _).injOn] at eB
  have e3 : swapLetters (Sum.inr a) (Sum.inl y) w0 =
      u ++ Sum.inl a :: Sum.inl y :: Sum.inr a :: v := by
    have e : w0 = (u ++ [Sum.inl a]) ++ Sum.inr a :: Sum.inl y :: v := by simp [hw0]
    rw [e, swapLetters_pair (by simpa using hau') (by simpa using ⟨hyu, hya⟩) hav' hyv]
    simp
  rw [eB, e3]
  refine ofWord_swap_tails (h.perm ?_)
  rw [hw0]
  exact Perm.append_left _ ((Perm.swap _ _ _).cons _)

/-- An isolated arrow passes a block of tails. -/
theorem ofWord_kink_tails {a : κ} {r : List κ} :
    ∀ {u v : List (κ ⊕ κ)}, Valid (u ++ Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v)) →
      ofWord (u ++ Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v)) =
        ofWord (u ++ r.map Sum.inl ++ Sum.inl a :: Sum.inr a :: v) := by
  induction r with
  | nil => intro u v _; simp
  | cons y r ih =>
    intro u v h
    rw [map_cons, cons_append] at h ⊢
    have e : (u ++ [Sum.inl y]) ++ Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v) =
        u ++ Sum.inl y :: Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v) := by simp
    have h' : Valid ((u ++ [Sum.inl y]) ++ Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v)) := by
      rw [e]
      exact h.perm (Perm.append_left u (perm_middle (l₁ := [Sum.inl a, Sum.inr a])))
    calc ofWord (u ++ Sum.inl a :: Sum.inr a :: Sum.inl y :: (r.map Sum.inl ++ v))
        = ofWord (u ++ Sum.inl y :: Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v)) :=
          ofWord_kink_tail h
      _ = ofWord ((u ++ [Sum.inl y]) ++ Sum.inl a :: Sum.inr a :: (r.map Sum.inl ++ v)) := by
          rw [e]
      _ = ofWord ((u ++ [Sum.inl y]) ++ r.map Sum.inl ++ Sum.inl a :: Sum.inr a :: v) := ih h'
      _ = ofWord (u ++ Sum.inl y :: r.map Sum.inl ++ Sum.inl a :: Sum.inr a :: v) := by simp

/-- A block of tails followed by the heads of the same arrows in the same order is a row of
isolated arrows. -/
theorem ofWord_tails_heads {s : List κ} :
    ∀ {u v : List (κ ⊕ κ)}, Valid (u ++ s.map Sum.inl ++ s.map Sum.inr ++ v) →
      ofWord (u ++ s.map Sum.inl ++ s.map Sum.inr ++ v) =
        ofWord (u ++ (s.flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v) := by
  induction s with
  | nil => intro u v _; simp
  | cons t s ih =>
    intro u v h
    have p : t :: s ~ s ++ [t] := (perm_append_singleton t s).symm
    have e1 : u ++ (t :: s).map Sum.inl ++ (t :: s).map Sum.inr ++ v =
        u ++ (t :: s).map Sum.inl ++ ((t :: s).map Sum.inr ++ v) := append_assoc ..
    have e2 : u ++ (s ++ [t]).map Sum.inl ++ ((t :: s).map Sum.inr ++ v) =
        u ++ s.map Sum.inl ++ Sum.inl t :: Sum.inr t :: (s.map Sum.inr ++ v) := by simp
    have e3 : (u ++ [Sum.inl t, Sum.inr t]) ++ s.map Sum.inl ++ s.map Sum.inr ++ v =
        u ++ Sum.inl t :: Sum.inr t :: (s.map Sum.inl ++ (s.map Sum.inr ++ v)) := by simp
    have e4 : (u ++ [Sum.inl t, Sum.inr t]) ++ (s.flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v =
        u ++ ((t :: s).flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v := by simp
    have h1 : Valid (u ++ (t :: s).map Sum.inl ++ ((t :: s).map Sum.inr ++ v)) := e1 ▸ h
    have h2 : Valid (u ++ Sum.inl t :: Sum.inr t :: (s.map Sum.inl ++ (s.map Sum.inr ++ v))) := by
      refine h1.perm ?_
      rw [append_assoc, map_cons, map_cons, cons_append, cons_append]
      exact Perm.append_left u (perm_middle.cons _)
    have h3 : Valid ((u ++ [Sum.inl t, Sum.inr t]) ++ s.map Sum.inl ++ s.map Sum.inr ++ v) :=
      e3 ▸ h2
    calc ofWord (u ++ (t :: s).map Sum.inl ++ (t :: s).map Sum.inr ++ v)
        = ofWord (u ++ (s ++ [t]).map Sum.inl ++ ((t :: s).map Sum.inr ++ v)) := by
          rw [e1, ofWord_perm_tails p h1]
      _ = ofWord (u ++ Sum.inl t :: Sum.inr t :: (s.map Sum.inl ++ (s.map Sum.inr ++ v))) := by
          rw [e2, ofWord_kink_tails h2]
      _ = ofWord (u ++ ((t :: s).flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v) := by
          rw [← e3, ih h3, e4]

/-- A block of heads followed by the tails of the same arrows in the same order is a row of
isolated arrows. -/
theorem ofWord_heads_tails {s : List κ} :
    ∀ {u v : List (κ ⊕ κ)}, Valid (u ++ s.map Sum.inr ++ s.map Sum.inl ++ v) →
      ofWord (u ++ s.map Sum.inr ++ s.map Sum.inl ++ v) =
        ofWord (u ++ (s.flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v) := by
  induction s using List.reverseRecOn with
  | nil => intro u v _; simp
  | append_singleton s t ih =>
    intro u v h
    have p : s ++ [t] ~ t :: s := perm_append_singleton t s
    have e1 : u ++ (s ++ [t]).map Sum.inr ++ (s ++ [t]).map Sum.inl ++ v =
        (u ++ s.map Sum.inr ++ [Sum.inr t]) ++ (s ++ [t]).map Sum.inl ++ v := by simp
    have e2 : (u ++ s.map Sum.inr ++ [Sum.inr t]) ++ (t :: s).map Sum.inl ++ v =
        (u ++ s.map Sum.inr) ++ Sum.inr t :: Sum.inl t :: (s.map Sum.inl ++ v) := by simp
    have e4 : u ++ (s.flatMap fun a => [Sum.inl a, Sum.inr a]) ++ (Sum.inl t :: Sum.inr t :: v) =
        u ++ ((s ++ [t]).flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v := by simp
    have h1 : Valid ((u ++ s.map Sum.inr ++ [Sum.inr t]) ++ (s ++ [t]).map Sum.inl ++ v) :=
      e1 ▸ h
    have h2 : Valid ((u ++ s.map Sum.inr) ++ Sum.inl t :: Sum.inr t :: (s.map Sum.inl ++ v)) := by
      refine (h1.perm ((Perm.append_left _ (p.map Sum.inl)).append_right v)).perm ?_
      rw [e2]
      exact Perm.append_left _ (Perm.swap ..)
    have h3 : Valid (u ++ s.map Sum.inr ++ s.map Sum.inl ++ (Sum.inl t :: Sum.inr t :: v)) := by
      refine h2.perm ?_
      rw [append_assoc (u ++ s.map Sum.inr)]
      exact Perm.append_left _ (perm_append_comm_assoc [Sum.inl t, Sum.inr t] _ v)
    calc ofWord (u ++ (s ++ [t]).map Sum.inr ++ (s ++ [t]).map Sum.inl ++ v)
        = ofWord ((u ++ s.map Sum.inr) ++ Sum.inr t :: Sum.inl t :: (s.map Sum.inl ++ v)) := by
          rw [e1, ofWord_perm_tails p h1, e2]
      _ = ofWord ((u ++ s.map Sum.inr) ++ Sum.inl t :: Sum.inr t :: (s.map Sum.inl ++ v)) :=
          (ofWord_swap_kink h2).symm
      _ = ofWord (u ++ ((s ++ [t]).flatMap fun a => [Sum.inl a, Sum.inr a]) ++ v) := by
          rw [ofWord_kink_tails h2, ih h3, e4]

/-- A block of kinks may be turned over. -/
theorem ofWord_kink_block {u v : List (κ ⊕ κ)} {s : List κ}
    (h : Valid (u ++ s.map Sum.inl ++ s.map Sum.inr ++ v)) :
    ofWord (u ++ s.map Sum.inl ++ s.map Sum.inr ++ v) =
      ofWord (u ++ s.map Sum.inr ++ s.map Sum.inl ++ v) := by
  have p : u ++ s.map Sum.inl ++ s.map Sum.inr ++ v ~ u ++ s.map Sum.inr ++ s.map Sum.inl ++ v := by
    rw [append_assoc u (s.map Sum.inl), append_assoc u (s.map Sum.inr)]
    exact (Perm.append_left u perm_append_comm).append_right v
  rw [ofWord_tails_heads h, ofWord_heads_tails (h.perm p)]

omit [DecidableEq ι] in
/-- The cabling of a word with two marked consecutive letters. -/
theorem flatMap_cableBlock_pair (k : ι → ℕ) (p q : ι ⊕ ι) (u v : List (ι ⊕ ι)) :
    (u ++ p :: q :: v).flatMap (cableBlock k) =
      u.flatMap (cableBlock k) ++ cableBlock k p ++ cableBlock k q ++ v.flatMap (cableBlock k) := by
  simp [flatMap_append]

/-- Cabling and exchanging two consecutive tails: the classes agree. -/
theorem ofWord_cable_swap_tails {x : List (ι ⊕ ι)} (hv : Valid x) {a b : ι}
    (h : [Sum.inl a, Sum.inl b] <:+: x) (k : ι → ℕ) :
    ofWord ((swapLetters (Sum.inl a) (Sum.inl b) x).flatMap (cableBlock k)) =
      ofWord (x.flatMap (cableBlock k)) := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hv.nodup
  have hs : Valid (u ++ Sum.inl b :: Sum.inl a :: v) :=
    hv.perm (Perm.append_left _ (Perm.swap ..))
  have hc := valid_flatMap_cableBlock hs k
  have e : ∀ p q : ι, (u ++ Sum.inl p :: Sum.inl q :: v).flatMap (cableBlock k) =
      u.flatMap (cableBlock k) ++ (((List.range (k p)).map fun c => (p, c)) ++
        (List.range (k q)).map fun c => (q, c)).map Sum.inl ++ v.flatMap (cableBlock k) :=
    fun p q => by
      rw [flatMap_cableBlock_pair, cableBlock_inl, cableBlock_inl, map_append,
        append_assoc (u.flatMap _)]
  rw [e] at hc
  rw [swapLetters_pair h1 h2 h3 h4, e, e]
  exact ofWord_perm_tails perm_append_comm hc

/-- Cabling and turning over a kink: the classes agree. -/
theorem ofWord_cable_swap_kink {x : List (ι ⊕ ι)} (hv : Valid x) {a : ι}
    (h : Adjacent x (Sum.inl a) (Sum.inr a)) (k : ι → ℕ) :
    ofWord ((swapLetters (Sum.inl a) (Sum.inr a) x).flatMap (cableBlock k)) =
      ofWord (x.flatMap (cableBlock k)) := by
  rcases h with h | h
  · obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
    obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hv.nodup
    have hc := valid_flatMap_cableBlock hv k
    rw [flatMap_cableBlock_pair, cableBlock_inl, cableBlock_inr] at hc
    rw [swapLetters_pair h1 h2 h3 h4, flatMap_cableBlock_pair, flatMap_cableBlock_pair,
      cableBlock_inl, cableBlock_inr]
    exact (ofWord_kink_block hc).symm
  · obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
    obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hv.nodup
    have hs : Valid (u ++ Sum.inl a :: Sum.inr a :: v) :=
      hv.perm (Perm.append_left _ (Perm.swap ..))
    have hc := valid_flatMap_cableBlock hs k
    have e : swapLetters (Sum.inl a) (Sum.inr a) (u ++ Sum.inr a :: Sum.inl a :: v) =
        u ++ Sum.inl a :: Sum.inr a :: v := by
      unfold swapLetters
      rw [Equiv.swap_comm]
      exact swapLetters_pair h1 h2 h3 h4
    rw [flatMap_cableBlock_pair, cableBlock_inl, cableBlock_inr] at hc
    rw [e, flatMap_cableBlock_pair, flatMap_cableBlock_pair, cableBlock_inl, cableBlock_inr]
    exact ofWord_kink_block hc

end ArrowSpace

end WKnot


end
