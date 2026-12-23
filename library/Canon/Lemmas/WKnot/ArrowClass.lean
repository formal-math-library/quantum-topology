import Canon.Lemmas.WKnot.GaussDiagram

/-!
# Classes of words in the space of arrow diagrams, and cabling

The class `ArrowSpace.ofWord w` of the arrow diagram of a word over any type of arrow names,
the TC, RI and 6T relations in this form, and the cabling of a word: every arrow `a` is
replaced by `k a` parallel copies.
-/

namespace WKnot

open List

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

namespace ArrowSpace

/-- The class in the space of arrow diagrams of the arrow diagram of a word. -/
noncomputable def ofWord (w : List (ι ⊕ ι)) : ArrowSpace :=
  of (ArrowDiagram.ofWord w)

/-- The class of a word does not depend on the names of its arrows. -/
theorem ofWord_map (f : ι → κ) (w : List (ι ⊕ ι)) (hf : Set.InjOn f (arrows w)) :
    ofWord (w.map (Sum.map f f)) = ofWord w := by
  unfold ofWord
  rw [ArrowDiagram.ofWord_map f w hf]

theorem ofWord_mem_degreePart {w : List (ι ⊕ ι)} (h : Valid w) :
    ofWord w ∈ degreePart (tails w).length :=
  Submodule.subset_span ⟨_, ArrowDiagram.degree_ofWord h, rfl⟩

/-- The TC relation: two consecutive tails may be exchanged. -/
theorem ofWord_swap_tails {u v : List (ι ⊕ ι)} {a b : ι}
    (h : Valid (u ++ Sum.inl a :: Sum.inl b :: v)) :
    ofWord (u ++ Sum.inl a :: Sum.inl b :: v) = ofWord (u ++ Sum.inl b :: Sum.inl a :: v) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair h.nodup
  have key := of_eq_of_tcPair (tcPair_ofWord h (a := a) (b := b) (pair_infix_iff.2 ⟨u, v, rfl⟩))
  rwa [swapLetters_pair h1 h2 h3 h4] at key

/-- The RI relation: an isolated arrow may be reversed. -/
theorem ofWord_swap_kink {u v : List (ι ⊕ ι)} {a : ι}
    (h : Valid (u ++ Sum.inl a :: Sum.inr a :: v)) :
    ofWord (u ++ Sum.inl a :: Sum.inr a :: v) = ofWord (u ++ Sum.inr a :: Sum.inl a :: v) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair h.nodup
  have key := of_eq_of_riPair (riPair_ofWord h (a := a) (pair_infix_iff.2 ⟨u, v, rfl⟩))
  rwa [swapLetters_pair h1 h2 h3 h4] at key

/-- The 6T relation for a triangle `a`, `b`, `c` of a valid word. -/
theorem ofWord_sixTerm {w : List (ι ⊕ ι)} (hw : Valid w) {a b c : ι} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    ofWord (deleteArrow c w) + ofWord (deleteArrow b w) + ofWord (deleteArrow a w) =
      ofWord (deleteArrow c (triangleSwap a b c w)) +
        ofWord (deleteArrow b (triangleSwap a b c w)) +
          ofWord (deleteArrow a (triangleSwap a b c w)) := by
  have key := proj_eq_zero_of_mem (sixComb_mem hw hac h1 h2 h3)
  unfold sixComb at key
  simp only [map_sub, map_add, proj_single, one_smul] at key
  unfold ofWord
  rw [← sub_eq_zero, ← key]
  abel

/-- By the TC relations, a block of consecutive tails may be rearranged. -/
theorem ofWord_perm_tails {s t : List ι} (p : s ~ t) :
    ∀ {u v : List (ι ⊕ ι)}, Valid (u ++ s.map Sum.inl ++ v) →
      ofWord (u ++ s.map Sum.inl ++ v) = ofWord (u ++ t.map Sum.inl ++ v) := by
  induction p with
  | nil => intro u v _; rfl
  | cons x _ ih =>
    intro u v h
    have e : ∀ r : List ι, u ++ (x :: r).map Sum.inl ++ v =
        (u ++ [Sum.inl x]) ++ r.map Sum.inl ++ v := fun r => by simp
    rw [e] at h ⊢
    rw [e, ih h]
  | swap x y r =>
    intro u v h
    have e : ∀ p q : ι, u ++ (p :: q :: r).map Sum.inl ++ v =
        u ++ Sum.inl p :: Sum.inl q :: (r.map Sum.inl ++ v) := fun p q => by simp
    rw [e] at h ⊢
    rw [e, ofWord_swap_tails h]
  | trans p₁ _ ih₁ ih₂ =>
    intro u v h
    rw [ih₁ h]
    refine ih₂ (h.perm ?_)
    exact (Perm.append_left u (p₁.map Sum.inl)).append_right v

end ArrowSpace

/-! ### Words obtained by substitution -/

theorem flatMap_pair_infix {α β : Type*} {x : List α} {p q : α} (h : [p, q] <:+: x)
    (σ : α → List β) : ∃ u v, x.flatMap σ = u ++ σ p ++ σ q ++ v ∧
      ∀ τ : α → List β, (∀ l ∈ x, l ≠ p → l ≠ q → τ l = σ l) → x.Nodup →
        x.flatMap τ = u ++ τ p ++ τ q ++ v := by
  obtain ⟨x₁, x₂, rfl⟩ := pair_infix_iff.1 h
  refine ⟨x₁.flatMap σ, x₂.flatMap σ, by simp, fun τ hτ hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair hn
  have e1 : x₁.flatMap τ = x₁.flatMap σ := flatMap_congr fun l hl =>
    hτ l (by simp [hl]) (fun e => h1 (e ▸ hl)) (fun e => h2 (e ▸ hl))
  have e2 : x₂.flatMap τ = x₂.flatMap σ := flatMap_congr fun l hl =>
    hτ l (by simp [hl]) (fun e => h3 (e ▸ hl)) (fun e => h4 (e ▸ hl))
  simp [e1, e2]

/-! ### Cabling -/

/-- The block of `k a` parallel copies `(a, 0), …, (a, k a - 1)` of an end of the arrow `a`. -/
def cableBlock (k : ι → ℕ) (x : ι ⊕ ι) : List ((ι × ℕ) ⊕ (ι × ℕ)) :=
  (List.range (k (arrowOf x))).map fun c => Sum.map (·, c) (·, c) x

omit [DecidableEq ι] in
theorem cableBlock_inl (k : ι → ℕ) (a : ι) :
    cableBlock k (Sum.inl a) = ((List.range (k a)).map fun c => (a, c)).map Sum.inl := by
  simp [cableBlock, arrowOf]

omit [DecidableEq ι] in
theorem cableBlock_inr (k : ι → ℕ) (a : ι) :
    cableBlock k (Sum.inr a) = ((List.range (k a)).map fun c => (a, c)).map Sum.inr := by
  simp [cableBlock, arrowOf]

omit [DecidableEq ι] in
theorem tails_map_inl (l : List ι) : tails (l.map Sum.inl) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [DecidableEq ι] in
theorem tails_map_inr (l : List ι) : tails (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [DecidableEq ι] in
theorem heads_map_inl (l : List ι) : heads (l.map Sum.inl) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [DecidableEq ι] in
theorem heads_map_inr (l : List ι) : heads (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

omit [DecidableEq ι] in
theorem tails_flatMap_cableBlock (k : ι → ℕ) (w : List (ι ⊕ ι)) :
    tails (w.flatMap (cableBlock k)) =
      (tails w).flatMap fun a => (List.range (k a)).map fun c => (a, c) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => rw [flatMap_cons, tails_append, ih, cableBlock_inl, tails_map_inl]; simp
    | inr a => rw [flatMap_cons, tails_append, ih, cableBlock_inr, tails_map_inr]; simp

omit [DecidableEq ι] in
theorem heads_flatMap_cableBlock (k : ι → ℕ) (w : List (ι ⊕ ι)) :
    heads (w.flatMap (cableBlock k)) =
      (heads w).flatMap fun a => (List.range (k a)).map fun c => (a, c) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => rw [flatMap_cons, heads_append, ih, cableBlock_inl, heads_map_inl]; simp
    | inr a => rw [flatMap_cons, heads_append, ih, cableBlock_inr, heads_map_inr]; simp

omit [DecidableEq ι] in
/-- The cabling of a valid word is valid. -/
theorem valid_flatMap_cableBlock {w : List (ι ⊕ ι)} (hw : Valid w) (k : ι → ℕ) :
    Valid (w.flatMap (cableBlock k)) := by
  refine ⟨?_, ?_⟩
  · rw [tails_flatMap_cableBlock, nodup_flatMap]
    refine ⟨fun a _ => (nodup_range).map fun c d e => (Prod.mk.inj e).2, ?_⟩
    refine hw.1.imp fun {a b} hab => ?_
    intro l h1 h2
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨d, -, e⟩ := List.mem_map.1 h2
    exact hab (Prod.mk.inj e).1.symm
  · rw [tails_flatMap_cableBlock, heads_flatMap_cableBlock]
    exact hw.2.flatMap_right _

omit [DecidableEq ι] in
theorem length_tails_flatMap_cableBlock (k : ι → ℕ) (w : List (ι ⊕ ι)) :
    (tails (w.flatMap (cableBlock k))).length = ((tails w).map k).sum := by
  rw [tails_flatMap_cableBlock, length_flatMap]
  simp

omit [DecidableEq ι] in
theorem flatMap_cableBlock_congr {k k' : ι → ℕ} {w : List (ι ⊕ ι)}
    (h : ∀ x ∈ w, k (arrowOf x) = k' (arrowOf x)) :
    w.flatMap (cableBlock k) = w.flatMap (cableBlock k') :=
  flatMap_congr fun x hx => by unfold cableBlock; rw [h x hx]

theorem flatMap_filter_of_eq_nil {α β : Type*} (p : α → Bool) (σ : α → List β) (w : List α)
    (h : ∀ x ∈ w, p x = false → σ x = []) : (w.filter p).flatMap σ = w.flatMap σ := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have ih' := ih fun y hy => h y (mem_cons_of_mem _ hy)
    by_cases hx : p x = true
    · rw [filter_cons_of_pos hx, flatMap_cons, flatMap_cons, ih']
    · rw [filter_cons_of_neg hx, flatMap_cons, ih', h x mem_cons_self (by simpa using hx)]
      rfl

/-- Arrows with no copies may be deleted before cabling. -/
theorem flatMap_cableBlock_deleteArrow {k : ι → ℕ} {a : ι} (h : k a = 0) (w : List (ι ⊕ ι)) :
    (deleteArrow a w).flatMap (cableBlock k) = w.flatMap (cableBlock k) := by
  refine flatMap_filter_of_eq_nil _ _ _ fun x _ hx => ?_
  have e : arrowOf x = a := by simpa using hx
  simp [cableBlock, e, h]

theorem flatMap_cableBlock_eraseArrows {k : ι → ℕ} {T : Finset ι} (h : ∀ a ∈ T, k a = 0)
    (w : List (ι ⊕ ι)) : (eraseArrows T w).flatMap (cableBlock k) = w.flatMap (cableBlock k) := by
  refine flatMap_filter_of_eq_nil _ _ _ fun x _ hx => ?_
  have e : arrowOf x ∈ T := by simpa using hx
  simp [cableBlock, h _ e]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Cabling commutes with a renaming of the arrows. -/
theorem flatMap_cableBlock_map (f : ι → κ) (k : κ → ℕ) (w : List (ι ⊕ ι)) :
    (w.map (Sum.map f f)).flatMap (cableBlock k) =
      (w.flatMap (cableBlock (k ∘ f))).map (Sum.map (Prod.map f id) (Prod.map f id)) := by
  rw [flatMap_map, map_flatMap]
  refine flatMap_congr fun x _ => ?_
  cases x <;> simp [cableBlock, arrowOf]

omit [DecidableEq ι] in
theorem arrows_flatMap_cableBlock_subset (k : ι → ℕ) (w : List (ι ⊕ ι)) :
    arrows (w.flatMap (cableBlock k)) ⊆ {p | p.1 ∈ arrows w} := by
  intro p hp
  have hp' : Sum.inl p ∈ w.flatMap (cableBlock k) ∨ Sum.inr p ∈ w.flatMap (cableBlock k) := hp
  simp only [mem_flatMap, cableBlock, List.mem_map, List.mem_range] at hp'
  rcases hp' with ⟨x, hx, c, -, e⟩ | ⟨x, hx, c, -, e⟩
  · cases x with
    | inl a => simp only [Sum.map_inl, Sum.inl.injEq] at e; subst e; exact Or.inl hx
    | inr a => simp at e
  · cases x with
    | inl a => simp at e
    | inr a => simp only [Sum.map_inr, Sum.inr.injEq] at e; subst e; exact Or.inr hx

end WKnot
