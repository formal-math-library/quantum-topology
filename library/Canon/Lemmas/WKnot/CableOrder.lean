import Canon.Lemmas.WKnot.ExpansionTerm

/-!
# The order of the parallel arrows of a cable

When every arrow of a word is replaced by parallel arrows, the copies of each end of an arrow
are consecutive, and the copies of its tail stand in the same order as the copies of its head.
Placing the heads in the opposite order gives a word of the same class in the space of arrow
diagrams: after the copies are renamed, the two words differ by rearrangements of blocks of
consecutive tails, which the TC relations allow.
-/

namespace WKnot

open List

variable {ι : Type*} [DecidableEq ι]

/-- The block of `k a` copies of an end of the arrow `a`, the copies of a tail in the order
`(a, 0), …, (a, k a - 1)` and the copies of a head in the opposite order. -/
def cableBlockRev (k : ι → ℕ) (x : ι ⊕ ι) : List ((ι × ℕ) ⊕ (ι × ℕ)) :=
  (List.range (k (arrowOf x))).map fun c => Sum.map (·, c) (·, k (arrowOf x) - 1 - c) x

omit [DecidableEq ι] in
/-- The copies of an arrow `a` in a word cabled with the heads in the opposite order are
numbered below `k a`. -/
theorem lt_of_mem_arrows_flatMap_cableBlockRev (k : ι → ℕ) (w : List (ι ⊕ ι)) {p : ι × ℕ}
    (hp : p ∈ arrows (w.flatMap (cableBlockRev k))) : p.2 < k p.1 := by
  have hp' : Sum.inl p ∈ w.flatMap (cableBlockRev k) ∨
      Sum.inr p ∈ w.flatMap (cableBlockRev k) := hp
  simp only [mem_flatMap, cableBlockRev, List.mem_map, List.mem_range] at hp'
  rcases hp' with ⟨x, -, c, hc, e⟩ | ⟨x, -, c, hc, e⟩
  · cases x with
    | inl a => simp only [Sum.map_inl, Sum.inl.injEq] at e; subst e; exact hc
    | inr a => simp at e
  · cases x with
    | inl a => simp at e
    | inr a =>
      simp only [Sum.map_inr, Sum.inr.injEq] at e
      subst e
      simp only [arrowOf, Sum.elim_inr, id] at hc ⊢
      omega

namespace ArrowSpace

/-- Two substitutions into a word that put at every letter either the same block, or two
blocks of tails that are rearrangements of each other, give words of the same class. -/
theorem ofWord_flatMap_eq_of_perm_tails {α κ : Type*} [DecidableEq κ]
    {σ τ : α → List (κ ⊕ κ)}
    (h : ∀ x, τ x = σ x ∨ ∃ s t : List κ, s ~ t ∧ σ x = s.map Sum.inl ∧ τ x = t.map Sum.inl) :
    ∀ (w : List α) (u : List (κ ⊕ κ)), Valid (u ++ w.flatMap σ) →
      ofWord (u ++ w.flatMap τ) = ofWord (u ++ w.flatMap σ) := by
  intro w
  induction w with
  | nil => intro u _; rfl
  | cons x w ih =>
    intro u hv
    rw [flatMap_cons, ← append_assoc] at hv ⊢
    rw [flatMap_cons, ← append_assoc]
    have hp : u ++ σ x ++ w.flatMap σ ~ u ++ τ x ++ w.flatMap σ := by
      refine (Perm.append_left u ?_).append_right _
      rcases h x with e | ⟨s, t, p, e1, e2⟩
      · rw [e]
      · rw [e1, e2]; exact p.map _
    rw [ih (u ++ τ x) (hv.perm hp)]
    rcases h x with e | ⟨s, t, p, e1, e2⟩
    · rw [e]
    · rw [e1, e2]
      rw [e1] at hv
      exact (ofWord_perm_tails p hv).symm

/-- **The order of the heads of a cable does not matter**: the word in which every arrow `a`
is replaced by `k a` arrows whose heads stand in the opposite order to their tails has the
same class as the word in which it is replaced by `k a` parallel arrows. -/
theorem ofWord_flatMap_cableBlockRev {w : List (ι ⊕ ι)} (hw : Valid w) (k : ι → ℕ) :
    ofWord (w.flatMap (cableBlockRev k)) = ofWord (w.flatMap (cableBlock k)) := by
  -- rename the copy `(a, c)` to `(a, k a - 1 - c)`: the heads come in order, the tails reversed
  have hinj : Set.InjOn (fun p : ι × ℕ => (p.1, k p.1 - 1 - p.2))
      (arrows (w.flatMap (cableBlockRev k))) := by
    intro p hp q hq e
    have h1 := lt_of_mem_arrows_flatMap_cableBlockRev k w hp
    have h2 := lt_of_mem_arrows_flatMap_cableBlockRev k w hq
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext e1 ?_
    rw [← e1] at h2 e2
    omega
  rw [← ofWord_map _ _ hinj, List.map_flatMap]
  have key := ofWord_flatMap_eq_of_perm_tails (σ := cableBlock k)
    (τ := fun x => (cableBlockRev k x).map
      (Sum.map (fun p : ι × ℕ => (p.1, k p.1 - 1 - p.2)) fun p : ι × ℕ => (p.1, k p.1 - 1 - p.2)))
    ?_ w [] (by simpa using valid_flatMap_cableBlock hw k)
  · simpa using key
  · intro x
    cases x with
    | inr a =>
      left
      simp only [cableBlockRev, cableBlock, arrowOf, Sum.elim_inr, id, List.map_map]
      refine List.map_congr_left fun c hc => ?_
      have hc' := List.mem_range.1 hc
      simp only [Function.comp_apply, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq, true_and]
      omega
    | inl a =>
      right
      refine ⟨(List.range (k a)).map fun c => (a, c),
        (List.range (k a)).map fun c => (a, k a - 1 - c), ?_, ?_, ?_⟩
      · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun p => ?_
        · exact nodup_range.map fun c d e => (Prod.mk.inj e).2
        · refine nodup_range.map_on fun c hc d hd e => ?_
          have h1 := List.mem_range.1 hc
          have h2 := List.mem_range.1 hd
          have := (Prod.mk.inj e).2
          omega
        · simp only [List.mem_map, List.mem_range]
          constructor
          · rintro ⟨c, hc, rfl⟩
            exact ⟨k a - 1 - c, by omega, by congr 1; omega⟩
          · rintro ⟨c, hc, rfl⟩
            exact ⟨k a - 1 - c, by omega, rfl⟩
      · simp [cableBlock, arrowOf]
      · simp [cableBlockRev, arrowOf]

end ArrowSpace

end WKnot
