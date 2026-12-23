import Canon.Lemmas.WFoam.ArrowKnot
import Canon.Lemmas.WKnot.Coproduct
import Canon.Lemmas.WKnot.Sliding

/-!
# Arrow diagrams on one strand and on a long line: the equivalence

The comparison map `WFoamB.ArrowAlgebra.toKnot` from the algebra `𝒜ˢʷ(↑₁)` of arrow diagrams on
one vertical strand (relations TC, 4T, RI) to the space `𝒜ˢʷ(↑)` of arrow diagrams on a long
line (relations TC, 6T, RI) is a bijection. Its inverse sends the class of an arrow diagram on
the line to the class of the diagram on the strand with the same word; it respects the
relations because a 6T relation is the sum of a TC relation and a 4T relation.

## Main results

* `WFoamB.ArrowAlgebra.fromKnot`: the linear map from `WKnot.ArrowSpace` to
  `WFoamB.ArrowAlgebra ℚ 1`.
* `WFoamB.ArrowAlgebra.knotEquiv`: the linear equivalence.
* `WFoamB.ArrowAlgebra.mul_comm_one`: the algebra of arrow diagrams on one strand is
  commutative.
-/

namespace WKnot

variable {ι : Type*} [DecidableEq ι]

/-- After the third arrow of a triangle is removed, the exchange of letters of a third
Reidemeister move exchanges the tails of the first two arrows. -/
theorem deleteArrow_triangleSwap_third {w : List (ι ⊕ ι)} (hw : w.Nodup) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    deleteArrow c (triangleSwap a b c w) =
      swapLetters (Sum.inl a) (Sum.inl b) (deleteArrow c w) := by
  have n1 : (swapLetters (Sum.inr b) (Sum.inr c) w).Nodup := hw.map (Equiv.swap _ _).injective
  have i2 : [Sum.inr a, Sum.inl c] <:+: swapLetters (Sum.inr b) (Sum.inr c) w :=
    pair_infix_swapLetters h2 (by simp [hab]) (by simp [hac]) (by simp) (by simp)
  unfold triangleSwap
  rw [deleteArrow_eq_filter, deleteArrow_eq_filter,
    filter_arrowOf_swapLetters (p := fun t => decide (t ≠ c)) (by simp [hac, hbc]),
    filter_arrowOf_swapLetters_of_not_both (p := fun t => decide (t ≠ c)) n1 i2 (by simp),
    filter_arrowOf_swapLetters_of_not_both (p := fun t => decide (t ≠ c)) hw h3 (by simp)]

/-- After the second arrow of a triangle is removed, the exchange of letters of a third
Reidemeister move exchanges the head of the first arrow and the tail of the third. -/
theorem deleteArrow_triangleSwap_second {w : List (ι ⊕ ι)} (hw : w.Nodup) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    deleteArrow b (triangleSwap a b c w) =
      swapLetters (Sum.inr a) (Sum.inl c) (deleteArrow b w) := by
  have n1 : (swapLetters (Sum.inr b) (Sum.inr c) w).Nodup := hw.map (Equiv.swap _ _).injective
  have n2 : (swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w)).Nodup :=
    n1.map (Equiv.swap _ _).injective
  have i1 : [Sum.inl a, Sum.inl b] <:+:
      swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) :=
    pair_infix_swapLetters (pair_infix_swapLetters h1 (by simp) (by simp) (by simp) (by simp))
      (by simp) (by simp [hac]) (by simp) (by simp [hbc])
  unfold triangleSwap
  rw [deleteArrow_eq_filter, deleteArrow_eq_filter,
    filter_arrowOf_swapLetters_of_not_both (p := fun t => decide (t ≠ b)) n2 i1 (by simp),
    filter_arrowOf_swapLetters (p := fun t => decide (t ≠ b)) (by simp [hab, hbc.symm]),
    filter_arrowOf_swapLetters_of_not_both (p := fun t => decide (t ≠ b)) hw h3 (by simp)]

/-- After the first arrow of a triangle is removed, the exchange of letters of a third
Reidemeister move exchanges the heads of the last two arrows. -/
theorem deleteArrow_triangleSwap_first {w : List (ι ⊕ ι)} (hw : w.Nodup) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w)
    (h2 : [Sum.inr a, Sum.inl c] <:+: w) :
    deleteArrow a (triangleSwap a b c w) =
      swapLetters (Sum.inr b) (Sum.inr c) (deleteArrow a w) := by
  have n1 : (swapLetters (Sum.inr b) (Sum.inr c) w).Nodup := hw.map (Equiv.swap _ _).injective
  have n2 : (swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w)).Nodup :=
    n1.map (Equiv.swap _ _).injective
  have i2 : [Sum.inr a, Sum.inl c] <:+: swapLetters (Sum.inr b) (Sum.inr c) w :=
    pair_infix_swapLetters h2 (by simp [hab]) (by simp [hac]) (by simp) (by simp)
  have i1 : [Sum.inl a, Sum.inl b] <:+:
      swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) :=
    pair_infix_swapLetters (pair_infix_swapLetters h1 (by simp) (by simp) (by simp) (by simp))
      (by simp) (by simp [hac]) (by simp) (by simp [hbc])
  unfold triangleSwap
  rw [deleteArrow_eq_filter, deleteArrow_eq_filter,
    filter_arrowOf_swapLetters_of_not_both (p := fun t => decide (t ≠ a)) n2 i1 (by simp),
    filter_arrowOf_swapLetters_of_not_both (p := fun t => decide (t ≠ a)) n1 i2 (by simp),
    filter_arrowOf_swapLetters (p := fun t => decide (t ≠ a)) (by simp [hab.symm, hac.symm])]

end WKnot

namespace WFoamB

open List

namespace ArrowWord

/-- The ends of a family of words on one strand are the letters of its word. -/
theorem ends_fin_one (w : Fin 1 → List (ℕ ⊕ ℕ)) : ends w = w 0 := by
  unfold ends
  rw [show List.finRange 1 = [(0 : Fin 1)] from rfl, flatMap_cons, flatMap_nil, append_nil]

/-- Moving a letter next to another one commutes with a renaming of the letters that is
one to one on the letters of the word. -/
theorem map_flatMap_move {g : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {w : List (ℕ ⊕ ℕ)} {m m' : ℕ ⊕ ℕ}
    (hg : Set.InjOn g {x | x ∈ w}) (hm : m ∈ w) (hm' : m' ∈ w) (below : Bool) :
    (w.map g).flatMap (move (g m) (g m') below) = (w.flatMap (move m m' below)).map g := by
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  unfold move
  by_cases h1 : e = m
  · subst h1
    simp
  · have h1' : g e ≠ g m := fun h => h1 (hg he hm h)
    by_cases h2 : e = m'
    · subst h2
      cases below <;> simp [h1, h1']
    · have h2' : g e ≠ g m' := fun h => h2 (hg he hm' h)
      simp [h1, h1', h2, h2']

/-- Two rules of substitution that agree away from two consecutive letters of a word without
repetitions, and on the pair of them taken together, give the same word. -/
theorem flatMap_eq_of_pair {α β : Type*} {x : List α} {p q : α} (h : [p, q] <:+: x)
    (hn : x.Nodup) {σ τ : α → List β} (hoff : ∀ l ∈ x, l ≠ p → l ≠ q → τ l = σ l)
    (hpq : σ p ++ σ q = τ p ++ τ q) : x.flatMap σ = x.flatMap τ := by
  obtain ⟨u, v, e, hτ⟩ := WKnot.flatMap_pair_infix h σ
  rw [e, hτ τ hoff hn, append_assoc u (σ p), append_assoc u (τ p), hpq]

/-- Two rules of substitution that agree away from two pairs of consecutive letters of a word
without repetitions, and on each pair taken together, give the same word. -/
theorem flatMap_eq_of_two_pairs {α β : Type*} [DecidableEq α] {x : List α} {p q r s : α}
    (h1 : [p, q] <:+: x) (h2 : [r, s] <:+: x) (hn : x.Nodup) {σ τ : α → List β}
    (hoff : ∀ l, l ≠ p → l ≠ q → l ≠ r → l ≠ s → τ l = σ l)
    (hpq : σ p ++ σ q = τ p ++ τ q) (hrs : σ r ++ σ s = τ r ++ τ s)
    (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q) :
    x.flatMap σ = x.flatMap τ := by
  set ρ : α → List β := fun l => if l = p ∨ l = q then τ l else σ l with hρ
  have e1 : x.flatMap σ = x.flatMap ρ := by
    refine flatMap_eq_of_pair h1 hn (fun l _ hp hq => ?_) ?_
    · simp [hρ, hp, hq]
    · simp [hρ, hpq]
  have e2 : x.flatMap ρ = x.flatMap τ := by
    refine flatMap_eq_of_pair h2 hn (fun l _ hr hs => ?_) ?_
    · by_cases h : l = p ∨ l = q
      · simp [hρ, h]
      · rw [not_or] at h
        simp [hρ, h.1, h.2, hoff l h.1 h.2 hr hs]
    · simp [hρ, hrp, hrq, hsp, hsq, hrs]
  rw [e1, e2]

/-- Moving a letter of a word without repetitions next to the letter that follows it: below
it nothing changes, above it the two letters are exchanged. -/
theorem flatMap_move_of_pair {x : List (ℕ ⊕ ℕ)} {m m' : ℕ ⊕ ℕ} (h : [m, m'] <:+: x)
    (hn : x.Nodup) :
    x.flatMap (move m m' true) = x ∧ x.flatMap (move m m' false) = WKnot.swapLetters m m' x := by
  have hne : m ≠ m' := by
    obtain ⟨u, v, rfl⟩ := WKnot.pair_infix_iff.1 h
    exact (WKnot.nodup_pair hn).2.2.2.2
  have e1 : ∀ below, move m m' below m = [] := fun below => if_pos rfl
  have e2 : ∀ below, move m m' below m' = if below then [m, m'] else [m', m] := by
    intro below
    unfold move
    rw [if_neg (Ne.symm hne), if_pos rfl]
  have e3 : ∀ below l, l ≠ m → l ≠ m' → move m m' below l = [l] := by
    intro below l h1 h2
    unfold move
    rw [if_neg h1, if_neg h2]
  constructor
  · have key := flatMap_eq_of_pair h hn (σ := move m m' true) (τ := fun e => [e])
      (fun l _ h1 h2 => (e3 true l h1 h2).symm) (by rw [e1, e2]; rfl)
    rw [key, List.flatMap_singleton']
  · have key := flatMap_eq_of_pair h hn (σ := move m m' false)
      (τ := fun e => [Equiv.swap m m' e])
      (fun l _ h1 h2 => by rw [e3 false l h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2])
      (by rw [e1, e2, Equiv.swap_apply_left, Equiv.swap_apply_right]; rfl)
    rw [key]
    unfold WKnot.swapLetters
    rw [List.map_eq_flatMap]

/-- Moving a letter of a word without repetitions next to the letter that precedes it: above
it nothing changes, below it the two letters are exchanged. -/
theorem flatMap_move_of_pair_rev {x : List (ℕ ⊕ ℕ)} {m m' : ℕ ⊕ ℕ} (h : [m', m] <:+: x)
    (hn : x.Nodup) :
    x.flatMap (move m m' false) = x ∧ x.flatMap (move m m' true) = WKnot.swapLetters m' m x := by
  have hne : m' ≠ m := by
    obtain ⟨u, v, rfl⟩ := WKnot.pair_infix_iff.1 h
    exact (WKnot.nodup_pair hn).2.2.2.2
  have e1 : ∀ below, move m m' below m = [] := fun below => if_pos rfl
  have e2 : ∀ below, move m m' below m' = if below then [m, m'] else [m', m] := by
    intro below
    unfold move
    rw [if_neg hne, if_pos rfl]
  have e3 : ∀ below l, l ≠ m → l ≠ m' → move m m' below l = [l] := by
    intro below l h1 h2
    unfold move
    rw [if_neg h1, if_neg h2]
  constructor
  · have key := flatMap_eq_of_pair h hn (σ := move m m' false) (τ := fun e => [e])
      (fun l _ h1 h2 => (e3 false l h2 h1).symm) (by rw [e1, e2]; rfl)
    rw [key, List.flatMap_singleton']
  · have key := flatMap_eq_of_pair h hn (σ := move m m' true)
      (τ := fun e => [Equiv.swap m' m e])
      (fun l _ h1 h2 => by rw [e3 true l h2 h1, Equiv.swap_apply_of_ne_of_ne h1 h2])
      (by rw [e1, e2, Equiv.swap_apply_left, Equiv.swap_apply_right]; rfl)
    rw [key]
    unfold WKnot.swapLetters
    rw [List.map_eq_flatMap]

/-- Substituting in the kept letters of a word. -/
theorem flatMap_filter_eq {α β : Type*} (P : α → Bool) (σ : α → List β) (x : List α) :
    (x.filter P).flatMap σ = x.flatMap fun e => if P e then σ e else [] := by
  induction x with
  | nil => rfl
  | cons e x ih =>
    by_cases h : P e = true
    · rw [List.filter_cons_of_pos h, List.flatMap_cons, List.flatMap_cons, ih, if_pos h]
    · rw [List.filter_cons_of_neg h, List.flatMap_cons, ih, if_neg h, List.nil_append]

/-- Renaming the kept letters of a word. -/
theorem map_filter_eq {α β : Type*} (P : α → Bool) (g : α → β) (x : List α) :
    (x.filter P).map g = x.flatMap fun e => if P e then [g e] else [] := by
  rw [List.map_eq_flatMap, flatMap_filter_eq]

/-- In a word with a triangle `a`, `b`, `c`, removing the arrow `b` and moving the head of
`a` next to the head of `c` gives the word in which `a` is removed, up to the name of `b`. -/
theorem flatMap_move_deleteArrow {w : List (ℕ ⊕ ℕ)} (hw : w.Nodup) {a b c : ℕ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    (WKnot.deleteArrow b w).flatMap (move (Sum.inr a) (Sum.inr c) true) =
        (WKnot.deleteArrow a w).map
          (Sum.map (fun t => if t = b then a else t) fun t => if t = b then a else t) ∧
      (WKnot.deleteArrow b w).flatMap (move (Sum.inr a) (Sum.inr c) false) =
        (WKnot.swapLetters (Sum.inr b) (Sum.inr c) (WKnot.deleteArrow a w)).map
          (Sum.map (fun t => if t = b then a else t) fun t => if t = b then a else t) := by
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  unfold WKnot.deleteArrow WKnot.swapLetters
  rw [flatMap_filter_eq, flatMap_filter_eq, List.map_map, map_filter_eq, map_filter_eq]
  constructor
  · refine flatMap_eq_of_two_pairs h1 h3 hw ?_ ?_ ?_ (by simp) (by simp) (by simp) (by simp)
    · rintro (t | t) h1 h2 h3 h4
      · have ha : t ≠ a := fun e => h1 (by rw [e])
        have hb : t ≠ b := fun e => h2 (by rw [e])
        simp [move, WKnot.arrowOf, ha, hb]
      · have hb : t ≠ b := fun e => h3 (by rw [e])
        have hc : t ≠ c := fun e => h4 (by rw [e])
        by_cases ha : t = a
        · simp [move, WKnot.arrowOf, ha, hab]
        · simp [move, WKnot.arrowOf, ha, hb, hc]
    · simp [move, WKnot.arrowOf, hab, hba]
    · simp [move, WKnot.arrowOf, hba, hcb, hca]
  · refine flatMap_eq_of_two_pairs h1 h3 hw ?_ ?_ ?_ (by simp) (by simp) (by simp) (by simp)
    · rintro (t | t) h1 h2 h3 h4
      · have ha : t ≠ a := fun e => h1 (by rw [e])
        have hb : t ≠ b := fun e => h2 (by rw [e])
        have e : Equiv.swap (Sum.inr b : ℕ ⊕ ℕ) (Sum.inr c) (Sum.inl t) = Sum.inl t :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
        simp [move, WKnot.arrowOf, ha, hb, e]
      · have hb : t ≠ b := fun e => h3 (by rw [e])
        have hc : t ≠ c := fun e => h4 (by rw [e])
        have e : Equiv.swap (Sum.inr b : ℕ ⊕ ℕ) (Sum.inr c) (Sum.inr t) = Sum.inr t :=
          Equiv.swap_apply_of_ne_of_ne (by simpa using hb) (by simpa using hc)
        by_cases ha : t = a
        · simp [move, WKnot.arrowOf, ha, hab]
        · simp [move, WKnot.arrowOf, ha, hb, hc, e]
    · have e2 : Equiv.swap (Sum.inr b : ℕ ⊕ ℕ) (Sum.inr c) (Sum.inl b) = Sum.inl b :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      simp [move, WKnot.arrowOf, hab, hba, e2]
    · simp [move, WKnot.arrowOf, hba, hcb, hca]

end ArrowWord

namespace ArrowAlgebra

open StrandDiagram

/-- The class in the algebra of arrow diagrams on one strand of the diagram whose word is a
given word, its arrows being renumbered in the order of their tails. -/
noncomputable def wordClass (w : List (ℕ ⊕ ℕ)) : ArrowAlgebra ℚ 1 :=
  ArrowAlgebra.of ℚ (StrandDiagram.ofWord fun _ => WKnot.renumber w)

/-- The renumbering of a valid word is the word of a diagram on one strand. -/
theorem isValid_renumber {w : List (ℕ ⊕ ℕ)} (h : WKnot.Valid w) :
    ArrowWord.IsValid (fun _ : Fin 1 => WKnot.renumber w) :=
  isValid_of_isArrowWord (WKnot.isArrowWord_renumber_iff.2 h)

/-- The class of a word does not depend on the names of its arrows. -/
theorem wordClass_map (f : ℕ → ℕ) (w : List (ℕ ⊕ ℕ)) (hf : Set.InjOn f (WKnot.arrows w)) :
    wordClass (w.map (Sum.map f f)) = wordClass w := by
  unfold wordClass
  rw [WKnot.renumber_map f w hf]

/-- A relation vanishes in the algebra of arrow diagrams. -/
theorem mk_eq_zero_of_mem {x : MonoidAlgebra ℚ (StrandDiagram 1)}
    (h : x ∈ arrowRelations ℚ 1) : ArrowAlgebra.mk ℚ 1 x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.subset_span h)

/-- The class of a diagram on one strand is the class of its word. -/
theorem of_eq_wordClass (D : StrandDiagram 1) : ArrowAlgebra.of ℚ D = wordClass (D.1 0) := by
  unfold wordClass
  have hval := ofWord_val (isValid_renumber (valid_word D))
  have hren : (StrandDiagram.ofWord fun _ : Fin 1 => WKnot.renumber (D.1 0)).1 =
      ArrowWord.rename (fun a => (WKnot.tails (D.1 0)).idxOf a) D.1 := by
    rw [hval]
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have h0 := mk_eq_zero_of_mem (x := MonoidAlgebra.single D 1 -
      MonoidAlgebra.single (StrandDiagram.ofWord fun _ : Fin 1 => WKnot.renumber (D.1 0)) 1)
    (Or.inl (Or.inl ⟨D, _, _, hren, rfl⟩))
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- The letters of the renumbering of a word. -/
theorem renumber_eq_map_letter (w : List (ℕ ⊕ ℕ)) :
    WKnot.renumber w = w.map (Sum.map (fun a => (WKnot.tails w).idxOf a)
      fun a => (WKnot.tails w).idxOf a) :=
  rfl

/-- The class of the word obtained from a valid word by moving a letter next to another one
is the class of the diagram of the word in which the corresponding end is moved. -/
theorem wordClass_flatMap_move {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {m m' : ℕ ⊕ ℕ}
    (hm : m ∈ w) (hm' : m' ∈ w) (hne : m ≠ m') (below : Bool) :
    wordClass (w.flatMap (ArrowWord.move m m' below)) =
      ArrowAlgebra.of ℚ ((StrandDiagram.ofWord fun _ : Fin 1 => WKnot.renumber w).reattach
        (Sum.map (fun a => (WKnot.tails w).idxOf a) (fun a => (WKnot.tails w).idxOf a) m)
        (Sum.map (fun a => (WKnot.tails w).idxOf a) (fun a => (WKnot.tails w).idxOf a) m')
        below) := by
  set s : ℕ → ℕ := fun a => (WKnot.tails w).idxOf a with hs
  set E : StrandDiagram 1 := StrandDiagram.ofWord fun _ : Fin 1 => WKnot.renumber w with hE
  have hval : E.1 = fun _ : Fin 1 => WKnot.renumber w := ofWord_val (isValid_renumber hw)
  have hinj : Set.InjOn (Sum.map s s) {x | x ∈ w} := fun x hx y hy h =>
    WKnot.map_letter_injOn (WKnot.renumber_injOn hw) hx hy h
  have hends : ArrowWord.ends E.1 = w.map (Sum.map s s) := by
    rw [ArrowWord.ends_fin_one, hval]
    rfl
  have hmE : Sum.map s s m ∈ ArrowWord.ends E.1 := by
    rw [hends]
    exact List.mem_map_of_mem hm
  have hmE' : Sum.map s s m' ∈ ArrowWord.ends E.1 := by
    rw [hends]
    exact List.mem_map_of_mem hm'
  have hneE : Sum.map s s m ≠ Sum.map s s m' := fun h => hne (hinj hm hm' h)
  have hre := congrFun (reattach_val E hmE hmE' hneE below) 0
  rw [hval] at hre
  have hre' : (E.reattach (Sum.map s s m) (Sum.map s s m') below).1 0 =
      (w.flatMap (ArrowWord.move m m' below)).map (Sum.map s s) := by
    rw [hre]
    exact ArrowWord.map_flatMap_move hinj hm hm' below
  rw [of_eq_wordClass, hre']
  refine (wordClass_map s _ ?_).symm
  intro x hx y hy hxy
  have hsub : WKnot.arrows (w.flatMap (ArrowWord.move m m' below)) ⊆ WKnot.arrows w := by
    have hp := ArrowWord.flatMap_move_perm hw.nodup hm hm' hne below
    rw [WKnot.arrows_perm hp]
  exact WKnot.renumber_injOn hw (hsub hx) (hsub hy) hxy

/-- The class of a formal sum of diagrams. -/
theorem mk_formalSum_eq (ts : List (ℤ × StrandDiagram 1)) :
    ArrowAlgebra.mk ℚ 1 (formalSum ℚ ts) =
      (ts.map fun t => (t.1 : ℚ) • ArrowAlgebra.of ℚ t.2).sum := by
  unfold formalSum ArrowAlgebra.of
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

/-- The number of a tail of a valid word is below the degree of the diagram of the word. -/
theorem idxOf_mem_range {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a : ℕ}
    (ha : a ∈ WKnot.tails w) :
    (WKnot.tails w).idxOf a ∈
      Finset.range (StrandDiagram.ofWord fun _ : Fin 1 => WKnot.renumber w).degree := by
  rw [Finset.mem_range]
  refine lt_degree_of_mem_arrows _ (Or.inl ?_)
  rw [ofWord_val (isValid_renumber hw), renumber_eq_map_letter]
  exact List.mem_map.2 ⟨Sum.inl a, WKnot.mem_tails.1 ha, rfl⟩

/-- TC for words: the tail of an arrow may be placed on either side of the tail of another
arrow. -/
theorem wordClass_move_tails {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a b : ℕ}
    (ha : a ∈ WKnot.tails w) (hb : b ∈ WKnot.tails w) (hab : a ≠ b) :
    wordClass (w.flatMap (ArrowWord.move (Sum.inl a) (Sum.inl b) true)) =
      wordClass (w.flatMap (ArrowWord.move (Sum.inl a) (Sum.inl b) false)) := by
  have ha' := WKnot.mem_tails.1 ha
  have hb' := WKnot.mem_tails.1 hb
  have hne : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inl b := by simpa using hab
  have hs : (WKnot.tails w).idxOf a ≠ (WKnot.tails w).idxOf b := fun h =>
    hab (WKnot.renumber_injOn hw (Or.inl ha') (Or.inl hb') h)
  rw [wordClass_flatMap_move hw ha' hb' hne, wordClass_flatMap_move hw ha' hb' hne]
  have h0 := mk_eq_zero_of_mem (Or.inl (Or.inr ⟨_, _, _, idxOf_mem_range hw ha,
    idxOf_mem_range hw hb, hs, Or.inl rfl⟩))
  rw [mk_formalSum_eq] at h0
  simp only [tcTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_smul, Int.cast_neg, neg_smul, add_zero] at h0
  exact add_neg_eq_zero.1 h0

/-- RI for words: the head of an arrow may be placed on either side of its own tail. -/
theorem wordClass_move_kink {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a : ℕ}
    (ha : a ∈ WKnot.tails w) :
    wordClass (w.flatMap (ArrowWord.move (Sum.inr a) (Sum.inl a) true)) =
      wordClass (w.flatMap (ArrowWord.move (Sum.inr a) (Sum.inl a) false)) := by
  have ha' := WKnot.mem_tails.1 ha
  have har := hw.inr_mem_iff.2 ha'
  have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl a := by simp
  rw [wordClass_flatMap_move hw har ha' hne, wordClass_flatMap_move hw har ha' hne]
  have h0 := mk_eq_zero_of_mem (Or.inr ⟨_, _, idxOf_mem_range hw ha, rfl⟩)
  rw [mk_formalSum_eq] at h0
  simp only [riTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_smul, Int.cast_neg, neg_smul, add_zero] at h0
  exact add_neg_eq_zero.1 h0

/-- 4T for words: the four places of the head of an arrow next to the tail and next to the
head of another arrow. -/
theorem wordClass_move_fourT {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a b : ℕ}
    (ha : a ∈ WKnot.tails w) (hb : b ∈ WKnot.tails w) (hab : a ≠ b) :
    wordClass (w.flatMap (ArrowWord.move (Sum.inr a) (Sum.inl b) true)) +
        wordClass (w.flatMap (ArrowWord.move (Sum.inr a) (Sum.inr b) true)) =
      wordClass (w.flatMap (ArrowWord.move (Sum.inr a) (Sum.inl b) false)) +
        wordClass (w.flatMap (ArrowWord.move (Sum.inr a) (Sum.inr b) false)) := by
  have ha' := WKnot.mem_tails.1 ha
  have hb' := WKnot.mem_tails.1 hb
  have har := hw.inr_mem_iff.2 ha'
  have hbr := hw.inr_mem_iff.2 hb'
  have hne1 : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := by simp
  have hne2 : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := by simpa using hab
  have hs : (WKnot.tails w).idxOf a ≠ (WKnot.tails w).idxOf b := fun h =>
    hab (WKnot.renumber_injOn hw (Or.inl ha') (Or.inl hb') h)
  rw [wordClass_flatMap_move hw har hb' hne1, wordClass_flatMap_move hw har hb' hne1,
    wordClass_flatMap_move hw har hbr hne2, wordClass_flatMap_move hw har hbr hne2]
  have h0 := mk_eq_zero_of_mem (Or.inl (Or.inr ⟨_, _, _, idxOf_mem_range hw ha,
    idxOf_mem_range hw hb, hs, Or.inr rfl⟩))
  rw [mk_formalSum_eq] at h0
  simp only [fourTTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_smul, Int.cast_neg, neg_smul, add_zero] at h0
  rw [← sub_eq_zero, ← h0]
  simp only [Sum.map_inl, Sum.map_inr]
  abel

/-- TC for words: two consecutive tails may be exchanged. -/
theorem wordClass_swap_tails {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a b : ℕ}
    (h : [Sum.inl a, Sum.inl b] <:+: w) :
    wordClass (WKnot.swapLetters (Sum.inl a) (Sum.inl b) w) = wordClass w := by
  have ha : a ∈ WKnot.tails w := WKnot.mem_tails.2 (h.subset (by simp))
  have hb : b ∈ WKnot.tails w := WKnot.mem_tails.2 (h.subset (by simp))
  have hab : a ≠ b := by
    obtain ⟨u, v, rfl⟩ := WKnot.pair_infix_iff.1 h
    exact fun e => (WKnot.nodup_pair hw.nodup).2.2.2.2 (congrArg Sum.inl e)
  have key := wordClass_move_tails hw ha hb hab
  obtain ⟨e1, e2⟩ := ArrowWord.flatMap_move_of_pair h hw.nodup
  rw [e1, e2] at key
  exact key.symm

/-- RI for words: an arrow whose head follows its tail immediately may be reversed. -/
theorem wordClass_swap_kink {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a : ℕ}
    (h : [Sum.inl a, Sum.inr a] <:+: w) :
    wordClass (WKnot.swapLetters (Sum.inl a) (Sum.inr a) w) = wordClass w := by
  have ha : a ∈ WKnot.tails w := WKnot.mem_tails.2 (h.subset (by simp))
  have key := wordClass_move_kink hw ha
  obtain ⟨e1, e2⟩ := ArrowWord.flatMap_move_of_pair_rev (m := Sum.inr a) (m' := Sum.inl a) h
    hw.nodup
  rw [e1, e2] at key
  exact key

/-- The removed arrow is not an arrow of the remaining word. -/
theorem not_mem_arrows_deleteArrow (a : ℕ) (w : List (ℕ ⊕ ℕ)) :
    a ∉ WKnot.arrows (WKnot.deleteArrow a w) := by
  rintro (h | h)
  · simpa [WKnot.arrowOf] using (List.mem_filter.1 h).2
  · simpa [WKnot.arrowOf] using (List.mem_filter.1 h).2

/-- Giving the name of a removed arrow to another arrow is one to one on the remaining
arrows. -/
theorem injOn_rename_deleteArrow (a b : ℕ) {s : Set ℕ} (hs : a ∉ s) :
    Set.InjOn (fun t => if t = b then a else t) s := by
  intro x hx y hy hxy
  have hxa : x ≠ a := fun e => hs (e ▸ hx)
  have hya : y ≠ a := fun e => hs (e ▸ hy)
  by_cases h1 : x = b <;> by_cases h2 : y = b
  · rw [h1, h2]
  · simp only [h1, h2, if_true, if_false] at hxy
    exact absurd hxy.symm hya
  · simp only [h1, h2, if_true, if_false] at hxy
    exact absurd hxy hxa
  · simpa only [h1, h2, if_false] using hxy

/-- 6T for words: for a triangle `a`, `b`, `c` of a valid word, the classes of the three words
with one of the arrows removed add up to the same as after the exchange of letters of a third
Reidemeister move. The terms without `c` differ by TC; those without `b` and without `a`
together differ by 4T. -/
theorem wordClass_sixTerm {w : List (ℕ ⊕ ℕ)} (hw : WKnot.Valid w) {a b c : ℕ} (hac : a ≠ c)
    (h1 : [Sum.inl a, Sum.inl b] <:+: w) (h2 : [Sum.inr a, Sum.inl c] <:+: w)
    (h3 : [Sum.inr b, Sum.inr c] <:+: w) :
    wordClass (WKnot.deleteArrow c w) + wordClass (WKnot.deleteArrow b w) +
        wordClass (WKnot.deleteArrow a w) =
      wordClass (WKnot.deleteArrow c (WKnot.triangleSwap a b c w)) +
        wordClass (WKnot.deleteArrow b (WKnot.triangleSwap a b c w)) +
          wordClass (WKnot.deleteArrow a (WKnot.triangleSwap a b c w)) := by
  have hn := hw.nodup
  have hab : a ≠ b := by
    obtain ⟨u, v, e⟩ := WKnot.pair_infix_iff.1 h1
    exact fun e' => (WKnot.nodup_pair (e ▸ hn)).2.2.2.2 (congrArg Sum.inl e')
  have hbc : b ≠ c := by
    obtain ⟨u, v, e⟩ := WKnot.pair_infix_iff.1 h3
    exact fun e' => (WKnot.nodup_pair (e ▸ hn)).2.2.2.2 (congrArg Sum.inr e')
  rw [WKnot.deleteArrow_triangleSwap_third hn hab hac hbc h2 h3,
    WKnot.deleteArrow_triangleSwap_second hn hab hac hbc h1 h3,
    WKnot.deleteArrow_triangleSwap_first hn hab hac hbc h1 h2]
  have i1 : [Sum.inl a, Sum.inl b] <:+: WKnot.deleteArrow c w :=
    WKnot.infix_filter (p := fun t => decide (t ≠ c)) h1 (by simp [hac]) (by simp [hbc])
  have i2 : [Sum.inr a, Sum.inl c] <:+: WKnot.deleteArrow b w :=
    WKnot.infix_filter (p := fun t => decide (t ≠ b)) h2 (by simp [hab]) (by simp [hbc.symm])
  have i3 : [Sum.inr b, Sum.inr c] <:+: WKnot.deleteArrow a w :=
    WKnot.infix_filter (p := fun t => decide (t ≠ a)) h3 (by simp [hab.symm]) (by simp [hac.symm])
  have t1 := wordClass_swap_tails (hw.deleteArrow c) i1
  have hx := hw.deleteArrow b
  have hax : a ∈ WKnot.tails (WKnot.deleteArrow b w) :=
    WKnot.mem_tails.2 (hx.inr_mem_iff.1 (i2.subset (by simp)))
  have hcx : c ∈ WKnot.tails (WKnot.deleteArrow b w) := WKnot.mem_tails.2 (i2.subset (by simp))
  have key := wordClass_move_fourT hx hax hcx hac
  obtain ⟨e1, e2⟩ := ArrowWord.flatMap_move_of_pair i2 hx.nodup
  obtain ⟨e3, e4⟩ := ArrowWord.flatMap_move_deleteArrow hn hab hac hbc h1 h3
  have hp : WKnot.swapLetters (Sum.inr b) (Sum.inr c) (WKnot.deleteArrow a w) ~
      WKnot.deleteArrow a w :=
    WKnot.swapLetters_perm (i3.subset (by simp)) (i3.subset (by simp)) (hw.deleteArrow a).nodup
  rw [e1, e2, e3, e4,
    wordClass_map _ _ (injOn_rename_deleteArrow a b (not_mem_arrows_deleteArrow a w)),
    wordClass_map _ _ (injOn_rename_deleteArrow a b
      (WKnot.arrows_perm hp ▸ not_mem_arrows_deleteArrow a w))] at key
  rw [t1, add_assoc, add_assoc, key]

/-- The linear map on formal combinations of arrow diagrams on a long line that sends a
diagram to the class of its word in the algebra of arrow diagrams on one strand. -/
noncomputable def wordLin : (WKnot.ArrowDiagram →₀ ℚ) →ₗ[ℚ] ArrowAlgebra ℚ 1 :=
  Finsupp.lift (ArrowAlgebra ℚ 1) ℚ WKnot.ArrowDiagram fun D => wordClass D.word

theorem wordLin_single (D : WKnot.ArrowDiagram) (c : ℚ) :
    wordLin (Finsupp.single D c) = c • wordClass D.word := by
  unfold wordLin
  rw [Finsupp.lift_apply]
  exact Finsupp.sum_single_index (zero_smul _ _)

/-- The class of the word of the arrow diagram of a valid word is the class of the word. -/
theorem wordClass_ofWord {w : List (ℕ ⊕ ℕ)} (h : WKnot.Valid w) :
    wordClass (WKnot.ArrowDiagram.ofWord w).word = wordClass w := by
  unfold wordClass
  rw [WKnot.ArrowDiagram.renumber_word, WKnot.ArrowDiagram.word_ofWord h]

/-- The map `wordLin` vanishes on the TC, RI and 6T relations. -/
theorem wordLin_rel {r : WKnot.ArrowDiagram →₀ ℚ} (hr : r ∈ WKnot.arrowRelations) :
    wordLin r = 0 := by
  rcases hr with ⟨D, D', h | h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · obtain ⟨a, ha, b, hb, hinf, rfl⟩ := h
    rw [map_sub, wordLin_single, wordLin_single, one_smul, one_smul, sub_eq_zero,
      wordClass_ofWord (D.valid_word.swapLetters (WKnot.mem_tails.1 ha) (WKnot.mem_tails.1 hb)),
      wordClass_swap_tails D.valid_word hinf]
  · obtain ⟨a, ha, hinf, rfl⟩ := h
    rw [map_sub, wordLin_single, wordLin_single, one_smul, one_smul, sub_eq_zero,
      wordClass_ofWord (D.valid_word.swapLetters (WKnot.mem_tails.1 ha)
        (D.valid_word.inr_mem_iff.2 (WKnot.mem_tails.1 ha))),
      wordClass_swap_kink D.valid_word hinf]
  · obtain ⟨hac, h1, h2, h3⟩ := h
    have hw := D.valid_word
    have ha : a ∈ WKnot.tails D.word := WKnot.mem_tails.2 (h1.subset (by simp))
    have hb : b ∈ WKnot.tails D.word := WKnot.mem_tails.2 (h1.subset (by simp))
    have hc : c ∈ WKnot.tails D.word := WKnot.mem_tails.2 (h2.subset (by simp))
    have hw' := hw.triangleSwap ha hb hc
    have key := wordClass_sixTerm hw hac h1 h2 h3
    simp only [WKnot.sixTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add,
      wordLin_single, Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero,
      wordClass_ofWord (hw.deleteArrow a), wordClass_ofWord (hw.deleteArrow b),
      wordClass_ofWord (hw.deleteArrow c), wordClass_ofWord (hw'.deleteArrow a),
      wordClass_ofWord (hw'.deleteArrow b), wordClass_ofWord (hw'.deleteArrow c)]
    rw [← sub_eq_zero] at key
    rw [← key]
    abel

/-- The inverse comparison: the linear map from the space of arrow diagrams on a long line
to the algebra of arrow diagrams on one strand that sends the class of a diagram to the class
of the diagram on the strand with the same word. -/
noncomputable def fromKnot : WKnot.ArrowSpace →ₗ[ℚ] ArrowAlgebra ℚ 1 :=
  (Submodule.span ℚ WKnot.arrowRelations).liftQ wordLin
    (Submodule.span_le.2 fun _ hr => wordLin_rel hr)

theorem fromKnot_of (D : WKnot.ArrowDiagram) :
    fromKnot (WKnot.ArrowSpace.of D) =
      ArrowAlgebra.of ℚ (StrandDiagram.ofWord fun _ => D.word) := by
  have h : fromKnot (WKnot.ArrowSpace.of D) = wordClass D.word :=
    (wordLin_single D 1).trans (one_smul _ _)
  rw [h]
  unfold wordClass
  rw [WKnot.ArrowDiagram.renumber_word]

/-- The two comparison maps are inverse to each other on the long line. -/
theorem toKnot_fromKnot (x : WKnot.ArrowSpace) : toKnot (fromKnot x) = x := by
  induction x using WKnot.ArrowSpace.induction_on with
  | of D =>
    rw [fromKnot_of, toKnot_of, ofWord_val (isValid_of_isArrowWord D.isArrowWord),
      WKnot.ArrowDiagram.ofWord_word]
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

/-- The two comparison maps are inverse to each other on the strand. -/
theorem fromKnot_toKnot (x : ArrowAlgebra ℚ 1) : fromKnot (toKnot x) = x := by
  have key : ∀ f : MonoidAlgebra ℚ (StrandDiagram 1),
      fromKnot (toKnot (ArrowAlgebra.mk ℚ 1 f)) = ArrowAlgebra.mk ℚ 1 f := by
    intro f
    induction f using MonoidAlgebra.induction_on with
    | of D =>
      change fromKnot (toKnot (ArrowAlgebra.of ℚ D)) = ArrowAlgebra.of ℚ D
      have h : fromKnot (WKnot.ArrowSpace.of (WKnot.ArrowDiagram.ofWord (D.1 0))) =
          wordClass (WKnot.ArrowDiagram.ofWord (D.1 0)).word :=
        (wordLin_single _ 1).trans (one_smul _ _)
      rw [toKnot_of, h, wordClass_ofWord (valid_word D), of_eq_wordClass]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | smul c f hf => rw [map_smul, map_smul, map_smul, hf]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ
    (TwoSidedIdeal.span (arrowRelations ℚ 1)).asIdeal x
  exact key f

/-- The comparison between arrow diagrams on one strand and arrow diagrams on a long line, as
a linear equivalence. -/
noncomputable def knotEquiv : ArrowAlgebra ℚ 1 ≃ₗ[ℚ] WKnot.ArrowSpace :=
  LinearEquiv.ofLinearMap toKnot.toLinearMap fromKnot (LinearMap.ext toKnot_fromKnot)
    (LinearMap.ext fromKnot_toKnot)

/-- The inverse comparison respects the degrees. -/
theorem fromKnot_mem_degreePart {d : ℕ} {x : WKnot.ArrowSpace}
    (hx : x ∈ WKnot.ArrowSpace.degreePart d) : fromKnot x ∈ ArrowAlgebra.degreePart ℚ 1 d := by
  have h : WKnot.ArrowSpace.degreePart d ≤ (ArrowAlgebra.degreePart ℚ 1 d).comap fromKnot := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    change fromKnot (WKnot.ArrowSpace.of D) ∈ ArrowAlgebra.degreePart ℚ 1 d
    rw [fromKnot_of]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [← length_tails_word, ofWord_val (isValid_of_isArrowWord D.isArrowWord)]
    exact hD
  exact h hx

/-- The algebra `𝒜ˢʷ(↑₁)` of arrow diagrams on one strand (relations TC, 4T, RI) and the space
`𝒜ˢʷ(↑)` of arrow diagrams on a long line (relations TC, 6T, RI) are the same: there is a
linear bijection that sends the class of a diagram on the strand to the class of the arrow
diagram of its word, whose inverse sends the class of an arrow diagram to the class of the
diagram on the strand with the same word, and that respects products and degrees. -/
theorem exists_linearEquiv_arrowSpace :
    ∃ φ : ArrowAlgebra ℚ 1 ≃ₗ[ℚ] WKnot.ArrowSpace,
      (∀ D : StrandDiagram 1, φ (ArrowAlgebra.of ℚ D) =
        WKnot.ArrowSpace.of (WKnot.ArrowDiagram.ofWord (D.1 0))) ∧
      (∀ D : WKnot.ArrowDiagram, φ.symm (WKnot.ArrowSpace.of D) =
        ArrowAlgebra.of ℚ (StrandDiagram.ofWord fun _ => D.word)) ∧
      (∀ x y, φ (x * y) = WKnot.ArrowSpace.mul (φ x) (φ y)) ∧
      ∀ d x, x ∈ ArrowAlgebra.degreePart ℚ 1 d ↔ φ x ∈ WKnot.ArrowSpace.degreePart d := by
  refine ⟨knotEquiv, toKnot_of, fromKnot_of, fun x y => map_mul toKnot x y, fun d x =>
    ⟨fun hx => toKnot_mem_degreePart hx, fun hx => ?_⟩⟩
  have h := fromKnot_mem_degreePart hx
  rwa [show fromKnot (knotEquiv x) = x from fromKnot_toKnot x] at h

/-- The algebra of arrow diagrams on one strand is commutative, as the space of arrow diagrams
on a long line is. -/
theorem mul_comm_one (x y : ArrowAlgebra ℚ 1) : x * y = y * x := by
  apply Function.LeftInverse.injective fromKnot_toKnot
  rw [map_mul, map_mul, WKnot.ArrowSpace.mul_comm']

end ArrowAlgebra

end WFoamB
