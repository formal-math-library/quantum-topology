/-
Blocks of intervals on which a disc operates inside a path.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Agree
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.DiscSystem

/-!
# Discs on the blocks of a path

A disc that operates on a block of intervals of a path leaves a shorter path. The operations on two
disjoint blocks commute by the Koszul rule, and the operation on a block inside a block is an
operation on a block of the whole path.

## Main definitions

* `StatementNotions.OpenModuli.Universal.blockMap`: the disc of a block applied inside a path.

## Main results

* `StatementNotions.OpenModuli.Universal.blockMap_exchange`: two disjoint blocks.
* `StatementNotions.OpenModuli.Universal.blockMap_nest`: a block inside a block.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

section Lists

variable {Λ : Type*}

theorem length_outer_eq (P : List Λ) {r s : ℕ} (h : r + s < P.length) (hs : 1 ≤ s) :
    (outer P r s).length = P.length + 1 - s := by
  rw [outer, List.length_append, List.length_take, List.length_drop]
  omega

theorem length_block_eq (P : List Λ) {r s : ℕ} (h : r + s < P.length) :
    (block P r s).length = s + 1 := by
  rw [block, List.length_take, List.length_drop]
  omega

theorem getElem_outer (P : List Λ) {r s i : ℕ} (h : r + s < P.length) (hs : 1 ≤ s)
    (hi : i < (outer P r s).length) :
    (outer P r s)[i] = P[if i ≤ r then i else i + s - 1]'(by
      rw [length_outer_eq P h hs] at hi
      split_ifs <;> omega) := by
  simp only [outer, List.getElem_append, List.length_take, List.getElem_take, List.getElem_drop]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem getElem_block (P : List Λ) {r s i : ℕ} (hi : i < (block P r s).length) :
    (block P r s)[i] = P[r + i]'(by
      rw [block, List.length_take, List.length_drop] at hi
      omega) := by
  simp only [block, List.getElem_take, List.getElem_drop]

theorem take_outer (P : List Λ) {r s k : ℕ} (hk : k ≤ r + 1) (h : r + s < P.length) (hs : 1 ≤ s) :
    (outer P r s).take k = P.take k := by
  rw [outer, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    min_eq_left hk]

theorem drop_outer (P : List Λ) {r s k q : ℕ} (hk : r < k) (hq : k + s = q + 1)
    (h : r + s < P.length) (hs : 1 ≤ s) : (outer P r s).drop k = P.drop q := by
  have e : (P.take (r + 1)).length = r + 1 := by rw [List.length_take]; omega
  rw [outer, List.drop_append, e, List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.drop_drop]
  congr 1
  omega

theorem block_take (P : List Λ) {r s k : ℕ} (h : r + s < k) :
    block (P.take k) r s = block P r s := by
  rw [block, block, List.drop_take, List.take_take, min_eq_left (by omega)]

theorem block_drop (P : List Λ) (r s k : ℕ) : block (P.drop k) r s = block P (k + r) s := by
  rw [block, block, List.drop_drop]

theorem outer_take (P : List Λ) {r s k q : ℕ} (h : r + s < k) (hk : k ≤ P.length)
    (hq : q + s = k + 1) (hs : 1 ≤ s) : outer (P.take k) r s = (outer P r s).take q := by
  have e : (P.take (r + 1)).length = r + 1 := by rw [List.length_take]; omega
  rw [outer, outer, List.take_append, e, List.take_take, List.take_take, min_eq_left (by omega),
    min_eq_right (by omega), List.drop_take]
  congr 2
  omega

theorem outer_drop (P : List Λ) {r s k : ℕ} (h : k + r + s < P.length) :
    outer (P.drop k) r s = (outer P (k + r) s).drop k := by
  rw [outer, outer, List.drop_append_of_le_length (by rw [List.length_take]; omega), List.drop_drop,
    List.drop_take]
  congr 2 <;> omega

theorem block_outer_left (P : List Λ) {q s r s' : ℕ} (h : r + s ≤ q) (h' : q + s' < P.length)
    (hs : 1 ≤ s') : block (outer P q s') r s = block P r s := by
  rw [← block_take (outer P q s') (k := q + 1) (by omega), take_outer P le_rfl h' hs,
    block_take P (by omega)]

theorem block_outer_right (P : List Λ) {r s r' s' q : ℕ} (hr : r < r') (hq : r' + s = q + 1)
    (h : r + s < P.length) (hs : 1 ≤ s) : block (outer P r s) r' s' = block P q s' := by
  rw [block, drop_outer P hr hq h hs, block]

theorem outer_outer (P : List Λ) {r s r' s' q : ℕ} (h : r + s < P.length) (hs : 2 ≤ s)
    (hr : r < r') (hq : r' + s = q + 1) (h' : r' + s' < (outer P r s).length) (hs' : 2 ≤ s') :
    outer (outer P r s) r' s' = outer (outer P q s') r s := by
  have e := length_outer_eq P h (by omega)
  have e' := length_outer_eq P (r := q) (s := s') (by omega) (by omega)
  have e₁ := length_outer_eq (outer P r s) h' (by omega)
  have e₂ := length_outer_eq (outer P q s') (r := r) (s := s) (by omega) (by omega)
  refine List.ext_getElem (by omega) fun i hi hi' => ?_
  rw [getElem_outer (outer P r s) h' (by omega), getElem_outer P h (by omega),
    getElem_outer (outer P q s') (by omega) (by omega), getElem_outer P (by omega) (by omega)]
  congr 1
  split_ifs <;> omega

theorem outer_nest (P : List Λ) {r s k l t : ℕ} (h : r + s < P.length) (hs : 2 ≤ s)
    (hk : k + l < s + 1) (hl : 2 ≤ l) (ht : t + l = s + 1) (ht' : 2 ≤ t) :
    outer (outer P (r + k) l) r t = outer P r s := by
  have e := length_outer_eq P (r := r + k) (s := l) (by omega) (by omega)
  have e' := length_outer_eq (outer P (r + k) l) (r := r) (s := t) (by omega) (by omega)
  have e₁ := length_outer_eq P h (by omega)
  refine List.ext_getElem (by omega) fun i hi hi' => ?_
  rw [getElem_outer (outer P (r + k) l) (by omega) (by omega),
    getElem_outer P (r := r + k) (by omega) (by omega), getElem_outer P h (by omega)]
  congr 1
  split_ifs <;> omega

theorem arcs_eq_block_of {P A B C : List Λ} {r s : ℕ} (h : r + s < P.length)
    (hA : P.take (r + 1) = A) (hB : block P r s = B) (hC : P.drop (r + s) = C) :
    arcs P = (arcs A ++ arcs B) ++ arcs C := by
  subst hA hB hC
  exact arcs_eq_block P r s h

theorem arcs_outer_of {P A B C Q : List Λ} {r s : ℕ} (h : r + s < P.length)
    (hA : P.take (r + 1) = A) (hB : block P r s = B) (hC : P.drop (r + s) = C)
    (hQ : outer P r s = Q) (hB' : B ≠ []) :
    arcs Q = (arcs A ++ [span B hB']) ++ arcs C := by
  subst hA hB hC hQ
  exact (arcs_outer P r s h).symm

theorem arcs_eq_nil {P : List Λ} (hP : P.length ≤ 1) : arcs P = [] := by
  obtain _ | ⟨a, _ | ⟨c, P⟩⟩ := P
  · rfl
  · rfl
  · simp at hP

end Lists

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  (disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target)

theorem agree_mult {P Q : List L} (h : P = Q) (hP : 3 ≤ P.length) (hQ : 3 ≤ Q.length) :
    Agree (disc (.mult P hP)) (disc (.mult Q hQ)) := by
  subst h
  exact Agree.refl _

/-- The disc of the block of `s` intervals at position `r`, applied inside a path. -/
def blockMap (P : List L) (r s : ℕ) (h : r + s < P.length) (hs : 2 ≤ s) :
    (sequence (arcs P) : ChainCategory S K d) ⟶ sequence (arcs (outer P r s)) :=
  same (arcs_eq_block P r s h) ≫
    between (arcs (P.take (r + 1))) (disc (.mult (block P r s) (length_block P r s h hs)))
      (arcs (P.drop (r + s))) ≫ same (arcs_outer P r s h)

theorem agree_blockMap (P : List L) (r s : ℕ) (h : r + s < P.length) (hs : 2 ≤ s) :
    Agree (blockMap disc P r s h hs)
      (between (arcs (P.take (r + 1))) (disc (.mult (block P r s) (length_block P r s h hs)))
        (arcs (P.drop (r + s)))) :=
  (agree_same_comp _ _).trans (agree_comp_same _ _)

theorem relationTerm_eq (P : List L) (hP : 3 ≤ P.length) (r s : ℕ) (h : r + s < P.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) : relationTerm disc P hP r s h hs hs' =
      blockMap disc P r s h hs ≫ disc (.mult (outer P r s) (length_outer P r s h hs')) ≫
        same (span_outer P r s h _ _) :=
  ((Category.assoc _ _ _).trans (congrArg (same (arcs_eq_block P r s h) ≫ ·)
    (Category.assoc _ _ _))).symm

variable {disc} (hdisc : ∀ g, disc g ∈ homDeg _ _ (g.deg d))

include hdisc in
/-- Two disjoint blocks. -/
theorem blockMap_exchange (P : List L) {r s r' s' q : ℕ} (h : r + s < P.length) (hs : 2 ≤ s)
    (hr : r < r') (hq : r' + s = q + 1) (h' : r' + s' < (outer P r s).length) (hs' : 2 ≤ s')
    (h₁ : q + s' < P.length) (h₂ : r + s < (outer P q s').length) :
    Agree (blockMap disc P r s h hs ≫ blockMap disc (outer P r s) r' s' h' hs')
      (((s : ℤ) * s').negOnePow • (blockMap disc P q s' h₁ hs' ≫
        blockMap disc (outer P q s') r s h₂ hs)) := by
  let c := arcs (P.take (r + 1))
  let f := disc (.mult (block P r s) (length_block P r s h hs))
  let m := arcs ((P.take (q + 1)).drop (r + s))
  let g := disc (.mult (block P q s') (length_block P q s' h₁ hs'))
  let t := arcs (P.drop (q + s'))
  have hf : f ∈ homDeg _ _ ((s : ℤ) - 2) := by
    have := hdisc (.mult (block P r s) (length_block P r s h hs))
    rwa [Disc.deg, length_block_eq P h, show ((s + 1 : ℕ) : ℤ) - 3 = s - 2 by push_cast; ring]
      at this
  have hg : g ∈ homDeg _ _ ((s' : ℤ) - 2) := by
    have := hdisc (.mult (block P q s') (length_block P q s' h₁ hs'))
    rwa [Disc.deg, length_block_eq P h₁, show ((s' + 1 : ℕ) : ℤ) - 3 = s' - 2 by push_cast; ring]
      at this
  have E₁ : arcs (P.drop (r + s)) = (m ++ arcs (block P q s')) ++ t :=
    arcs_eq_block_of (r := r' - r - 1) (s := s') (by rw [List.length_drop]; omega)
      (by rw [List.drop_take]; congr 1; omega) (by rw [block_drop]; congr 1; omega)
      (by rw [List.drop_drop]; congr 1; omega)
  have E₂ : arcs ((outer P r s).take (r' + 1)) = (c ++ [span (block P r s)
      (block_ne_nil P r s h)]) ++ m :=
    arcs_outer_of (P := P.take (q + 1)) (r := r) (s := s) (by rw [List.length_take]; omega)
      (by rw [List.take_take, min_eq_left (by omega)]) (block_take P (by omega)) rfl
      (outer_take P (by omega) (by omega) (by omega) (by omega)) _
  have E₃ : (outer P r s).drop (r' + s') = P.drop (q + s') :=
    drop_outer P (by omega) (by omega) h (by omega)
  have E₄ : block (outer P r s) r' s' = block P q s' := block_outer_right P hr hq h (by omega)
  have E₅ : arcs (P.take (q + 1)) = (c ++ arcs (block P r s)) ++ m :=
    arcs_eq_block_of (r := r) (s := s) (by rw [List.length_take]; omega)
      (by rw [List.take_take, min_eq_left (by omega)]) (block_take P (by omega)) rfl
  have E₆ : arcs ((outer P q s').drop (r + s)) = (m ++ [span (block P q s')
      (block_ne_nil P q s' h₁)]) ++ t :=
    arcs_outer_of (P := P.drop (r + s)) (r := r' - r - 1) (s := s')
      (by rw [List.length_drop]; omega) (by rw [List.drop_take]; congr 1; omega)
      (by rw [block_drop]; congr 1; omega) (by rw [List.drop_drop]; congr 1; omega)
      (by rw [outer_drop P (by omega)]; congr 2; omega) _
  have E₇ : (outer P q s').take (r + 1) = P.take (r + 1) := take_outer P (by omega) h₁ (by omega)
  have E₈ : block (outer P q s') r s = block P r s := block_outer_left P (by omega) h₁ (by omega)
  have key := between_exchange (c := c) (e := m) (e' := t) hf hg
    (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
  rw [show (((s : ℤ) - 2) * (s' - 2)).negOnePow = ((s : ℤ) * s').negOnePow from
    (Int.negOnePow_eq_iff _ _).2 ⟨2 - s - s', by ring⟩] at key
  refine (Agree.comp ((agree_blockMap disc P r s h hs).trans (.between rfl (.refl f) E₁))
    ((agree_blockMap disc (outer P r s) r' s' h' hs').trans ((Agree.between E₂
      (agree_mult disc E₄ _ _) (congrArg arcs E₃)).trans (agree_same_comp _ _).symm))).trans
        (key.trans (Agree.smul (Agree.comp ?_ ?_) _))
  · exact ((agree_blockMap disc P q s' h₁ hs').trans (.between E₅ (.refl g) rfl)).symm
  · exact (agree_same_comp _ _).trans ((agree_blockMap disc (outer P q s') r s h₂ hs).trans
      (.between (congrArg arcs E₇) (agree_mult disc E₈ _ _) E₆)).symm

theorem arcs_append_of {P A B : List L} {r : ℕ} (h : r < P.length) (hA : P.take (r + 1) = A)
    (hB : P.drop r = B) : arcs A ++ arcs B = arcs P := by
  subst hA hB
  exact arcs_append_drop P r h

omit hdisc in
/-- A block inside a block. -/
theorem blockMap_nest (P : List L) {r s k l t : ℕ} (h : r + s < P.length) (hs : 2 ≤ s)
    (hk : k + l < (block P r s).length) (hl : 2 ≤ l) (hl' : l + 2 ≤ (block P r s).length)
    (h₁ : (r + k) + l < P.length) (ht : t + l = s + 1) (h₂ : r + t < (outer P (r + k) l).length)
    (ht' : 2 ≤ t) :
    Agree (between (arcs (P.take (r + 1))) (relationTerm disc (block P r s)
        (length_block P r s h hs) k l hk hl hl') (arcs (P.drop (r + s))))
      (blockMap disc P (r + k) l h₁ hl ≫ blockMap disc (outer P (r + k) l) r t h₂ ht') := by
  have e := length_block_eq P h
  refine (Agree.of_eq ((congrArg (fun f => between _ f _) (relationTerm_eq disc (block P r s) _ k l
    hk hl hl')).trans (between_comp _ _))).trans (Agree.comp ?_ ?_)
  · refine (Agree.between rfl (agree_blockMap disc (block P r s) k l hk hl) rfl).trans
      ((between_between _).trans (Agree.trans (Agree.between ?_ (agree_mult disc ?_ _ _) ?_)
        (agree_blockMap disc P (r + k) l h₁ hl).symm))
    · exact arcs_append_of (r := r) (by rw [List.length_take]; omega)
        (by rw [List.take_take, min_eq_left (by omega)])
        (by rw [block, List.take_take, List.drop_take]; congr 1; omega)
    · rw [block, block, block, List.drop_take, List.take_take, List.drop_drop,
        min_eq_left (by omega)]
    · exact arcs_append_of (r := s - k - l) (by rw [List.length_drop]; omega)
        (by rw [block, List.drop_take, List.drop_drop]; congr 2 <;> omega)
        (by rw [List.drop_drop]; congr 1; omega)
  · refine (Agree.between (congrArg arcs ?_) ((agree_comp_same _ _).trans (agree_mult disc ?_ _ _))
      (congrArg arcs ?_)).trans (agree_blockMap disc (outer P (r + k) l) r t h₂ ht').symm
    · exact (take_outer P (by omega) h₁ (by omega)).symm
    · rw [block, outer_take (P.drop r) (q := t + 1) (by omega) (by rw [List.length_drop]; omega)
        (by omega) (by omega), outer_drop P (by omega), block]
    · exact (drop_outer P (by omega) (by omega) h₁ (by omega)).symm

end StatementNotions.OpenModuli.Universal

end
