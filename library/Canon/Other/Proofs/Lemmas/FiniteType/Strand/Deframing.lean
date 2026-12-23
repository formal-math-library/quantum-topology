import Canon.Other.Proofs.FiniteType.ChordClosure
import Canon.Other.Proofs.FiniteType.Deframing
import Canon.Other.Proofs.FiniteType.LinkDeframing

/-!
# Deframing on strands

On strands the kinks of the deframing may stand at the bottoms, the form in which weights of
diagrams are computed. On one strand, closed up, it is the deframing projector of the circle, in
which the deleted chords reappear as powers of `Θ`.

## Main results

* `Canon.FiniteType.ChordSpace.deframeOnComponents_strands`: the formula with kinks at the bottoms.
* `Canon.FiniteType.closeUpEquiv_deframeOnComponents`: the link with the deframing of the circle.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {m n : ℕ}

attribute [local instance 2000] instBEqOfDecidableEq

namespace ChordWord

/-- The words with the chords in `S` made into kinks at the beginning of their strands. -/
def shorten (S : Finset (Fin n)) (w : (Skeleton.strands m).Component → List (Fin n))
    (c : (Skeleton.strands m).Component) : List (Fin n) :=
  kinks (S.filter fun a => a ∈ w c).toList ++ (w c).filter fun a => decide (a ∉ S)

/-- The term of the deframing on strands that makes the chords in `S` kinks at the bottoms. -/
def shortenTerm (R : Type*) [CommRing R] (S : Finset (Fin n))
    (w : (Skeleton.strands m).Component → List (Fin n)) :
    FramedChordSpace R (Skeleton.strands m) n :=
  if S ⊆ selfChords w then (-1 : R) ^ S.card • classOf R n (shorten S w) else 0

/-- The deframing of a word on strands, with the kinks at the bottoms. -/
def shortenedSum (R : Type*) [CommRing R]
    (w : (Skeleton.strands m).Component → List (Fin n)) :
    FramedChordSpace R (Skeleton.strands m) n :=
  ∑ S : Finset (Fin n), shortenTerm R S w

/-- Kinks at the tops of the strands may be carried to the bottoms. -/
theorem classOf_shorten {S : Finset (Fin n)}
    {w : (Skeleton.strands m).Component → List (Fin n)} (hS : S ⊆ selfChords w)
    (hw : ∀ b, ∑ d, (w d).count b = 2) :
    classOf R n (shorten S w) = classOf R n (shrink S w) := by
  suffices h : ∀ A : Finset (Skeleton.strands m).Component, classOf R n (shorten S w) =
      classOf R n (fun d => if d ∈ A then shrink S w d else shorten S w d) by
    simpa using h Finset.univ
  have hperm : ∀ d, (shorten S w d).Perm (shrink S w d) := fun d => List.perm_append_comm
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert c A hc ih =>
    set W := fun d => if d ∈ A then shrink S w d else shorten S w d with hW
    have hcount : ∀ b, ∑ d, (W d).count b = 2 := fun b => by
      refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
        ((count_shrink hS (fun b _ => hw b) b).trans (hw b))
      by_cases hd : d ∈ A
      · simp only [W, if_pos hd]
      · simp only [W, if_neg hd, (hperm d).count_eq]
    set K := kinks (S.filter fun a => a ∈ w c).toList
    set Q := (w c).filter fun a => decide (a ∉ S)
    have hWc : W = Function.update W c ([] ++ K ++ Q) := by
      rw [eq_comm, Function.update_eq_self_iff]
      simp [W, hc, shorten, K, Q]
    have hnew : (fun d => if d ∈ insert c A then shrink S w d else shorten S w d) =
        Function.update W c ([] ++ Q ++ K) := by
      funext d
      by_cases hd : d = c
      · subst hd; simp [shrink, K, Q]
      · simp [W, hd]
    rw [ih, hnew]
    conv_lhs => rw [hWc]
    refine classOf_block_to_end W c [] K Q (Fintype.card_fin n) (fun b hb => ?_)
      (fun b hb hb' => ?_) fun b => hWc ▸ hcount b
    · rw [count_kinks, List.count_eq_one_of_mem (Finset.nodup_toList _) (mem_kinks.1 hb)]
    · have h1 : b ∈ S := (Finset.mem_filter.1 (Finset.mem_toList.1 (mem_kinks.1 hb'))).1
      exact of_decide_eq_true (List.mem_filter.1 hb).2 h1

end ChordWord

/-- On strands the deframing may put its kinks at the bottoms. -/
theorem ChordSpace.deframeOnComponents_strands (w : ChordWord (Skeleton.strands m) (Fin n)) :
    deframeOnComponents (ofDiagram R (.mk w)) = ChordWord.shortenedSum R w.word := by
  rw [deframeOnComponents_ofDiagram]
  show ∑ J : Finset (Fin n), ChordWord.shrinkTerm R n J w.word = _
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ChordWord.shrinkTerm, ChordWord.shortenTerm]
  split_ifs with h
  · rw [ChordWord.classOf_shorten h w.count_eq_two]
  · rfl

/-- A power of `-Θ` times a diagram on the circle puts short chords in front of it. -/
theorem neg_theta_pow_mul {β : Type*} [DecidableEq β] [Fintype β] {k : ℕ}
    (hk : Fintype.card β = k) (j : ℕ) (l : List β) (hl : ∀ b, l.count b = 2) :
    (-DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (FramedChordSpace.ofDiagram R ChordDiagram.theta)) ^ j *
      DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) k
        (ChordWord.classOf R k fun _ : Skeleton.circle.Component => l) =
      (-1 : R) ^ j • DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) (j + k)
        (ChordWord.classOf R (j + k) fun _ : Skeleton.circle.Component =>
          ChordWord.kinks ((List.finRange j).map (Sum.inl : Fin j → Fin j ⊕ β)) ++ l.map Sum.inr) :=
              by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, one_smul]
    refine Eq.trans (congrArg _ ?_) (ChordDiagram.lof_classOf_congr (Nat.zero_add k).symm _)
    exact ChordWord.classOf_congr (Equiv.emptySum (Fin 0) β).symm fun c => .of_eq
        (by simp [ChordWord.kinks])
  | succ j ih =>
    set L := ChordWord.kinks ((List.finRange j).map (Sum.inl : Fin j → Fin j ⊕ β)) ++ l.map Sum.inr
        with hL
    have hc : Fintype.card (Fin j ⊕ β) = j + k := by simp [hk]
    have hcount : ∀ b, @List.count _ instBEqOfDecidableEq b L = 2 := by
      let : BEq (Fin j ⊕ β) := instBEqOfDecidableEq
      rintro (i | b)
      · simp only [hL, List.count_append, ChordWord.count_kinks]
        simp [List.count_map_of_injective _ _ Sum.inl_injective, List.count_eq_zero,
          (List.nodup_finRange j).count]
      · simp only [hL, List.count_append, ChordWord.count_kinks]
        simp [List.count_map_of_injective _ _ Sum.inr_injective, List.count_eq_zero, hl]
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, neg_mul, ChordDiagram.lof_theta_mul,
      ChordWord.connectSum_theta_classOf hc L hcount, smul_neg, pow_succ, mul_smul, neg_one_smul,
      smul_neg]
    refine congrArg Neg.neg (congrArg _ ?_)
    refine Eq.trans (congrArg _ ?_)
      (ChordDiagram.lof_classOf_congr (by omega : 1 + (j + k) = j + 1 + k) _)
    let e : Fin 1 ⊕ (Fin j ⊕ β) ≃ Fin (j + 1) ⊕ β :=
      (Equiv.sumAssoc (Fin 1) (Fin j) β).symm.trans
        (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 j))) (Equiv.refl β))
    refine ChordWord.classOf_congr e fun c => ?_
    rcases c with c | c
    swap
    · exact c.elim0
    show _ ~r _
    rw [List.map_append]
    refine List.isRotated_append.trans ?_
    refine (fun {u v : List (Fin (j + 1) ⊕ β)} (h : u = v) => show u ~r v by subst h; rfl) ?_
    have h0 : e (Sum.inl 0) = Sum.inl 0 := by
      simp [e, Fin.ext_iff]
    have hs : ∀ i : Fin j, e (Sum.inr (Sum.inl i)) = Sum.inl i.succ := fun i => by
      simp [e]
    have hr : ∀ b : β, e (Sum.inr (Sum.inr b)) = Sum.inr b := fun b => by simp [e]
    simp [hL, ChordWord.kinks, List.finRange_succ, List.map_map, List.map_flatMap, List.flatMap_map,
      Function.comp_def, h0, hs, hr]

/-- Closing up the deframed long diagram gives the deframed closure. -/
theorem closeUpEquiv_deframeOnComponents (D : ChordDiagram Skeleton.interval n) :
    FramedChordSpace.closeUpEquiv (ChordSpace.deframeOnComponents (ChordSpace.ofDiagram R D)) =
      ChordSpace.deframe (ChordSpace.ofDiagram R D.closeUp) := by
  classical
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  have hw : ∀ b, (w.word (.inr 0)).count b = 2 := fun b => by simpa using w.count_eq_two b
  rw [ChordSpace.deframeOnComponents_strands, ChordSpace.deframe_ofDiagram, ChordDiagram.closeUp_mk,
    ChordDiagram.deframe_mk, ChordWord.shortenedSum, ChordDiagram.deframeTotal, map_sum, map_sum]
  refine Fintype.sum_equiv (compl_involutive.toPerm compl : Finset (Fin n) ≃ Finset (Fin n)) _ _
    fun S => ?_
  have hS : S ⊆ ChordWord.selfChords w.word := fun a _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ a, .inr 0, hw a⟩
  rw [ChordWord.shortenTerm, if_pos hS, map_smul]
  show _ = DirectSum.component R ℕ _ n (_ ^ (n - Sᶜ.card) * DirectSum.lof R ℕ _ Sᶜ.card
    (ChordWord.classOf R Sᶜ.card fun c : Skeleton.circle.Component =>
      subList Sᶜ (w.word (.inr 0))))
  have hle : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  rw [show n - Sᶜ.card = S.card by rw [Finset.card_compl, Fintype.card_fin]; omega,
    neg_theta_pow_mul (Fintype.card_coe Sᶜ) _ _ fun b => by
      rw [count_subList]; exact hw b,
    map_smul, ChordDiagram.lof_classOf_congr (j := n)
      (by rw [Finset.card_compl, Fintype.card_fin]; omega), DirectSum.component.lof_self]
  refine congrArg _ ?_
  let g : Fin S.card ⊕ {a // a ∈ Sᶜ} → Fin n :=
    Sum.elim (fun i => S.toList.get (Fin.cast (Finset.length_toList S).symm i)) Subtype.val
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨Function.Injective.sumElim (fun i i' h => ?_) Subtype.val_injective fun i a h => ?_,
      by simp; omega⟩
    · exact Fin.cast_injective _ ((Finset.nodup_toList S).injective_get h)
    · exact Finset.mem_compl.1 a.2 (h ▸ Finset.mem_toList.1 (List.get_mem _ _))
  let e := Equiv.ofBijective g hg
  rw [ChordWord.classOf_congr (w := ChordWord.shorten S w.word)
    (w' := fun _ : Skeleton.interval.Component => ChordWord.shorten S w.word (.inr 0))
    (Equiv.refl _) fun c => .of_eq (by
      rcases c with c | c
      · exact c.elim0
      · simp [Subsingleton.elim c 0])]
  have hsh : ∀ b, (ChordWord.shorten S w.word (.inr 0)).count b = 2 := fun b => by
    have hm : b ∈ w.word (.inr 0) := List.count_pos_iff.1 (by rw [hw b]; norm_num)
    by_cases h : b ∈ S
    · simp [ChordWord.shorten, ChordWord.count_kinks, h, hm, (Finset.nodup_toList _).count,
        List.count_eq_zero]
    · simp [ChordWord.shorten, ChordWord.count_kinks, h, List.count_filter, hw b,
          List.count_eq_zero]
  let V : ChordWord Skeleton.interval (Fin n) :=
    ⟨fun _ => ChordWord.shorten S w.word (.inr 0), fun b => by simpa using hsh b⟩
  rw [show (fun _ : Skeleton.interval.Component => ChordWord.shorten S w.word (.inr 0)) = V.word
      from rfl, ChordWord.classOf_word_fin, FramedChordSpace.closeUpEquiv_ofDiagram,
    ChordDiagram.closeUp_mk, ← ChordWord.classOf_word_fin]
  refine (ChordWord.classOf_congr e fun c => .of_eq ?_).symm
  show (ChordWord.kinks ((List.finRange S.card).map Sum.inl) ++ (subList Sᶜ (w.word (.inr 0))).map
    Sum.inr).map e = ChordWord.kinks (S.filter fun a => a ∈ w.word (.inr 0)).toList ++
      (w.word (.inr 0)).filter fun a => decide (a ∉ S)
  rw [List.map_append, Finset.filter_true_of_mem fun a _ =>
    List.count_pos_iff.1 (by rw [hw a]; norm_num)]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [ChordWord.kinks, List.map_flatMap, List.flatMap_map]
    conv_rhs => rw [← List.ofFn_get S.toList, List.ofFn_congr (Finset.length_toList S),
      List.ofFn_eq_map, List.flatMap_map]
    rfl
  · rw [List.map_map]
    show (subList Sᶜ (w.word (.inr 0))).map Subtype.val = _
    rw [map_subtype_subList]
    exact List.filter_congr fun a _ => by simp

/-- On one strand `deframeOnComponents` is the deframing of long knots: conjugated by closing up it
is
the deframing of the circle. -/
theorem closeUpEquiv_comp_deframeOnComponents (x : ChordSpace R Skeleton.interval n)
    (y : FramedChordSpace R Skeleton.interval n) (hy : ChordSpace.ofFramed R y = x) :
    FramedChordSpace.closeUpEquiv (ChordSpace.deframeOnComponents x) =
      ChordSpace.deframe (ChordSpace.ofFramed R (FramedChordSpace.closeUpEquiv y)) := by
  subst hy
  induction y using FramedChordSpace.induction_on with
  | diagram D => simpa using closeUpEquiv_deframeOnComponents D
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

end Canon.FiniteType
