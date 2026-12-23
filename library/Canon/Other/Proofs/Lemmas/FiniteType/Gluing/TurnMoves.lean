import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.AntipodeJoin
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.SlideCongruence
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.BlockMove
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Partial

/-!
# Turns of joined strands

Where a joined strand runs up a piece and then down another one, series congruent modulo the slide
relations of these two pieces join to the same series, in front of anything; likewise behind
anything where it runs down and then up, for the antipodes of the series. The chord between the
two pieces becomes minus the chord with both ends on the joined strand. Gluings into circles
factor through such a joining.

## Main results

* `Canon.FiniteType.ChordSeries.join_capCongr`, `join_cupCongr`: congruent series at a turn.
* `Canon.FiniteType.ChordSeries.join_chord_cap`: the chord at a cap.
* `Canon.FiniteType.ChordSeries.glue_eq_of_join_foldTurn`: turns of circles.
-/

noncomputable section

namespace Canon.FiniteType

open HorizontalChordAlgebra StrandBlocks

attribute [local instance 2000] instBEqOfDecidableEq

variable {R : Type*} [CommRing R] {α : Type*} [DecidableEq α] [Fintype α] {k l m i j n : ℕ}

namespace Gluing

variable {q : Fin l → List (Fin m × Bool)} {c : Fin l} {s t : Fin m × Bool}
  {L₁ L₂ : List (Fin m × Bool)}

/-- Neighbouring pieces of a list follow each other on the rotated list. -/
theorem isRotated_of_eq_append (h : q c = L₁ ++ s :: t :: L₂) :
    q c ~r s :: t :: (L₂ ++ L₁) := by
  rw [h]
  exact List.isRotated_append (l := L₁) (l' := s :: t :: L₂)

omit [DecidableEq α] [Fintype α] in
/-- Words that differ only at a turn and read the same there join to the same words. -/
theorem joinWord_turn (hq : IsGluing q) (h : q c = L₁ ++ s :: t :: L₂)
    (v v' : (Skeleton.strands m).Component → List α)
    (hoff : ∀ r, r ≠ s.1 → r ≠ t.1 → v (.inr r) = v' (.inr r))
    (hturn : piece v s ++ piece v t = piece v' s ++ piece v' t) :
    joinWord q v = joinWord q v' := by
  obtain ⟨-, hQ, hd⟩ := hq.fst_ne_of_pair (isRotated_of_eq_append h)
  have hp : ∀ y : Fin m × Bool, y.1 ≠ s.1 → y.1 ≠ t.1 → piece v y = piece v' y :=
    fun y h₁ h₂ => by simp [piece, hoff _ h₁ h₂]
  funext d
  rcases d with d | d
  · exact d.elim0
  simp only [joinWord, Sum.elim_inr]
  by_cases hdc : d = c
  · subst hdc
    rw [h]
    simp only [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (List.flatMap_congr fun y hy =>
      hp y (hQ y (List.mem_append_left _ hy)).1 (hQ y (List.mem_append_left _ hy)).2)
    rw [List.flatMap_congr fun y hy =>
      hp y (hQ y (List.mem_append_right _ hy)).1 (hQ y (List.mem_append_right _ hy)).2,
      List.append_assoc, hturn, List.append_assoc]
  · exact List.flatMap_congr fun y hy => hp y (hd d hdc y hy).1 (hd d hdc y hy).2

/-- A chord between the two pieces of a turn changes the sign of a joining. -/
theorem glueSign_singleChord_turn (hq : IsGluing q) (h : q c = L₁ ++ s :: t :: L₂)
    (hdir : s.2 = !t.2) : glueSign q (ChordWord.singleChord s.1 t.1).word = -1 := by
  obtain ⟨hne, -, -⟩ := hq.fst_ne_of_pair (isRotated_of_eq_append h)
  rw [glueSign_pair hq (isRotated_of_eq_append h) _ fun r h₁ h₂ => by
    simp [ChordWord.singleChord, h₁, h₂]]
  cases ht : t.2 <;> simp [hdir, ht, ChordWord.singleChord, hne, hne.symm]

/-- The chords from a strand to the two pieces of a turn have opposite signs. -/
theorem glueSign_singleChord_slide (hq : IsGluing q) (h : q c = L₁ ++ s :: t :: L₂)
    (hdir : s.2 = !t.2) {r : Fin m} (hs : r ≠ s.1) (ht : r ≠ t.1) :
    glueSign q (ChordWord.singleChord r s.1).word =
      -glueSign q (ChordWord.singleChord r t.1).word := by
  obtain ⟨hne, -, -⟩ := hq.fst_ne_of_pair (isRotated_of_eq_append h)
  have hlen : glueSign q (fun d => (ChordWord.singleChord r s.1).word d ++
      (ChordWord.singleChord r t.1).word d) =
      glueSign q (ChordWord.singleChord s.1 t.1).word := by
    refine Finset.prod_congr rfl fun d _ => congrArg List.prod (List.map_congr_left fun x _ => ?_)
    rcases x with ⟨x, _ | _⟩
    · simp only [Bool.false_eq_true, if_false]
      by_cases h₁ : x = r
      · subst h₁; simp [ChordWord.singleChord, hs, ht]
      by_cases h₂ : x = s.1
      · subst h₂; simp [ChordWord.singleChord, hne, hs.symm]
      by_cases h₃ : x = t.1
      · subst h₃; simp [ChordWord.singleChord, hne.symm, ht.symm]
      simp [ChordWord.singleChord, h₁, h₂, h₃]
    · rfl
  rw [glueSign_append, glueSign_singleChord_turn hq h hdir] at hlen
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hlen with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;>
    norm_num

/-- The list of pieces that joins two pieces, one after the other, in the place of the first. -/
def foldTurn (s t : Fin m × Bool) (c : Fin m) : List (Fin m × Bool) :=
  if c = s.1 then [s, t] else if c = t.1 then [] else [(c, true)]

/-- Folding at a turn uses every strand once. -/
theorem isGluing_foldTurn (h : s.1 ≠ t.1) : IsGluing (foldTurn s t) := fun r => by
  have key : ∀ c, ((foldTurn s t c).map Prod.fst).count r =
      if r = s.1 ∨ r = t.1 then (if c = s.1 then 1 else 0) else (if c = r then 1 else 0) := by
    intro c
    unfold foldTurn
    by_cases h₁ : c = s.1
    · subst h₁
      by_cases h₂ : r = s.1
      · subst h₂; simp [h.symm]
      · by_cases h₃ : r = t.1
        · subst h₃; simp [h]
        · simp [h₂, h₃, Ne.symm h₂, Ne.symm h₃]
    · by_cases h₂ : c = t.1
      · subst h₂
        by_cases h₃ : t.1 = r
        · subst h₃; simp [h.symm]
        · simp [h.symm, h₃]
      · by_cases h₃ : c = r
        · subst h₃; simp [h₁, h₂]
        · simp [h₁, h₂, h₃]
  simp only [key]
  split_ifs with hr
  · simp
  · simp

end Gluing

namespace ChordSum

open FramedChordSpace Gluing

variable {q : Fin l → List (Fin m × Bool)}

/-- Joining pieces into upward strands, degree by degree. -/
def join (hq : IsGluing q) : ChordSum R m →ₗ[R] ChordSum R l :=
  DirectSum.toModule R ℕ _ fun n =>
    DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands l) n) n ∘ₗ
      FramedChordSpace.join hq

/-- Joining the part of one degree. -/
theorem join_lof (hq : IsGluing q) (x : FramedChordSpace R (Skeleton.strands m) n) :
    join hq (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) n x) =
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands l) n) n
        (FramedChordSpace.join hq x) :=
  DirectSum.toModule_lof R n x

/-- Classes multiply by writing the first one on top. -/
theorem lof_classOf_mul {β : Type*} [DecidableEq β] [Fintype β]
    {v : (Skeleton.strands m).Component → List α} {v' : (Skeleton.strands m).Component → List β}
    (hi : Fintype.card α = i) (hj : Fintype.card β = j) (hv : ∀ a, ∑ d, (v d).count a = 2)
    (hv' : ∀ a, ∑ d, (v' d).count a = 2) :
    DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) i
        (ChordWord.classOf R i v) *
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) j
        (ChordWord.classOf R j v') =
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) (i + j)
        (ChordWord.classOf R (i + j) fun d =>
          (v' d).map .inr ++ (v d).map (.inl : α → α ⊕ β)) :=
  (DirectSum.of_mul_of _ _).trans (congrArg _ (stack_classOf' hi hj hv hv'))

/-- Three diagrams one above the other, joined. -/
theorem join_triple (hq : IsGluing q) {u x : ℕ} (U : ChordWord (Skeleton.strands m) (Fin u))
    (a b : Fin m) (X : ChordWord (Skeleton.strands m) (Fin x)) :
    join (R := R) hq
      (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) u
          (ChordWord.classOf R u U.word) *
        DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) 1
          (ChordWord.classOf R 1 (ChordWord.singleChord a b).word) *
        DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) x
          (ChordWord.classOf R x X.word)) =
      (glueSign q U.word * glueSign q (ChordWord.singleChord a b).word * glueSign q X.word) •
        DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands l) n) (u + 1 + x)
          (ChordWord.classOf R (u + 1 + x) (joinWord q fun d =>
            (X.word d).map (Sum.inr : Fin x → (Fin u ⊕ Fin 1) ⊕ Fin x) ++
              (((ChordWord.singleChord a b).word d).map Sum.inr ++
                (U.word d).map Sum.inl).map Sum.inl)) := by
  have hC := (ChordWord.singleChord (m := m) a b).count_eq_two
  rw [lof_classOf_mul (Fintype.card_fin _) (Fintype.card_fin _) U.count_eq_two hC,
    lof_classOf_mul (v := fun d => ((ChordWord.singleChord a b).word d).map Sum.inr ++
        (U.word d).map (Sum.inl : Fin u → Fin u ⊕ Fin 1)) (by simp) (Fintype.card_fin _)
      (U.stack (ChordWord.singleChord a b)).count_eq_two X.count_eq_two, join_lof]
  erw [FramedChordSpace.join_classOf hq _ (by simp)
      ((U.stack (ChordWord.singleChord a b)).stack X).count_eq_two]
  rw [joinClass, map_zsmul]
  refine congrArg (· • _) ?_
  dsimp only [ChordWord.stack]
  rw [glueSign_append, glueSign_map, glueSign_map, glueSign_append, glueSign_map, glueSign_map]
  ring

variable {c : Fin l} {L₁ L₂ : List (Fin m × Bool)} {a b : Fin m}

/-- Diagrams without ends on two strands multiply to such diagrams. -/
theorem exists_word_mul {i k : ℕ} (U : ChordWord (Skeleton.strands m) (Fin i))
    (V : ChordWord (Skeleton.strands m) (Fin k)) (hUa : U.word (.inr a) = [])
    (hUb : U.word (.inr b) = []) (hVa : V.word (.inr a) = []) (hVb : V.word (.inr b) = []) :
    ∃ W : ChordWord (Skeleton.strands m) (Fin (i + k)),
      W.word (.inr a) = [] ∧ W.word (.inr b) = [] ∧
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) i
          (ChordWord.classOf R i U.word) *
        DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) k
          (ChordWord.classOf R k V.word) =
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) (i + k)
        (ChordWord.classOf R (i + k) W.word) := by
  refine ⟨(U.stack V).relabel finSumFinEquiv, ?_, ?_, ?_⟩
  · simp [ChordWord.relabel, ChordWord.stack, hUa, hVa]
  · simp [ChordWord.relabel, ChordWord.stack, hUb, hVb]
  · rw [lof_classOf_mul (Fintype.card_fin _) (Fintype.card_fin _) U.count_eq_two V.count_eq_two]
    exact congrArg _ (ChordWord.classOf_congr finSumFinEquiv fun d => .refl _)

/-- Slide relations of a turn at the top join to zero in front of anything and below diagrams
that avoid the turn. -/
theorem join_slide_mul (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    {k : ℕ} (V : ChordWord (Skeleton.strands m) (Fin k)) (hVa : V.word (.inr a) = [])
    (hVb : V.word (.inr b) = []) {z : HorizontalChordAlgebra R m}
    (hz : z ∈ slideSubmodule (R := R) a b) (y : ChordSum R m) :
    join hq (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) k
      (ChordWord.classOf R k V.word) * toChordAlgebra z * y) = 0 := by
  have hab : a ≠ b := (hq.fst_ne_of_pair (Gluing.isRotated_of_eq_append h)).1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, _, ⟨r, hr, rfl⟩, w, rfl⟩ := hz
    rw [map_mul toChordAlgebra, map_mul toChordAlgebra, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (toChordAlgebra w) y]
    generalize toChordAlgebra w * y = X
    refine chordsInside_induction (join hq ∘ₗ LinearMap.mulRight R X ∘ₗ
      LinearMap.mulRight R (toChordAlgebra (chord r a + chord r b)) ∘ₗ
      LinearMap.mulLeft R (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) k
        (ChordWord.classOf R k V.word)) ∘ₗ
      toChordAlgebra.toLinearMap) 0 (fun u hu => ?_) hp
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    rcases exists_word_of_avoiding (R := R) hu with h0 | ⟨i', U', hUa', hUb', hU'⟩
    · simp [h0]
    obtain ⟨U, hUa, hUb, hU⟩ := exists_word_mul (R := R) V U' hVa hVb hUa' hUb'
    rw [hU', hU]
    generalize k + i' = i at U hUa hUb ⊢
    refine LinearMap.congr_fun (linearMap_eq_zero (join hq ∘ₗ LinearMap.mulLeft R
      (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) i
        (ChordWord.classOf R i U.word) * toChordAlgebra (chord r a + chord r b)))
      fun x W => ?_) X
    rw [mem_avoiding] at hr
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, map_add, mul_add, add_mul, map_add,
      toChordAlgebra_chord hr.1, toChordAlgebra_chord hr.2, join_triple, join_triple,
      Gluing.glueSign_singleChord_slide hq h rfl hr.1 hr.2,
      Gluing.joinWord_turn hq h _
          (fun d => (W.word d).map (Sum.inr : Fin x → (Fin i ⊕ Fin 1) ⊕ Fin x) ++
        (((ChordWord.singleChord r b).word d).map Sum.inr ++ (U.word d).map Sum.inl).map Sum.inl)
        (fun r' h₁ h₂ => by simp [ChordWord.singleChord, h₁, h₂])
        (by simp [Gluing.piece, ChordWord.singleChord, hUa, hUb, hab, hab.symm, hr.1.symm,
          hr.2.symm]),
      mul_neg, neg_mul, neg_smul, neg_add_cancel]
  | zero => simp
  | add u v _ _ hu hv => simp [mul_add, add_mul, hu, hv]
  | smul r u _ hu => simp [hu]

/-- Antipodes of slide relations of a turn at the bottom join to zero behind anything. -/
theorem join_mul_antipode_slide (hq : IsGluing q)
    (h : q c = L₁ ++ (a, false) :: (b, true) :: L₂)
    {k : ℕ} (V : ChordWord (Skeleton.strands m) (Fin k)) (hVa : V.word (.inr a) = [])
    (hVb : V.word (.inr b) = []) {z : HorizontalChordAlgebra R m}
    (hz : z ∈ slideSubmodule (R := R) a b) (y : ChordSum R m) :
    join hq (y * toChordAlgebra (antipode z) *
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) k
        (ChordWord.classOf R k V.word)) = 0 := by
  have hab : a ≠ b := (hq.fst_ne_of_pair (Gluing.isRotated_of_eq_append h)).1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, _, ⟨r, hr, rfl⟩, w, rfl⟩ := hz
    rw [antipode_mul, antipode_mul, map_mul toChordAlgebra, map_mul toChordAlgebra,
      ← mul_assoc (toChordAlgebra (antipode w)), ← mul_assoc y, ← mul_assoc y, map_add antipode,
      antipode_chord, antipode_chord, map_add toChordAlgebra, map_neg, map_neg]
    generalize y * toChordAlgebra (antipode w) = X
    refine chordsInside_induction (join hq ∘ₗ LinearMap.mulRight R
      (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) k
        (ChordWord.classOf R k V.word)) ∘ₗ LinearMap.mulLeft R
      (X * (-toChordAlgebra (chord r a) + -toChordAlgebra (chord r b))) ∘ₗ
      toChordAlgebra.toLinearMap) 0 (fun u hu => ?_) (antipode_mem_chordsInside hp)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    rcases exists_word_of_avoiding (R := R) hu with h0 | ⟨i', U', hUa', hUb', hU'⟩
    · simp [h0]
    obtain ⟨U, hUa, hUb, hU⟩ := exists_word_mul (R := R) U' V hUa' hUb' hVa hVb
    rw [hU', mul_assoc, hU]
    generalize i' + k = i at U hUa hUb ⊢
    refine LinearMap.congr_fun (linearMap_eq_zero (join hq ∘ₗ LinearMap.mulRight R
      (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) i
        (ChordWord.classOf R i U.word)) ∘ₗ LinearMap.mulRight R
      (-toChordAlgebra (chord r a) + -toChordAlgebra (chord r b))) fun x W => ?_) X
    rw [mem_avoiding] at hr
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ← neg_add, mul_neg,
      map_neg, neg_eq_zero]
    rw [mul_add, add_mul, map_add,
      toChordAlgebra_chord hr.1, toChordAlgebra_chord hr.2, join_triple, join_triple,
      Gluing.glueSign_singleChord_slide hq h rfl hr.1 hr.2,
      Gluing.joinWord_turn hq h _
          (fun d => (U.word d).map (Sum.inr : Fin i → (Fin x ⊕ Fin 1) ⊕ Fin i) ++
        (((ChordWord.singleChord r b).word d).map Sum.inr ++ (W.word d).map Sum.inl).map Sum.inl)
        (fun r' h₁ h₂ => by simp [ChordWord.singleChord, h₁, h₂])
        (by simp [Gluing.piece, ChordWord.singleChord, hUa, hUb, hab, hab.symm, hr.1.symm,
          hr.2.symm]),
      mul_neg, neg_mul, neg_smul, neg_add_cancel]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, mul_add, add_mul, map_add, hu, hv, add_zero]
  | smul r u _ hu =>
    rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, map_smul, hu, smul_zero]

/-- The chord between the pieces of a turn, next to it, is minus a chord on the joined strand. -/
theorem join_chord_turn (hq : IsGluing q) {s t : Fin m × Bool}
    (h : q c = L₁ ++ s :: t :: L₂) {β : Type*} [DecidableEq β] [Fintype β]
    (hn : Fintype.card β = n) (v : (Skeleton.strands m).Component → List β)
    (v₀ : (Skeleton.strands m).Component → List α) (hv₀ : ∀ a, ∑ d, (v₀ d).count a = 2)
    (e : β ≃ Fin 1 ⊕ α)
    (hoff : ∀ r, r ≠ s.1 → r ≠ t.1 → (v (.inr r)).map e = (v₀ (.inr r)).map .inr)
    (hs : (piece v s).map e = (piece v₀ s).map .inr ++ [.inl 0])
    (ht : (piece v t).map e = .inl 0 :: (piece v₀ t).map .inr) :
    ChordWord.classOf R n (joinWord q v) =
      ChordWord.classOf R n fun d => (joinWord q v₀ d).map (Sum.inr : α → Fin 1 ⊕ α) ++
        ((ChordWord.singleChord c c).word d).map Sum.inl := by
  obtain ⟨-, hQ, hd⟩ := hq.fst_ne_of_pair (isRotated_of_eq_append h)
  have hp : ∀ y : Fin m × Bool, y.1 ≠ s.1 → y.1 ≠ t.1 →
      (piece v y).map e = (piece v₀ y).map .inr := fun y h₁ h₂ => by
    simp only [piece]
    split_ifs <;> simp [hoff _ h₁ h₂, List.map_reverse]
  let W : (Skeleton.strands l).Component → List (Fin 1 ⊕ α) := fun d =>
    (joinWord q v₀ d).map .inr
  let P : List (Fin 1 ⊕ α) := (L₁.flatMap (piece v₀) ++ piece v₀ s).map .inr
  let Q : List (Fin 1 ⊕ α) := (piece v₀ t ++ L₂.flatMap (piece v₀)).map .inr
  have hWc : W (.inr c) = P ++ Q := by
    simp [W, P, Q, joinWord, h, List.append_assoc]
  have hcount : ∀ x,
      ∑ d, (Function.update W (.inr c) (P ++ [.inl 0, .inl 0] ++ Q) d).count x = 2 := by
    intro x
    rw [Finset.sum_congr rfl fun d _ => show
      (Function.update W (.inr c) (P ++ [.inl 0, .inl 0] ++ Q) d).count x =
        (W d).count x + if d = .inr c then ([.inl 0, .inl 0] : List (Fin 1 ⊕ α)).count x else 0 by
      by_cases hdc : d = .inr c
      · subst hdc
        rw [Function.update_self, if_pos rfl, hWc]
        simp only [List.count_append]
        omega
      · rw [Function.update_of_ne hdc, if_neg hdc, add_zero],
      Finset.sum_add_distrib, Finset.sum_ite_eq']
    rcases x with x | x
    · obtain rfl := Subsingleton.elim x 0
      simp [W, List.count_eq_zero]
    · simp [W, List.count_map_of_injective _ _ Sum.inr_injective, count_joinWord hq v₀ x, hv₀ x]
  have hblock := ChordWord.classOf_block_to_end (R := R) W (.inr c) P [.inl 0, .inl 0] Q
    (n := n) (by rw [← Fintype.card_congr e, hn]) (by simp) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      simp) hcount
  refine (ChordWord.classOf_congr e fun d => .of_eq ?_).trans (hblock.trans (congrArg _ ?_))
  · rcases d with d | d
    · exact d.elim0
    by_cases hdc : d = c
    · subst hdc
      rw [Function.update_self]
      simp only [joinWord, Sum.elim_inr, h, List.flatMap_append, List.flatMap_cons, List.map_append,
        hs, ht, List.map_flatMap, P, Q]
      rw [List.flatMap_congr fun y hy =>
          hp y (hQ y (List.mem_append_right _ hy)).1 (hQ y (List.mem_append_right _ hy)).2,
        List.flatMap_congr (l := L₂) fun y hy =>
          hp y (hQ y (List.mem_append_left _ hy)).1 (hQ y (List.mem_append_left _ hy)).2]
      simp
    · rw [Function.update_of_ne (by simpa using hdc)]
      simp only [W, joinWord, Sum.elim_inr, List.map_flatMap]
      exact List.flatMap_congr fun y hy => hp y (hd d hdc y hy).1 (hd d hdc y hy).2
  · funext d
    rcases d with d | d
    · exact d.elim0
    by_cases hdc : d = c
    · subst hdc
      rw [Function.update_self, show (joinWord q v₀ (.inr d)).map Sum.inr = P ++ Q from hWc]
      simp [ChordWord.singleChord]
    · rw [Function.update_of_ne (by simpa using hdc)]
      simp [W, ChordWord.singleChord, hdc]

/-- The chord with both ends on one strand. -/
theorem component_singleChord_self (c : Fin l) :
    GradedCompletion.component 1 (ChordSeries.singleChord (R := R) c c) =
      DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands l) n) 1
        (ChordWord.classOf R 1 (ChordWord.singleChord c c).word) := by
  rw [← ChordSeries.lof_component, ChordSeries.component_singleChord, ChordWord.classOf_word_fin]

/-- The chord at a cap of a joined strand is minus the chord on that strand. -/
theorem join_chord_cap (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    (y : ChordSum R m) :
    join hq (toChordAlgebra (chord a b) * y) =
      -(GradedCompletion.component 1 (ChordSeries.singleChord (R := R) c c) * join hq y) := by
  have hab : a ≠ b := (hq.fst_ne_of_pair (isRotated_of_eq_append h)).1
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine LinearMap.congr_fun (linearMap_eq_zero (join hq ∘ₗ LinearMap.mulLeft R
    (toChordAlgebra (chord a b)) + LinearMap.mulLeft R
      (GradedCompletion.component 1 (ChordSeries.singleChord (R := R) c c)) ∘ₗ join hq)
    fun x W => ?_) y
  have hC := (ChordWord.singleChord (m := m) a b).count_eq_two
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, toChordAlgebra_chord hab, component_singleChord_self,
    lof_classOf_mul (Fintype.card_fin _) (Fintype.card_fin _) hC W.count_eq_two, join_lof,
    join_lof]
  erw [FramedChordSpace.join_classOf hq _ (by simp)
      ((ChordWord.singleChord a b).stack W).count_eq_two,
    FramedChordSpace.join_classOf hq _ (Fintype.card_fin _) W.count_eq_two]
  simp only [joinClass, map_zsmul, mul_smul_comm]
  rw [lof_classOf_mul (Fintype.card_fin _) (Fintype.card_fin _)
      (ChordWord.singleChord c c).count_eq_two fun x => (count_joinWord hq _ x).trans
        (W.count_eq_two x)]
  dsimp only [ChordWord.stack]
  rw [glueSign_append, glueSign_map, glueSign_map,
    glueSign_singleChord_turn (s := (a, true)) (t := (b, false)) hq h rfl,
    join_chord_turn (s := (a, true)) (t := (b, false)) hq h (by simp) _ W.word W.count_eq_two
        (Equiv.refl _)
      (fun r h₁ h₂ => by simp [ChordWord.singleChord, h₁, h₂])
      (by simp [piece, ChordWord.singleChord, hab])
      (by simp [piece, ChordWord.singleChord, hab.symm]),
    mul_neg, mul_one, neg_smul, neg_add_cancel]

end ChordSum

namespace ChordSeries

open Gluing

variable {q : Fin l → List (Fin m × Bool)} {c : Fin l} {L₁ L₂ : List (Fin m × Bool)}
  {a a' b b' : Fin m} {N : Submodule R (HorizontalChordAlgebra R m)}
  {x y : gradedCompletion (degree R m)}

/-- The parts of a joined series in the algebra of chord diagrams. -/
theorem gradedComponent_join (hq : IsGluing q) (X : ChordSeries R m) (n : ℕ) :
    GradedCompletion.component n (join hq X) = ChordSum.join hq
        (GradedCompletion.component n X) := by
  rw [← lof_component, component_join, ← lof_component X n, ChordSum.join_lof]

variable {k₀ : ℕ} {ι : Fin k₀ ↪ Fin m}

/-- Series congruent modulo relations that join to zero below a series on some of the strands
join to the same series below it. -/
theorem join_congrMod_top (hq : IsGluing q)
    (hN : ∀ z ∈ N, ∀ (j : ℕ) (U : ChordWord (Skeleton.strands k₀) (Fin j)) (w : ChordSum R m),
      ChordSum.join hq (DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) j
        (ChordWord.classOf R j (U.extendStrands ι).word) * toChordAlgebra z * w) = 0)
    (h : CongrMod N x y) (u : ChordSeries R k₀) (Z : ChordSeries R m) :
    join hq (extendStrands ι u * toChordSeries x * Z) =
      join hq (extendStrands ι u * toChordSeries y * Z) := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_join, gradedComponent_join, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, Finset.sum_mul,
    Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, toChordSeries, GradedCompletion.component_map,
    GradedCompletion.component_map, ← map_sub, ← lof_component (extendStrands ι u),
    component_extendStrands]
  induction component R k₀ r.1 u using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨U, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
      ← ChordWord.classOf_word_fin]
    exact hN _ (h _) _ U _
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, add_mul, add_mul, map_add, hx, hy, add_zero]
  | smul r x hx => rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, hx, smul_zero]

/-- The antipodes of series congruent modulo relations whose antipodes join to zero above a series
on some of the strands join to the same series above it. -/
theorem join_congrMod_bottom (hq : IsGluing q)
    (hN : ∀ z ∈ N, ∀ (j : ℕ) (U : ChordWord (Skeleton.strands k₀) (Fin j)) (w : ChordSum R m),
      ChordSum.join hq (w * toChordAlgebra (antipode z) *
        DirectSum.lof R ℕ (fun n => FramedChordSpace R (Skeleton.strands m) n) j
          (ChordWord.classOf R j (U.extendStrands ι).word)) = 0)
    (h : CongrMod N x y) (Z : ChordSeries R m) (u : ChordSeries R k₀) :
    join hq (Z * toChordSeries (antipodeSeries x) * extendStrands ι u) =
      join hq (Z * toChordSeries (antipodeSeries y) * extendStrands ι u) := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_join, gradedComponent_join, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, Finset.sum_mul,
    Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, toChordSeries, GradedCompletion.component_map,
    GradedCompletion.component_map, ← map_sub, component_antipodeSeries, component_antipodeSeries,
    ← map_sub, ← lof_component (extendStrands ι u), component_extendStrands]
  induction component R k₀ p.2 u using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨U, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
      ← ChordWord.classOf_word_fin]
    exact hN _ (h _) _ U _
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, mul_add, map_add, hx, hy, add_zero]
  | smul r x hx => rw [map_smul, map_smul, mul_smul_comm, map_smul, hx, smul_zero]

omit [CommRing R] in
/-- A moved diagram has no ends off the image. -/
theorem extendStrands_word_eq_nil {j : ℕ} (U : ChordWord (Skeleton.strands k₀) (Fin j))
    (ha : ∀ s, ι s ≠ a) : (U.extendStrands ι).word (.inr a) = [] := by
  simp [ChordWord.extendStrands, ChordWord.extendWord, ha]

/-- Series congruent modulo slides over a cap of a joined strand join to the same series below
any series that avoids the cap. -/
theorem join_capCongr (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    (ha : ∀ s, ι s ≠ a) (hb : ∀ s, ι s ≠ b) (hxy : CongrMod (slideSubmodule a b) x y)
    (u : ChordSeries R k₀) (Z : ChordSeries R m) :
    join hq (extendStrands ι u * toChordSeries x * Z) =
      join hq (extendStrands ι u * toChordSeries y * Z) :=
  join_congrMod_top hq (fun _ hz _ U w => ChordSum.join_slide_mul hq h _
    (extendStrands_word_eq_nil U ha) (extendStrands_word_eq_nil U hb) hz w) hxy u Z

/-- Series congruent modulo slides have antipodes that join to the same series at a cup, above
any series that avoids the cup. -/
theorem join_cupCongr (hq : IsGluing q) (h : q c = L₁ ++ (a, false) :: (b, true) :: L₂)
    (ha : ∀ s, ι s ≠ a) (hb : ∀ s, ι s ≠ b) (hxy : CongrMod (slideSubmodule a b) x y)
    (Z : ChordSeries R m) (u : ChordSeries R k₀) :
    join hq (Z * toChordSeries (antipodeSeries x) * extendStrands ι u) =
      join hq (Z * toChordSeries (antipodeSeries y) * extendStrands ι u) :=
  join_congrMod_bottom hq (fun _ hz _ U w => ChordSum.join_mul_antipode_slide hq h _
    (extendStrands_word_eq_nil U ha) (extendStrands_word_eq_nil U hb) hz w) hxy Z u

variable {c' : Fin l} {L₁' L₂' : List (Fin m × Bool)}

/-- Series congruent modulo slides over two caps join to the same series. -/
theorem join_capCongr₂ (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (a', false) :: L₂)
    (h' : q c' = L₁' ++ (b, true) :: (b', false) :: L₂')
    (hι : ∀ s, (ι s ≠ a ∧ ι s ≠ a') ∧ ι s ≠ b ∧ ι s ≠ b')
    (hxy : CongrMod (slideSubmodule a a' ⊔ slideSubmodule b b') x y) (u : ChordSeries R k₀)
    (Z : ChordSeries R m) :
    join hq (extendStrands ι u * toChordSeries x * Z) =
      join hq (extendStrands ι u * toChordSeries y * Z) := by
  refine join_congrMod_top hq (fun z hz _ U w => ?_) hxy u Z
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, mul_add, add_mul, map_add,
    ChordSum.join_slide_mul hq h _ (extendStrands_word_eq_nil U fun s => (hι s).1.1)
      (extendStrands_word_eq_nil U fun s => (hι s).1.2) hv,
    ChordSum.join_slide_mul hq h' _ (extendStrands_word_eq_nil U fun s => (hι s).2.1)
      (extendStrands_word_eq_nil U fun s => (hι s).2.2) hv', add_zero]

/-- Series congruent modulo slides have antipodes that join to the same series at two cups. -/
theorem join_cupCongr₂ (hq : IsGluing q) (h : q c = L₁ ++ (a, false) :: (a', true) :: L₂)
    (h' : q c' = L₁' ++ (b, false) :: (b', true) :: L₂')
    (hι : ∀ s, (ι s ≠ a ∧ ι s ≠ a') ∧ ι s ≠ b ∧ ι s ≠ b')
    (hxy : CongrMod (slideSubmodule a a' ⊔ slideSubmodule b b') x y) (Z : ChordSeries R m)
    (u : ChordSeries R k₀) :
    join hq (Z * toChordSeries (antipodeSeries x) * extendStrands ι u) =
      join hq (Z * toChordSeries (antipodeSeries y) * extendStrands ι u) := by
  refine join_congrMod_bottom hq (fun z hz _ U w => ?_) hxy Z u
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, map_add, mul_add, add_mul, map_add,
    ChordSum.join_mul_antipode_slide hq h _ (extendStrands_word_eq_nil U fun s => (hι s).1.1)
      (extendStrands_word_eq_nil U fun s => (hι s).1.2) hv,
    ChordSum.join_mul_antipode_slide hq h' _ (extendStrands_word_eq_nil U fun s => (hι s).2.1)
      (extendStrands_word_eq_nil U fun s => (hι s).2.2) hv', add_zero]

/-- A capped pair drops out of an associator below a series that avoids it. -/
theorem join_assoc_erase_cap (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    (ha : ∀ s, ι s ≠ a) (hb : ∀ s, ι s ≠ b) (Φ : FreeSeries R (Fin 2))
    {A B C A' B' C' : Finset (Fin m)}
    (hA : ∀ k ∈ avoiding a b, (k ∈ A' ↔ k ∈ A) ∧ (k ∈ B' ↔ k ∈ B) ∧ (k ∈ C' ↔ k ∈ C))
    (hblock : blockMap A B C a = blockMap A B C b) (ha' : a ∉ A' ∧ a ∉ B' ∧ a ∉ C')
    (hb' : b ∉ A' ∧ b ∉ B' ∧ b ∉ C') (u : ChordSeries R k₀) (Z : ChordSeries R m) :
    join hq (extendStrands ι u * toChordSeries (assoc A B C Φ) * Z) =
      join hq (extendStrands ι u * toChordSeries (assoc A' B' C' Φ) * Z) :=
  join_capCongr hq h ha hb
    (congrMod_assoc_erase Φ (hq.fst_ne_of_pair (isRotated_of_eq_append h)).1 hA hblock ha' hb') u Z

/-- A pair at a cup drops out of an associator above a series that avoids it. -/
theorem join_assoc_erase_cup [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
    (hq : IsGluing q) (h : q c = L₁ ++ (a, false) :: (b, true) :: L₂)
    (ha : ∀ s, ι s ≠ a) (hb : ∀ s, ι s ≠ b) {A B C A' B' C' : Finset (Fin m)}
    (hA : ∀ k ∈ avoiding a b, (k ∈ A' ↔ k ∈ A) ∧ (k ∈ B' ↔ k ∈ B) ∧ (k ∈ C' ↔ k ∈ C))
    (hblock : blockMap C B A a = blockMap C B A b) (ha' : a ∉ A' ∧ a ∉ B' ∧ a ∉ C')
    (hb' : b ∉ A' ∧ b ∉ B' ∧ b ∉ C') (hd : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hd' : Disjoint A' B' ∧ Disjoint A' C' ∧ Disjoint B' C')
    (Z : ChordSeries R m) (u : ChordSeries R k₀) :
    join hq (Z * toChordSeries (assoc A B C Φ) * extendStrands ι u) =
      join hq (Z * toChordSeries (assoc A' B' C' Φ) * extendStrands ι u) := by
  have h' := join_cupCongr hq h ha hb (congrMod_assoc_erase (R := R) Φ
    (hq.fst_ne_of_pair (isRotated_of_eq_append h)).1 (A := C) (B := B) (C := A) (A' := C')
    (B' := B') (C' := A') (fun k hk => ⟨(hA k hk).2.2, (hA k hk).2.1, (hA k hk).1⟩) hblock
    ⟨ha'.2.2, ha'.2.1, ha'.1⟩ ⟨hb'.2.2, hb'.2.1, hb'.1⟩) Z u
  rwa [antipodeSeries_assoc hΦ hd.2.2.symm hd.2.1.symm hd.1.symm,
    antipodeSeries_assoc hΦ hd'.2.2.symm hd'.2.1.symm hd'.1.symm] at h'

/-- The chord at a cap becomes minus the chord on the joined strand. -/
theorem join_chord_cap (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    (Z : ChordSeries R m) :
    join hq (singleChord a b * Z) = -(singleChord c c * join hq Z) := by
  have hab : a ≠ b := (hq.fst_ne_of_pair (isRotated_of_eq_append h)).1
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_join, map_neg, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [gradedComponent_join]
  by_cases hp : p.1 = 1
  · have e : GradedCompletion.component 1 (singleChord (R := R) a b) =
        toChordAlgebra (chord a b) := by
      rw [ChordSum.toChordAlgebra_chord hab, ← lof_component, component_singleChord,
        ChordWord.classOf_word_fin]
    rw [hp, e]
    exact ChordSum.join_chord_cap hq h _
  · simp only [← lof_component (singleChord (R := R) a b),
      ← lof_component (singleChord (R := R) c c), component_singleChord_of_ne _ _ hp, map_zero,
      zero_mul, neg_zero]

/-- The parts of an evaluated power series times a series. -/
theorem component_evalSeries_mul (u : ChordSeries R m) (hu : GradedCompletion.component 0 u = 0)
    (f : PowerSeries R) (Z : ChordSeries R m) (n : ℕ) :
    GradedCompletion.component n (GradedCompletion.evalSeries u hu f * Z) =
      ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i f • GradedCompletion.component n (u ^ i * Z) := by
  simp only [GradedCompletion.component_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [GradedCompletion.component_evalSeries, Finset.sum_mul]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _)
  rw [Finset.mem_range, not_lt] at hi
  rw [GradedCompletion.pow_mem_degreeGE hu i p.1 (by omega)]
  exact (congrArg (· * _) (smul_zero _)).trans (zero_mul _)

/-- A power series of the chord at a cap becomes that series of minus the chord on the joined
strand. -/
theorem join_evalSeries_cap (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    (r : R) {u : ChordSeries R m} (hu : GradedCompletion.component 0 u = 0)
    (hu' : u = r • singleChord a b) {v : ChordSeries R l}
    (hv : GradedCompletion.component 0 v = 0) (hv' : v = (-r) • singleChord c c)
    (f : PowerSeries R) (Z : ChordSeries R m) :
    join hq (GradedCompletion.evalSeries u hu f * Z) =
      GradedCompletion.evalSeries v hv f * join hq Z := by
  have hpow : ∀ i, join hq (u ^ i * Z) = v ^ i * join hq Z := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc, ← ih, hu', hv', smul_mul_assoc, map_smul,
        join_chord_cap hq h, smul_mul_assoc, neg_smul, smul_neg, ← hu']
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_join, component_evalSeries_mul, component_evalSeries_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← gradedComponent_join, hpow]

variable {p : Fin k → List (Fin m × Bool)}

/-- Series with the same joining at a turn of a gluing glue to the same diagrams. -/
theorem glue_eq_of_join_foldTurn (hp : IsGluing p) {d : Fin k} {s t : Fin m × Bool}
    {Q : List (Fin m × Bool)} (hd : p d ~r s :: t :: Q) {X Y : ChordSeries R m}
    (h : join (isGluing_foldTurn (hp.fst_ne_of_pair hd).1) X =
      join (isGluing_foldTurn (hp.fst_ne_of_pair hd).1) Y) (n : ℕ) :
    FramedChordSpace.glue hp (component R m n X) = FramedChordSpace.glue hp
        (component R m n Y) := by
  obtain ⟨hne, hQ, he⟩ := hp.fst_ne_of_pair hd
  let p₀ : Fin k → List (Fin m × Bool) :=
    Function.update p d ((s.1, true) :: (t.1, true) :: Q)
  have hp₀ : IsGluing p₀ := fun r => by
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (hp r)
    by_cases hed : e = d
    · subst hed
      rw [(hd.perm.map Prod.fst).count_eq]
      simp [p₀]
    · simp [p₀, hed]
  have hy : ∀ y : Fin m × Bool, y.1 ≠ s.1 → y.1 ≠ t.1 → substPieces (foldTurn s t) y = [y] := by
    rintro ⟨y, _ | _⟩ h₁ h₂ <;> simp [substPieces, foldTurn, h₁, h₂]
  have hcomp : ∀ e, Gluing.comp p₀ (foldTurn s t) e ~r p e := fun e => by
    by_cases hed : e = d
    · subst hed
      refine List.IsRotated.trans ⟨0, (List.rotate_zero _).trans ?_⟩ hd.symm
      simp only [Gluing.comp, p₀, Function.update_self, List.flatMap_cons]
      rw [List.flatMap_congr fun y hy' => hy y (hQ y hy').1 (hQ y hy').2, List.flatMap_singleton']
      simp [substPieces, foldTurn, hne.symm]
    · refine ⟨0, (List.rotate_zero _).trans ?_⟩
      simp only [Gluing.comp, p₀, Function.update_of_ne hed]
      rw [List.flatMap_congr fun y hy' => hy y (he e hed y hy').1 (he e hed y hy').2,
        List.flatMap_singleton']
  have key : ∀ x : FramedChordSpace R (Skeleton.strands m) n, FramedChordSpace.glue hp x =
      FramedChordSpace.glue hp₀ (FramedChordSpace.join (isGluing_foldTurn hne) x) := fun x =>
    (FramedChordSpace.glue_eq_of_forall_isRotated (hp₀.comp (isGluing_foldTurn hne)) hp hcomp
      x).symm.trans (FramedChordSpace.glue_join hp₀ _ x).symm
  rw [key, key, ← component_join, h, component_join]

end ChordSeries

end Canon.FiniteType

end
