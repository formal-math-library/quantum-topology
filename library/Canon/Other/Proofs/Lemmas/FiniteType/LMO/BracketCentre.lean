import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ChordAbelianisation

/-!
# Commutators of chords are central up to two brackets

A commutator of two chords that share a strand is one bracket on that strand, and carrying a
third chord past it exchanges it with ends of chords on other strands, which makes a second
bracket. So horizontal sums with abelian image zero commute with all others up to two brackets.

## Main results

* `Canon.FiniteType.commutator_mem_bracketPart_two`.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord BracketWord HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A chord as the alternating sum of no brackets. -/
theorem ofDiagram_singleChord_eq_bracketSum (x y : Fin m) :
    FramedChordSpace.ofDiagram R (ChordDiagram.mk (ChordWord.singleChord x y)) =
      bracketSum R 1 (β := Fin 0) fun s => ((ChordWord.singleChord x y).word s).map Sum.inl := by
  rw [bracketSum, Fintype.sum_unique, ← classOf_word_fin]
  have h : ∀ (t : Fin 0 → Bool) (l : List (Fin 1)),
      expand t (l.map Sum.inl : List (Fin 1 ⊕ Fin 0 × Fin 1 × Fin 1)) = l := fun t l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [expand, ih]
  simp [BracketWord.sign, h]

/-- A chord off the centre of a commutator of chords commutes with it up to two brackets. -/
theorem commutator_singleChord_mem_bracketPart {a b c x y : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hxy : x ≠ y) (hxc : x ≠ c) (hyc : y ≠ c) :
    (horizontalChord (R := R) c a * horizontalChord c b -
        horizontalChord c b * horizontalChord c a) * horizontalChord x y -
      horizontalChord x y * (horizontalChord c a * horizontalChord c b -
        horizontalChord c b * horizontalChord c a) ∈ bracketPart R m 2 := by
  rw [singleChord_commutator_eq hac.symm hbc.symm hab, horizontalChord_eq_lof hxy,
    ofDiagram_singleChord_eq_bracketSum]
  set L := centreWord c a b
  set H : (Skeleton.strands m).Component → List (Fin 1 ⊕ Fin 0 × Fin 1 × Fin 1) :=
    fun s => ((ChordWord.singleChord x y).word s).map Sum.inl
  simp only [DirectSum.lof_eq_of, DirectSum.of_mul_of]
  show DirectSum.of _ 3 (FramedChordSpace.stack (bracketSum R 2 L) (bracketSum R 1 H)) -
    DirectSum.of _ 3 (FramedChordSpace.stack (bracketSum R 1 H) (bracketSum R 2 L)) ∈ _
  rw [← map_sub, stack_bracketSum, stack_bracketSum,
    ← bracketSum_mapWord (Equiv.sumComm (Fin 1) (Fin 2)) (Equiv.sumComm (Fin 0) (Fin 1))
      (stackWord H L)]
  refine lof_mem_bracketPart ?_
  set A := stackWord L H
  set B : (Skeleton.strands m).Component →
      List ((Fin 2 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 0) × (Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1)) := fun s =>
    mapWord (Equiv.sumComm (Fin 1) (Fin 2)) (Equiv.sumComm (Fin 0) (Fin 1)) (stackWord H L s)
  have hA : ∀ e, ∑ s, @List.count _ instBEqOfDecidableEq e (names (A s)) = 1 :=
    count_names_stackWord (count_names_centreWord c a b) fun e => e.elim0
  have hH : ∀ s, H (.inr s) = [] ∨ H (.inr s) = [.inl 0] := fun s => by
    by_cases h1 : s = x
    · exact .inr (by subst h1; simp [H, ChordWord.singleChord, hxy])
    by_cases h2 : s = y
    · exact .inr (by subst h2; simp [H, ChordWord.singleChord, h1])
    exact .inl (by simp [H, ChordWord.singleChord, h1, h2])
  have hL : ∀ s, s ≠ c → L (.inr s) = [] ∨ ∃ p, L (.inr s) = [.inl p] := fun s h => by
    simp only [L, centreWord, Sum.elim_inr, if_neg h]
    split_ifs <;> simp
  have hnames : ∀ s, names (B s) = names (A s) := fun s => by
    have h0 : ∀ w : List (Fin 1), names (w.map Sum.inl : List (Fin 1 ⊕ Fin 0 × Fin 1 × Fin 1)) =
        [] := fun w => by induction w <;> simp [names, *]
    simp [A, B, H, stackWord, names_append, names_mapWord, h0, List.map_map, Function.comp_def]
  have step : ∀ (w : (Skeleton.strands m).Component → List ((Fin 2 ⊕ Fin 1) ⊕
      (Fin 1 ⊕ Fin 0) × (Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1))) (s : Fin m), s ≠ c →
      (∀ s, w s = A s ∨ w s = B s) → w (.inr s) = A (.inr s) →
      bracketSum R 3 w - bracketSum R 3 (Function.update w (.inr s) (B (.inr s))) ∈
        bracketSpan R (Skeleton.strands m) 2 3 := fun w s hs hw hws => by
    by_cases hAB : A (.inr s) = B (.inr s)
    · rw [← hAB, ← hws, Function.update_eq_self, sub_self]
      exact zero_mem _
    rcases hH s with hh | hh
    · exact absurd (by simp [A, B, stackWord, hh, mapWord]) hAB
    rcases hL s hs with hl | ⟨p, hl⟩
    · exact absurd (by simp [A, B, stackWord, hh, hl, mapWord]) hAB
    rw [show B (.inr s) = [] ++ .inl (.inl p) :: .inl (.inr 0) :: [] by
      simp [B, stackWord, hh, hl, mapWord]]
    exact bracketSum_sub_swap_mem w (.inr s) (l := []) (l' := [])
      (by simp [hws, A, stackWord, hh, hl, mapWord]) (by simp) (by simp) fun e => by
        simpa only [show ∀ i, names (w i) = names (A i) from fun i =>
          (hw i).elim (congrArg _) fun h => (congrArg _ h).trans (hnames i)] using hA e
  set A₁ := Function.update A (.inr a) (B (.inr a))
  have hA₁ : ∀ s, A₁ s = A s ∨ A₁ s = B s := fun s => by
    rcases eq_or_ne s (.inr a) with rfl | h
    · exact .inr (by simp [A₁])
    · exact .inl (by simp [A₁, h])
  have hB : B = Function.update A₁ (.inr b) (B (.inr b)) := funext fun s => by
    rcases s with e | s
    · exact e.elim0
    rcases eq_or_ne s b with rfl | hb
    · simp
    rcases eq_or_ne s a with rfl | ha
    · simp [A₁, hb]
    rw [Function.update_of_ne (by simpa using hb)]
    simp only [A₁]
    rw [Function.update_of_ne (by simpa using ha)]
    rcases eq_or_ne s c with rfl | hc
    · simp [A, B, L, H, stackWord, centreWord, ChordWord.singleChord, hxc.symm, hyc.symm, mapWord]
    · simp [A, B, L, H, stackWord, centreWord, ChordWord.singleChord, hc, ha, hb, mapWord,
        Function.comp_def]
  rw [hB, ← sub_add_sub_cancel _ (bracketSum R 3 A₁)]
  exact add_mem (step A a hac (fun s => .inl rfl) rfl)
    (step A₁ b hbc hA₁ (by simp [A₁, hab.symm]))

/-- A commutator of two chords commutes with every chord up to two brackets. -/
theorem horizontalChord_commutator_commutator_mem (i j k l x y : Fin m) :
    (horizontalChord (R := R) i j * horizontalChord k l -
        horizontalChord k l * horizontalChord i j) * horizontalChord x y -
      horizontalChord x y * (horizontalChord i j * horizontalChord k l -
        horizontalChord k l * horizontalChord i j) ∈ bracketPart R m 2 := by
  have hF := isInfinitesimalBraidFamily_horizontalChord (R := R) (m := m)
  rcases eq_or_ne x y with rfl | hxy
  · simp [hF.diag]
  -- the commutator of chords at `c` is that of chords at either of the other two strands
  let T : Fin m → Fin m → Fin m → ChordSum R m := fun c a b =>
    horizontalChord c a * horizontalChord c b - horizontalChord c b * horizontalChord c a
  have hcyc : ∀ {a b c : Fin m}, a ≠ b → a ≠ c → b ≠ c → T c a b = T a b c :=
    fun {a b c} hab hac hbc => by
    have h := (hF.fourTerm hac hab hbc.symm).eq
    simp only [mul_add, add_mul] at h
    simp only [T, hF.symm c a]
    rw [sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans h
  have main : ∀ {a b c : Fin m}, a ≠ b → a ≠ c → b ≠ c →
      T c a b * horizontalChord x y - horizontalChord x y * T c a b ∈ bracketPart R m 2 := by
    intro a b c hab hac hbc
    by_cases hc : x ≠ c ∧ y ≠ c
    · exact commutator_singleChord_mem_bracketPart hab hac hbc hxy hc.1 hc.2
    by_cases ha : x ≠ a ∧ y ≠ a
    · rw [hcyc hab hac hbc]
      exact commutator_singleChord_mem_bracketPart hbc hab.symm hac.symm hxy ha.1 ha.2
    have hb : x ≠ b ∧ y ≠ b := by
      rw [not_and_or, not_not, not_not] at hc ha
      rcases hc with rfl | rfl <;> rcases ha with rfl | rfl <;>
        first | exact absurd rfl hac | exact ⟨hbc.symm, hab⟩ | exact ⟨hab, hbc.symm⟩
    rw [hcyc hab hac hbc, hcyc hbc hab.symm hac.symm]
    exact commutator_singleChord_mem_bracketPart hac.symm hbc.symm hab hxy hb.1 hb.2
  rcases eq_or_ne i j with rfl | hij
  · simp [hF.diag]
  rcases eq_or_ne k l with rfl | hkl
  · simp [hF.diag]
  by_cases hik : i = k
  · subst hik
    rcases eq_or_ne j l with rfl | hjl
    · simp
    exact main hjl hij.symm hkl.symm
  by_cases hil : i = l
  · subst hil
    rw [hF.symm k i]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    exact main hjk hij.symm hkl
  by_cases hjk : j = k
  · subst hjk
    rw [hF.symm i j]
    exact main hil hij hkl.symm
  by_cases hjl : j = l
  · subst hjl
    rw [hF.symm i j, hF.symm k j]
    exact main hik hij hkl
  rw [(hF.disjoint hij hkl hik hil hjk hjl).eq, sub_self]
  simp

/-- A horizontal sum with abelian image zero commutes with all others up to two brackets. -/
theorem commutator_mem_bracketPart_two {u : HorizontalChordAlgebra R m} (hu : abelianHom u = 0)
    (w : HorizontalChordAlgebra R m) :
    toChordAlgebra (u * w - w * u) ∈ bracketPart R m 2 := by
  let K : Submodule R (HorizontalChordAlgebra R m) :=
    { carrier := {a | toChordAlgebra a ∈ bracketPart R m 1 ∧
        ∀ b, toChordAlgebra (a * b - b * a) ∈ bracketPart R m 2}
      add_mem' := fun {p q} hp hq => ⟨by rw [map_add]; exact add_mem hp.1 hq.1, fun b => by
        rw [add_mul, mul_add, add_sub_add_comm, map_add]
        exact add_mem (hp.2 b) (hq.2 b)⟩
      zero_mem' := ⟨by simp, fun b => by simp⟩
      smul_mem' := fun r p hp => ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hp.1, fun b => by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]
        exact Submodule.smul_mem _ r (hp.2 b)⟩ }
  have h1 : ∀ p q : HorizontalChordAlgebra R m,
      toChordAlgebra (p * q - q * p) ∈ bracketPart R m 1 := fun p q =>
    toChordAlgebra_mem_bracketPart_one (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])
  refine (mem_of_abelianHom_eq_zero (M := K) (fun p q hq => ?_) (fun p q hq => ?_)
    (fun i j k l => ?_) hu).2 w
  · refine ⟨by rw [map_mul]; exact mul_mem_bracketPart_left _ hq.1, fun b => ?_⟩
    rw [show p * q * b - b * (p * q) = p * (q * b - b * q) + (p * b - b * p) * q by
      simp only [mul_sub, sub_mul, mul_assoc]; abel,
      map_add, map_mul, map_mul]
    exact add_mem (mul_mem_bracketPart_left _ (hq.2 b))
      (by simpa using mul_mem_bracketPart (h1 p b) hq.1)
  · refine ⟨by rw [map_mul]; exact mul_mem_bracketPart_right _ hq.1, fun b => ?_⟩
    rw [show q * p * b - b * (q * p) = (q * b - b * q) * p + q * (p * b - b * p) by
      simp only [mul_sub, sub_mul, mul_assoc]; abel,
      map_add, map_mul, map_mul]
    exact add_mem (mul_mem_bracketPart_right _ (hq.2 b))
      (by simpa using mul_mem_bracketPart hq.1 (h1 p b))
  · refine ⟨h1 _ _, fun b => ?_⟩
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R _ b
    induction b using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.commutes, sub_self, map_zero]
      exact zero_mem _
    | grade1 q =>
      show toChordAlgebra (_ * chord q.1 q.2 - chord q.1 q.2 * _) ∈ _
      simpa [toChordAlgebra, map_sub, map_mul] using
        horizontalChord_commutator_commutator_mem (R := R) i j k l q.1 q.2
    | add p q hp hq =>
      rw [map_add, mul_add, add_mul, add_sub_add_comm, map_add]
      exact add_mem hp hq
    | mul p q hp hq =>
      rw [map_mul]
      generalize RingQuot.mkAlgHom R (InfinitesimalBraidRel R m) p = p' at hp ⊢
      generalize RingQuot.mkAlgHom R (InfinitesimalBraidRel R m) q = q' at hq ⊢
      set c : HorizontalChordAlgebra R m := chord i j * chord k l - chord k l * chord i j
      have key : ∀ p' q' : HorizontalChordAlgebra R m, c * (p' * q') - p' * q' * c =
          (c * p' - p' * c) * q' + p' * (c * q' - q' * c) := fun p' q' => by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
      rw [key, map_add, map_mul, map_mul]
      exact add_mem (mul_mem_bracketPart_right _ hp) (mul_mem_bracketPart_left _ hq)

end Canon.FiniteType
