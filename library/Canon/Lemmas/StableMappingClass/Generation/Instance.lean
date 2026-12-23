/-
Diagrams as instances of symbolic diagrams.
-/
import Canon.Lemmas.StableMappingClass.Generation.Check
import Canon.Lemmas.StableMappingClass.Generation.Nondegenerate

/-!
# Instances of symbolic diagrams

A map of the codes to words, sending the first `n` codes to single letters of chosen chords and
the other codes to words free of these chords, turns a symbolic diagram into a diagram.  Every
diagram with `n` chosen chords is an instance of one of the finitely many canonical ones, and its
cuts at chosen chords come from cuts of that symbolic diagram.

## Main results

* `StableMappingClass.Generation.exists_instance`
* `StableMappingClass.Generation.IsInstance.exists_cut`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {ι G : Type*}

/-- The word of a code. -/
def instLetter (σ : ℕ → List (ι × Bool)) (c : ℕ × Bool) : List (ι × Bool) :=
  bif c.2 then σ c.1 else invRev (σ c.1)

/-- The instance of a symbolic word. -/
def instWord (σ : ℕ → List (ι × Bool)) (S : List (ℕ × Bool)) : List (ι × Bool) :=
  S.flatMap (instLetter σ)

/-- The letter of a chord code. -/
def chordLetter (χ : ℕ → ι × Bool) (c : ℕ × Bool) : ι × Bool :=
  bif c.2 then χ c.1 else flipLetter (χ c.1)

section Basic

variable (σ : ℕ → List (ι × Bool))

/-- The instance of the empty word. -/
@[simp] theorem instWord_nil : instWord σ [] = [] := rfl

/-- The instance of a word with a first code. -/
@[simp] theorem instWord_cons (c : ℕ × Bool) (S : List (ℕ × Bool)) :
    instWord σ (c :: S) = instLetter σ c ++ instWord σ S := rfl

/-- The instance of a concatenation. -/
@[simp] theorem instWord_append (S T : List (ℕ × Bool)) :
    instWord σ (S ++ T) = instWord σ S ++ instWord σ T := List.flatMap_append

/-- The values of an instance. -/
theorem wordValue_instWord [Group G] (f : ι → G) (S : List (ℕ × Bool)) :
    wordValue f (instWord σ S) = wordValue (fun k => wordValue f (σ k)) S := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    rw [instWord_cons, wordValue_append, ih, wordValue_cons]
    congr 1
    rcases c with ⟨k, b⟩
    cases b
    · simp only [instLetter, letterValue, cond_false]
      induction σ k with
      | nil => simp [invRev]
      | cons x L ihL =>
        have h : invRev (x :: L) = invRev L ++ [flipLetter x] := by simp [invRev, flipLetter]
        rw [h, wordValue_append, ihL]
        simp
    · rfl

end Basic

/-- The letter of the inverse code is the inverse letter. -/
theorem chordLetter_flip (χ : ℕ → ι × Bool) (c : ℕ × Bool) :
    chordLetter χ (flipLetter c) = flipLetter (chordLetter χ c) := by
  rcases c with ⟨k, b⟩
  cases b
  · show χ k = flipLetter (flipLetter (χ k))
    rw [flipLetter_flipLetter]
  · rfl

/-- The data of an instance: `p` picks the chosen chords, which are the codes below `n`. -/
structure IsInstance (p : ι → Prop) (n : ℕ) (χ : ℕ → ι × Bool) (σ : ℕ → List (ι × Bool))
    (S : List (ℕ × Bool)) : Prop where
  /-- Chord codes become letters. -/
  chord_eq : ∀ k < n, σ k = [χ k]
  /-- These letters belong to chosen chords. -/
  chord_mem : ∀ k < n, p (χ k).1
  /-- The other codes become words without them. -/
  segment : ∀ k, n ≤ k → ∀ z ∈ σ k, ¬p z.1
  /-- Chord codes occur with their inverses. -/
  closed : ∀ c ∈ S, c.1 < n → flipLetter c ∈ S
  /-- The instance has different letters. -/
  nodup : (instWord σ S).Nodup

namespace IsInstance

variable {p : ι → Prop} {n : ℕ} {χ : ℕ → ι × Bool} {σ : ℕ → List (ι × Bool)}
  {S : List (ℕ × Bool)} (h : IsInstance p n χ σ S)
include h

/-- A chord code becomes its letter. -/
theorem instLetter_chord {c : ℕ × Bool} (hc : c.1 < n) :
    instLetter σ c = [chordLetter χ c] := by
  rcases c with ⟨k, b⟩
  cases b <;> simp [instLetter, chordLetter, h.chord_eq k hc, invRev, flipLetter]

/-- The instance of a code with a chosen chord in it is the code of a chord. -/
theorem lt_of_mem {c : ℕ × Bool} {z : ι × Bool} (hz : z ∈ instLetter σ c) (hp : p z.1) :
    c.1 < n := by
  by_contra hc
  rcases c with ⟨k, b⟩
  cases b
  · simp only [instLetter, cond_false, invRev, List.mem_reverse, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact h.segment k (not_lt.1 hc) y hy hp
  · exact h.segment k (not_lt.1 hc) z hz hp

/-- A splitting of the instance at a chosen chord comes from a splitting of the symbolic word. -/
theorem exists_split {S₀ : List (ℕ × Bool)} (hS₀ : (instWord σ S₀).Nodup)
    {P Q : List (ι × Bool)} {z : ι × Bool} (he : instWord σ S₀ = P ++ z :: Q) (hp : p z.1) :
    ∃ A c B, S₀ = A ++ c :: B ∧ c.1 < n ∧ chordLetter χ c = z ∧
      instWord σ A = P ∧ instWord σ B = Q := by
  have hz : z ∈ instWord σ S₀ := he ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.1 hz
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
  have hcn := h.lt_of_mem hzc hp
  rw [h.instLetter_chord hcn, List.mem_singleton] at hzc
  rw [instWord_append, instWord_cons, h.instLetter_chord hcn, ← hzc, List.singleton_append]
    at he hS₀
  obtain ⟨h₁, h₂⟩ := eq_of_append_cons_eq hS₀ he
  exact ⟨A, c, B, rfl, hcn, hzc.symm, h₁, h₂⟩

/-- Two chord codes of the word with one letter are equal. -/
theorem chord_injective {c d : ℕ × Bool} (hc : c ∈ S) (hd : d ∈ S) (hcn : c.1 < n) (hdn : d.1 < n)
    (he : chordLetter χ c = chordLetter χ d) : c = d := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
  by_contra hne
  have hd' : d ∈ A ++ B := by
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    rcases hd with hd | hd | hd
    exacts [.inl hd, absurd hd.symm hne, .inr hd]
  have hz : chordLetter χ c ∈ instWord σ (A ++ B) :=
    List.mem_flatMap.2 ⟨d, hd', by rw [h.instLetter_chord hdn, he]; simp⟩
  have hperm : (instWord σ (A ++ c :: B)).Perm (chordLetter χ c :: instWord σ (A ++ B)) := by
    rw [instWord_append, instWord_cons, h.instLetter_chord hcn, List.singleton_append,
      instWord_append]
    exact List.perm_middle
  exact (List.nodup_cons.1 (hperm.nodup_iff.1 h.nodup)).1 hz

/-- The instance of a cut at two chord codes. -/
def instCut (χ : ℕ → ι × Bool) (σ : ℕ → List (ι × Bool)) (e : Cut ℕ) : Cut ι :=
  ⟨chordLetter χ e.x, chordLetter χ e.y, instWord σ e.P, instWord σ e.A, instWord σ e.B,
    instWord σ e.C, instWord σ e.D⟩

/-- The word of the instance of a cut. -/
theorem word_instCut {e : Cut ℕ} (he : IsChordCut n e) :
    (instCut χ σ e).word = instWord σ e.word := by
  simp [Cut.word, instCut, h.instLetter_chord he.1, h.instLetter_chord he.2,
    h.instLetter_chord (c := flipLetter e.x) he.1, h.instLetter_chord (c := flipLetter e.y) he.2,
    chordLetter_flip]

omit h in
/-- The rest of the instance of a cut. -/
theorem rest_instCut (e : Cut ℕ) : (instCut χ σ e).rest = instWord σ e.rest := by
  simp [Cut.rest, instCut]

/-- The handle of the instance of a cut. -/
theorem handle_instCut [Group G] (f : ι → G) {e : Cut ℕ} (he : IsChordCut n e) :
    (instCut χ σ e).handle f = e.handle (fun k => wordValue f (σ k)) := by
  have hlet : ∀ c : ℕ × Bool, c.1 < n →
      letterValue f (chordLetter χ c) = letterValue (fun k => wordValue f (σ k)) c := fun c hc => by
    have := wordValue_instWord σ f [c]
    rw [instWord_cons, h.instLetter_chord hc] at this
    simpa using this
  simp only [Cut.handle, instCut, wordValue_instWord, hlet _ he.1, hlet _ he.2]

/-- A cut of the instance at chosen chords comes from a cut of the symbolic word. -/
theorem exists_cut {e : Cut ι} (he : e.word = instWord σ S) (hx : p e.x.1) (hy : p e.y.1) :
    ∃ e' : Cut ℕ, e'.word = S ∧ IsChordCut n e' ∧ instCut χ σ e' = e := by
  obtain ⟨x, y, P, A, B, C, D⟩ := e
  have he₁ : instWord σ S = P ++ x :: (A ++ y :: (B ++ flipLetter x :: (C ++ flipLetter y :: D))) :=
    by simp [← he, Cut.word]
  obtain ⟨P', x', S₁, hS, hx', hxl, hP, h₁⟩ := h.exists_split h.nodup he₁ hx
  have hn₁ : (instWord σ S₁).Nodup := by
    refine h.nodup.sublist ?_
    rw [hS, instWord_append, instWord_cons]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  obtain ⟨A', y', S₂, hS₁, hy', hyl, hA, h₂⟩ := h.exists_split hn₁ h₁ hy
  have hn₂ : (instWord σ S₂).Nodup := by
    refine hn₁.sublist ?_
    rw [hS₁, instWord_append, instWord_cons]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  obtain ⟨B', x'', S₃, hS₂, hx'', hxl', hB, h₃⟩ :=
    h.exists_split hn₂ h₂ (show p (flipLetter x).1 from hx)
  have hn₃ : (instWord σ S₃).Nodup := by
    refine hn₂.sublist ?_
    rw [hS₂, instWord_append, instWord_cons]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  obtain ⟨C', y'', D', hS₃, hy'', hyl', hC, h₄⟩ :=
    h.exists_split hn₃ h₃ (show p (flipLetter y).1 from hy)
  obtain rfl : x'' = flipLetter x' :=
    h.chord_injective (by simp [hS, hS₁, hS₂]) (h.closed x' (by simp [hS]) hx') hx'' hx'
      (by rw [chordLetter_flip, hxl, hxl'])
  obtain rfl : y'' = flipLetter y' :=
    h.chord_injective (by simp [hS, hS₁, hS₂, hS₃]) (h.closed y' (by simp [hS, hS₁]) hy') hy''
      hy' (by rw [chordLetter_flip, hyl, hyl'])
  refine ⟨⟨x', y', P', A', B', C', D'⟩, by simp [Cut.word, hS, hS₁, hS₂, hS₃], ⟨hx', hy'⟩, ?_⟩
  simp only [instCut, hxl, hyl, hP, hA, hB, hC, h₄]

/-- What is left after a cut is again an instance. -/
theorem rest {e : Cut ℕ} (he : e.word = S) (hc : IsChordCut n e) :
    IsInstance p n χ σ e.rest where
  chord_eq := h.chord_eq
  chord_mem := h.chord_mem
  segment := h.segment
  nodup := by
    have hn := h.nodup
    rw [← he, ← h.word_instCut hc, (instCut χ σ e).word_perm.nodup_iff, rest_instCut] at hn
    simp only [List.nodup_cons] at hn
    exact hn.2.2.2.2
  closed c hcS hcn := by
    have hn := h.nodup
    rw [← he, ← h.word_instCut hc, (instCut χ σ e).word_perm.nodup_iff, rest_instCut] at hn
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    have hc' : flipLetter c ∈ e.word :=
      he ▸ h.closed c (he ▸ e.word_perm.mem_iff.2 (by simp [hcS])) hcn
    have hm : flipLetter c ∈ e.x :: e.y :: flipLetter e.x :: flipLetter e.y :: e.rest :=
      e.word_perm.mem_iff.1 hc'
    have himg : chordLetter χ c ∈ instWord σ e.rest :=
      List.mem_flatMap.2 ⟨c, hcS, by rw [h.instLetter_chord hcn]; simp⟩
    simp only [List.mem_cons, flipLetter_eq_iff, flipLetter_flipLetter] at hm
    rcases hm with rfl | rfl | rfl | rfl | hm
    · exact absurd (by simpa [instCut, chordLetter_flip] using himg) hn.2.2.1.2
    · exact absurd (by simpa [instCut, chordLetter_flip] using himg) hn.2.2.2.1
    · exact absurd (by simpa [instCut] using himg) hn.1.2.2.2
    · exact absurd (by simpa [instCut] using himg) hn.2.1.2.2
    · exact hm

end IsInstance

section Existence

/-- A quadratic word of `2 n` letters is a canonical diagram with its letters named. -/
theorem exists_matching [Inhabited ι] : ∀ {n : ℕ} {T : List (ι × Bool)}, Quadratic T →
    T.length = 2 * n → ∃ (χ : ℕ → ι × Bool) (M : List (ℕ × Bool)),
      M ∈ matchings n ∧ T = M.map (chordLetter χ) ∧ (∀ c ∈ M, c.1 < n) ∧
      ∀ k < n, χ k ∈ T
  | 0, T, _, hT => ⟨fun _ => (default, true), [], by simp [matchings],
      by simpa [List.length_eq_zero_iff] using hT, by simp, by simp⟩
  | n + 1, [], _, hT => absurd hT (by simp)
  | n + 1, x :: T, hq, hT => by
    have hmem : flipLetter x ∈ T := by
      rcases List.mem_cons.1 (hq.2 x (by simp)) with h | h
      · exact absurd h (flipLetter_ne x)
      · exact h
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
    have hperm : (x :: (A ++ flipLetter x :: B)).Perm (x :: flipLetter x :: (A ++ B)) :=
      List.Perm.cons _ List.perm_middle
    have hnd := hperm.nodup_iff.1 hq.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hAB : Quadratic (A ++ B) := by
      refine ⟨hnd.2.2, fun z hz => ?_⟩
      have h : flipLetter z ∈ x :: flipLetter x :: (A ++ B) :=
        hperm.mem_iff.1 (hq.2 z (hperm.mem_iff.2 (by simp [hz])))
      simp only [List.mem_cons, flipLetter_eq_iff, flipLetter_flipLetter] at h
      rcases h with rfl | rfl | h
      · exact absurd hz hnd.2.1
      · exact absurd hz hnd.1.2
      · exact h
    have hlen : (A ++ B).length = 2 * n := by simp at hT ⊢; omega
    obtain ⟨χ, M, hM, hAB', hlt, hχ⟩ := exists_matching hAB hlen
    have hMlen : M.length = 2 * n := by rw [← hlen, hAB', List.length_map]
    let χ' : ℕ → ι × Bool := fun k => if k = 0 then x else χ (k - 1)
    let M' := M.map fun c : ℕ × Bool => (c.1 + 1, c.2)
    have hM' : M'.map (chordLetter χ') = A ++ B := by
      rw [hAB', List.map_map]
      exact List.map_congr_left fun c _ => by simp [chordLetter, χ']
    have hAlen : A.length ≤ 2 * n := by simp at hlen; omega
    refine ⟨χ', (0, true) :: (M'.take A.length ++ (0, false) :: M'.drop A.length),
      List.mem_flatMap.2 ⟨M, hM, List.mem_map.2 ⟨A.length, List.mem_range.2 (by omega), rfl⟩⟩,
      ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_append, List.map_take, List.map_drop, hM',
        List.take_left, List.drop_left]
      simp [chordLetter, χ']
    · intro c hc
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | rfl | hc
      · simp
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hc)
        simpa using hlt d hd
      · simp
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop hc)
        simpa using hlt d hd
    · intro k hk
      rcases k with - | k
      · simp [χ']
      · have := hχ k (by omega)
        simp only [χ', Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        simp only [List.mem_cons, List.mem_append] at this ⊢
        tauto

/-- The codes of a symbolic word are chords or segments numbered from the start. -/
theorem mem_symWord {n : ℕ} : ∀ {T : List (ℕ × Bool)} {j : ℕ}, (∀ d ∈ T, d.1 < n) →
    ∀ {c : ℕ × Bool}, c ∈ symWord j T → c.1 < n ∨ j ≤ c.1
  | [], j, _, c, hc => by
    simp [symWord] at hc
    simp [hc]
  | d :: T, j, hd, c, hc => by
    simp only [symWord, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · simp
    · exact .inl (hd _ List.mem_cons_self)
    · exact (mem_symWord (fun e he => hd e (List.mem_cons_of_mem _ he)) hc).imp_right
        Nat.le_of_succ_le

/-- A word with chosen letters is filled in between them by segments. -/
theorem exists_segments (p : ι → Prop) [DecidablePred p] {n : ℕ} (χ : ℕ → ι × Bool) :
    ∀ (T : List (ℕ × Bool)) (k : ℕ), n ≤ k → (∀ c ∈ T, c.1 < n) →
      ∀ W : List (ι × Bool), (W.filter fun z => decide (p z.1)) = T.map (chordLetter χ) →
        ∃ seg : ℕ → List (ι × Bool), (∀ j, ∀ z ∈ seg j, ¬p z.1) ∧
          instWord (fun j => if j < n then [χ j] else seg j) (symWord k T) = W
  | [], k, hk, _, W, hW => by
    refine ⟨fun j => if j = k then W else [], fun j z hz hp => ?_, ?_⟩
    · by_cases hj : j = k
      · subst hj
        simp only [if_true] at hz
        have : z ∈ W.filter fun z => decide (p z.1) := by simp [hz, hp]
        rw [hW] at this
        simp at this
      · simp [hj] at hz
    · simp [symWord, instLetter, Nat.not_lt.2 hk]
  | t :: T, k, hk, hT, W, hW => by
    rw [List.map_cons, List.filter_eq_cons_iff] at hW
    obtain ⟨P, Q, rfl, hP, hpt, hQ⟩ := hW
    obtain ⟨seg, hseg, hinst⟩ := exists_segments p χ T (k + 1) (hk.trans (Nat.le_succ k))
      (fun c hc => hT c (List.mem_cons_of_mem _ hc)) Q hQ
    refine ⟨Function.update seg k P, fun j z hz => ?_, ?_⟩
    · by_cases hj : j = k
      · subst hj
        rw [Function.update_self] at hz
        simpa using hP z hz
      · rw [Function.update_of_ne hj] at hz
        exact hseg j z hz
    · rw [symWord, instWord_cons, instWord_cons, ← hinst]
      have ht := hT t List.mem_cons_self
      have h₁ : ∀ (τ : ℕ → List (ι × Bool)), τ t.1 = [χ t.1] →
          instLetter τ t = [chordLetter χ t] := fun τ hτ => by
        rcases t with ⟨i, b⟩
        cases b <;> simp_all [instLetter, chordLetter, invRev, flipLetter]
      rw [h₁ _ (by simp [ht])]
      congr 1
      · simp [instLetter, Nat.not_lt.2 hk]
      rw [List.singleton_append]
      congr 1
      refine List.flatMap_congr fun c hc => ?_
      have hck : c.1 ≠ k := by
        rcases mem_symWord (fun d hd => hT d (List.mem_cons_of_mem _ hd)) hc with h | h
        all_goals omega
      simp [instLetter, Function.update_of_ne hck]

end Existence

end StableMappingClass.Generation
