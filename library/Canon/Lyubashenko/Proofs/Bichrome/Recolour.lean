import Canon.Lyubashenko.Proofs.Bichrome.Reading

/-!
# Lines with recoloured red ends

Red ends may get any colour, blue ends keep theirs.  Two pairings that fit the same lines of this
kind pair the red ends alike.

## Main definitions

* `Lyubashenko.Bichrome.Recoloured`: a line with recoloured red ends.

## Main results

* `Lyubashenko.Bichrome.mate_eq_of_fit_iff`: the pairing of red ends is seen by the colours.
* `Lyubashenko.Bichrome.fit_cup`: colours that fit above a minimum fit below it.
-/

open Canon Canon.SlicedTangle Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w

variable {κ : Type w} {red : κ → Prop}

/-- `L` is the line `S` with red ends in any colours. -/
def Recoloured (red : κ → Prop) (S L : List (TangleEnd κ)) : Prop :=
  List.Forall₂ (fun a b => a.2 = b.2 ∧ (¬ red a.1 → a = b)) S L

theorem Recoloured.refl : ∀ S : List (TangleEnd κ), Recoloured red S S
  | [] => .nil
  | _ :: S => .cons ⟨rfl, fun _ => rfl⟩ (Recoloured.refl S)

theorem Recoloured.map_snd : ∀ {S L : List (TangleEnd κ)}, Recoloured red S L →
    L.map Prod.snd = S.map Prod.snd
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [h.1, Recoloured.map_snd t]

theorem Recoloured.length_eq {S L : List (TangleEnd κ)} (h : Recoloured red S L) :
    L.length = S.length :=
  (List.Forall₂.length_eq h).symm

theorem Recoloured.append {S S' L L' : List (TangleEnd κ)} (h : Recoloured red S L)
    (h' : Recoloured red S' L') : Recoloured red (S ++ S') (L ++ L') :=
  List.rel_append h h'

theorem Recoloured.of_append : ∀ {S S' L : List (TangleEnd κ)}, Recoloured red (S ++ S') L →
    ∃ l r, L = l ++ r ∧ Recoloured red S l ∧ Recoloured red S' r
  | [], _, L, h => ⟨[], L, rfl, .nil, h⟩
  | _ :: _, _, _, .cons h t => by
    obtain ⟨l, r, rfl, hl, hr⟩ := Recoloured.of_append t
    exact ⟨_ :: l, r, rfl, .cons h hl, hr⟩

theorem Recoloured.eq_of_blue : ∀ {S L : List (TangleEnd κ)}, Recoloured red S L →
    (∀ a ∈ S, ¬ red a.1) → L = S
  | _, _, .nil, _ => rfl
  | _, _, .cons h t, hb => by
    rw [h.2 (hb _ List.mem_cons_self),
      Recoloured.eq_of_blue t fun a ha => hb a (List.mem_cons_of_mem _ ha)]

/-- Ends recoloured place by place. -/
theorem recoloured_mapIdx : ∀ (f : ℕ → TangleEnd κ → TangleEnd κ) (S : List (TangleEnd κ)),
    (∀ i a, (f i a).2 = a.2 ∧ (¬ red a.1 → f i a = a)) → Recoloured red S (S.mapIdx f)
  | _, [], _ => .nil
  | f, a :: S, h => by
    rw [List.mapIdx_cons]
    exact .cons ⟨(h 0 a).1.symm, fun hr => ((h 0 a).2 hr).symm⟩
      (recoloured_mapIdx _ S fun i => h (i + 1))

open Classical in
/-- Two pairings that fit the same recoloured lines pair the red ends alike, if some colour is
not red. -/
theorem mate_eq_of_fit_iff {g₁ g₂ : List Ev} {S B₁ B₂ : List (TangleEnd κ)} {Z : κ}
    (hZ : ¬ red Z) (v₁ : Valid g₁ ((S ++ B₁).map Prod.snd))
    (v₂ : Valid g₂ ((S ++ B₂).map Prod.snd)) (h₁ : Fit (mate g₁) (S ++ B₁))
    (h₂ : Fit (mate g₂) (S ++ B₂)) (b₁ : ∀ a ∈ B₁, ¬ red a.1) (b₂ : ∀ a ∈ B₂, ¬ red a.1)
    (h : ∀ L, Recoloured red S L → Fit (mate g₁) (L ++ B₁) → Fit (mate g₂) (L ++ B₂))
    {n : ℕ} {Y : TangleEnd κ} (hn : S[n]? = some Y) (hY : red Y.1) :
    mate g₁ n = mate g₂ n ∧ mate g₁ n < S.length := by
  have hnS : n < S.length := (List.getElem?_eq_some_iff.1 hn).1
  -- red ends are paired within the line
  have red_mem : ∀ {g : List Ev} {B : List (TangleEnd κ)}, Valid g ((S ++ B).map Prod.snd) →
      Fit (mate g) (S ++ B) → (∀ a ∈ B, ¬ red a.1) →
      mate g n < S.length ∧ ∃ y, S[mate g n]? = some y ∧ red y.1 := by
    intro g B v hf hb
    have hlt := v.mate.lt n (by simp; omega)
    have e := hf n (by simp; omega)
    rw [List.getElem?_append_left hnS, hn] at e
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 e
    by_cases hm : mate g n < S.length
    · rw [List.getElem?_append_left hm] at hy
      exact ⟨hm, y, hy, hy' ▸ hY⟩
    · rw [List.getElem?_append_right (by omega)] at hy
      exact absurd (hy' ▸ hY) (hb y (List.mem_of_getElem? hy))
  obtain ⟨m₁, -, -, -⟩ := red_mem v₁ h₁ b₁
  obtain ⟨m₂, y, hy, hyr⟩ := red_mem v₂ h₂ b₂
  refine ⟨?_, m₁⟩
  -- one colour on the arc through the end, another on the other red ends
  let f : ℕ → TangleEnd κ → TangleEnd κ := fun i a =>
    if red a.1 then (if i = n ∨ i = mate g₁ n then Y.1 else Z, a.2) else a
  have hf : ∀ i a, (f i a).2 = a.2 ∧ (¬ red a.1 → f i a = a) := fun i a => by
    by_cases ha : red a.1 <;> simp [f, ha]
  have hB : ∀ {B : List (TangleEnd κ)}, (∀ a ∈ B, ¬ red a.1) →
      (S ++ B).mapIdx f = S.mapIdx f ++ B := by
    intro B hb
    rw [List.mapIdx_append]
    refine congrArg _ ?_
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [f, hb _ (List.getElem_mem h2)]
  have fit₁ : Fit (mate g₁) (S.mapIdx f ++ B₁) := by
    rw [← hB b₁]
    intro p hp
    rw [List.length_mapIdx] at hp
    have hlen : p < ((S ++ B₁).map Prod.snd).length := by simpa using hp
    obtain ⟨a, ha⟩ : ∃ a, (S ++ B₁)[p]? = some a := ⟨_, List.getElem?_eq_getElem hp⟩
    have e := h₁ p hp
    rw [ha] at e
    obtain ⟨b, hb, hba⟩ := Option.map_eq_some_iff.1 e
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx, ha, hb]
    simp only [Option.map_some, f, hba]
    split_ifs with hr hi hj hj' <;> try rfl
    · exact absurd (by
        rcases hi with hi | hi
        · right; rw [← hi, v₁.mate.inv p hlen]
        · left
          have := congrArg (mate g₁) hi
          rwa [v₁.mate.inv p hlen, v₁.mate.inv n (by simp; omega)] at this) hj
    · exact absurd (by
        rcases hj' with rfl | hj'
        · exact Or.inr rfl
        · left; rw [hj', v₁.mate.inv n (by simp; omega)]) hi
    · rw [hba]
  have e := h _ (recoloured_mapIdx f S hf) fit₁ n (by simp; omega)
  rw [List.getElem?_append_left (by simpa using m₂),
    List.getElem?_append_left (by simpa using hnS), List.getElem?_mapIdx, List.getElem?_mapIdx,
    hn, hy] at e
  simp only [Option.map_some, f, hY, hyr, if_true, true_or] at e
  by_cases hm : mate g₂ n = n ∨ mate g₂ n = mate g₁ n
  · rcases hm with hm | hm
    · exact absurd hm (v₂.mate.ne (by simp; omega))
    · exact hm.symm
  · rw [if_neg hm] at e
    simp at e
    exact absurd (e ▸ hY) hZ

/-- Colours that fit above a minimum of one colour fit below it. -/
theorem fit_cup {g : List Ev} {L : List (TangleEnd κ)} {i : ℕ} {d : Bool} {x : κ}
    (hi : i ≤ L.length) (hV : Valid g ((insert2 L i (x, d) (x, !d)).map Prod.snd))
    (h : Fit (mate g) (insert2 L i (x, d) (x, !d))) : Fit (mate (.cup i d :: g)) L := by
  have hm := hV.mate
  have hl := length_insert2 hi (x, d) (x, !d)
  have key : ∀ p, p < (insert2 L i (x, d) (x, !d)).length → p ≠ i → p ≠ i + 1 →
      L[del2 i p]? = (insert2 L i (x, d) (x, !d))[p]? := fun p _ h₁ h₂ => by
    conv_rhs => rw [← ins2_del2 h₁ h₂, getElem?_insert2 hi]
  intro n hn
  have hn' : ins2 i n < (insert2 L i (x, d) (x, !d)).length := by
    unfold ins2; split_ifs <;> omega
  have hr := h _ hn'
  have hinv := hm.inv (ins2 i n) (by simpa using hn')
  have hlt := hm.lt (ins2 i n) (by simpa using hn')
  rw [List.length_map] at hlt
  rw [getElem?_insert2 hi] at hr
  have hne : ins2 i n ≠ i ∧ ins2 i n ≠ i + 1 := by unfold ins2; split_ifs <;> omega
  simp only [mate]
  split_ifs with e₀ e₁
  · have hli : i + 1 < (insert2 L i (x, d) (x, !d)).length := by omega
    have h' := h (i + 1) hli
    have a₁ := hm.lt (i + 1) (by simpa using hli)
    rw [List.length_map] at a₁
    rw [key _ a₁ (fun e => ?_) (hm.ne (by simpa using hli))]
    · rw [h', getElem?_insert2_right hi, ← hr, e₀, getElem?_insert2_left hi]
      rfl
    · have := hm.inv (i + 1) (by simpa using hli)
      rw [e] at this
      rw [e₀] at hinv
      exact hne.2 (hinv.symm.trans this)
  · have hli : i < (insert2 L i (x, d) (x, !d)).length := by omega
    have h' := h i hli
    have a₁ := hm.lt i (by simpa using hli)
    rw [List.length_map] at a₁
    rw [key _ a₁ (hm.ne (by simpa using hli)) (fun e => ?_)]
    · rw [h', getElem?_insert2_left hi, ← hr, e₁, getElem?_insert2_right hi]
      rfl
    · have := hm.inv i (by simpa using hli)
      rw [e] at this
      rw [e₁] at hinv
      exact hne.1 (hinv.symm.trans this)
  · rw [key _ hlt e₀ e₁]
    exact hr

end Lyubashenko.Bichrome
