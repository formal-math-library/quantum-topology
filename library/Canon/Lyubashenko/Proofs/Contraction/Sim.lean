import Canon.Lyubashenko.Proofs.Contraction.Slide

/-!
# Words of events with one contraction

Two words that close up the same directions are similar when their arcs pair the ends of the
bottom line alike and they have one value on every line on which arcs have one colour at both
ends.  Similarity is kept by putting events below.

## Main definitions

* `Lyubashenko.Contraction.Fit`: each arc has one colour at both ends.
* `Lyubashenko.Contraction.Sim`: similarity of words.

## Main results

* `Lyubashenko.Contraction.Sim.append`: similarity is kept under a common word.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

/-- Every arc has one colour at both its ends. -/
def Fit {κ : Type u} (m : ℕ → ℕ) (L : List (TangleEnd κ)) : Prop :=
  ∀ n < L.length, L[m n]?.map Prod.fst = L[n]?.map Prod.fst

theorem Fit.congr {κ : Type u} {m m' : ℕ → ℕ} {L : List (TangleEnd κ)} (h : Fit m L)
    (e : ∀ n < L.length, m n = m' n) : Fit m' L := fun n hn => e n hn ▸ h n hn

/-- On a fitting line the partner of an end is that end with the direction turned. -/
theorem Fit.getElem? {κ : Type u} {w : List Ev} {L : List (TangleEnd κ)} (h : Fit (mate w) L)
    (hV : Valid w (L.map Prod.snd)) {n : ℕ} (hn : n < L.length) :
    L[Contraction.mate w n]? = L[n]?.map TangleEnd.flip := by
  have h₁ := h n hn
  have h₂ := hV.mate.dir n (by simpa using hn)
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hn] at h₂
  rw [List.getElem?_eq_getElem hn] at h₁ ⊢
  obtain ⟨p, hp⟩ : ∃ p, L[Contraction.mate w n]? = some p := by
    cases e : L[Contraction.mate w n]? with
    | none => rw [e] at h₁; simp at h₁
    | some p => exact ⟨p, rfl⟩
  rw [hp] at h₁ h₂ ⊢
  simp only [Option.map_some, Option.some.injEq] at h₁ h₂ ⊢
  exact Prod.ext h₁ h₂

section Steps

variable {κ : Type u} {L : List (TangleEnd κ)} {w : List Ev} {i : ℕ}

/-- The line above a crossing fits if the line below fits. -/
theorem Fit.swapAt (o : Bool) (hi : i + 1 < L.length) (h : Fit (mate (.cross i o :: w)) L) :
    Fit (mate w) (swapAt L i) := by
  intro n hn
  rw [Canon.SlicedTangle.length_swapAt] at hn
  have hn' : Equiv.swap i (i + 1) n < L.length := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have e := h _ hn'
  simp only [mate, Equiv.swap_apply_self] at e
  rw [getElem?_swapAt _ _ _ hi, getElem?_swapAt _ _ _ hi]
  exact e

/-- The line above a maximum fits if the line below fits. -/
theorem Fit.erase2 (hi : i + 1 < L.length) (h : Fit (mate (.cap i :: w)) L) :
    Fit (mate w) (erase2 L i) := by
  intro n hn
  rw [length_erase2 hi] at hn
  have e := h (ins2 i n) ((ins2_lt i hn).trans_le (by omega))
  simp only [mate, ins2_ne, if_false, del2_ins2] at e
  rw [getElem?_erase2 hi, getElem?_erase2 hi]
  exact e

/-- The line above a minimum that closes an arc fits for every colour of that arc. -/
theorem Fit.insert2_close (d : Bool) (x : κ) (hi : i ≤ L.length) (hc : mate w i = i + 1)
    (hV : Valid w (Contraction.insert2 (L.map Prod.snd) i d !d))
    (h : Fit (mate (.cup i d :: w)) L) :
    Fit (mate w) (insert2 L i (x, d) (x, !d)) := by
  have hm := hV.mate
  have hlenD := length_insert2 (L := L.map Prod.snd) (i := i) (by simpa using hi) d (!d)
  rw [List.length_map] at hlenD
  have hc' : mate w (i + 1) = i := by rw [← hc, hm.inv i (by omega)]
  intro n hn
  rw [length_insert2 hi] at hn
  rcases eq_or_ne n i with rfl | h1
  · rw [hc, getElem?_insert2_right hi, getElem?_insert2_left hi]; rfl
  rcases eq_or_ne n (i + 1) with rfl | h2
  · rw [hc', getElem?_insert2_left hi, getElem?_insert2_right hi]; rfl
  obtain ⟨k, hk, rfl⟩ : ∃ k < L.length, ins2 i k = n :=
    ⟨_, del2_lt hi hn h1 h2, ins2_del2 h1 h2⟩
  have r1 : mate w (ins2 i k) ≠ i := fun e => by
    have := hm.inv (ins2 i k) (by omega); rw [e, hc] at this; exact h2 this.symm
  have r2 : mate w (ins2 i k) ≠ i + 1 := fun e => by
    have := hm.inv (ins2 i k) (by omega); rw [e, hc'] at this; exact h1 this.symm
  have e := h k hk
  simp only [mate, r1, r2, if_false] at e
  rw [← ins2_del2 r1 r2, getElem?_insert2 hi, getElem?_insert2 hi]
  exact e

/-- The line above a minimum that continues an arc fits in the colour of that arc. -/
theorem Fit.insert2_join (d : Bool) (x : κ) (hi : i ≤ L.length) (hc : mate w i ≠ i + 1)
    (hV : Valid w (Contraction.insert2 (L.map Prod.snd) i d !d))
    (hx : L[del2 i (mate w i)]?.map Prod.fst = some x)
    (h : Fit (mate (.cup i d :: w)) L) :
    Fit (mate w) (insert2 L i (x, d) (x, !d)) := by
  have hm := hV.mate
  have hlenD := length_insert2 (L := L.map Prod.snd) (i := i) (by simpa using hi) d (!d)
  rw [List.length_map] at hlenD
  have hi0 : mate w i ≠ i := hm.ne (by omega)
  have a1 : mate w (i + 1) ≠ i := fun e => hc (by
    have := hm.inv (i + 1) (by omega); rw [e] at this; exact this)
  have a2 : mate w (i + 1) ≠ i + 1 := hm.ne (by omega)
  -- the other end of the arc through the minimum
  have hp : del2 i (mate w i) < L.length := del2_lt hi (hlenD ▸ hm.lt i (by omega)) hi0 hc
  have hother : L[del2 i (mate w (i + 1))]?.map Prod.fst = some x := by
    have e := h _ hp
    simp only [mate, ins2_del2 hi0 hc, hm.inv i (by omega), if_true] at e
    rw [e, hx]
  intro n hn
  rw [length_insert2 hi] at hn
  rcases eq_or_ne n i with rfl | h1
  · rw [← ins2_del2 hi0 hc, getElem?_insert2 hi, getElem?_insert2_left hi, hx]
    rfl
  rcases eq_or_ne n (i + 1) with rfl | h2
  · rw [← ins2_del2 a1 a2, getElem?_insert2 hi, getElem?_insert2_right hi, hother]
    rfl
  obtain ⟨k, hk, rfl⟩ : ∃ k < L.length, ins2 i k = n :=
    ⟨_, del2_lt hi hn h1 h2, ins2_del2 h1 h2⟩
  rw [getElem?_insert2 hi]
  rcases eq_or_ne (mate w (ins2 i k)) i with r1 | r1
  · have hinv := hm.inv (ins2 i k) (by omega)
    rw [r1] at hinv
    have e : k = del2 i (mate w i) := by rw [hinv, del2_ins2]
    rw [r1, getElem?_insert2_left hi, e, hx]
    rfl
  rcases eq_or_ne (mate w (ins2 i k)) (i + 1) with r2 | r2
  · have hinv := hm.inv (ins2 i k) (by omega)
    rw [r2] at hinv
    have e : k = del2 i (mate w (i + 1)) := by rw [hinv, del2_ins2]
    rw [r2, getElem?_insert2_right hi, e, hother]
    rfl
  have e := h k hk
  simp only [mate, r1, r2, if_false] at e
  rw [← ins2_del2 r1 r2, getElem?_insert2 hi]
  exact e

end Steps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem tgt_capS (L : List (TangleEnd C)) (i : ℕ) : (capS L i).tgt = erase2 L i := by
  simp [capS, Slice.tgt, Generator.tgt, erase2]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem tgt_cupS (L : List (TangleEnd C)) (i : ℕ) (c : TangleEnd C) :
    (cupS L i c).tgt = insert2 L i c c.flip := by
  simp [cupS, Slice.tgt, Generator.tgt, insert2]

omit [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The colour that a minimum continues is the colour at the other end of its arc. -/
theorem getElem?_map_joinColour {w : List Ev} {L : List (TangleEnd C)} {i : ℕ}
    (hp : del2 i (mate w i) < L.length) :
    L[del2 i (mate w i)]?.map Prod.fst = some (joinColour w L i) := by
  simp [joinColour, endAt, List.getD_eq_getElem?_getD, hp]

/-- A minimum that continues an arc has the other end of that arc on the line. -/
theorem del2_mate_lt {w : List Ev} {D : List Bool} {i : ℕ} {d : Bool} (hi : i ≤ D.length)
    (hV : Valid w (insert2 D i d !d)) (hc : mate w i ≠ i + 1) :
    del2 i (mate w i) < D.length := by
  have hlen := length_insert2 hi d (!d)
  exact del2_lt hi (hlen ▸ hV.mate.lt i (by omega)) (hV.mate.ne (n := i) (by omega)) hc

variable (j α) in
/-- Similar words: equal pairing of the ends and equal values on fitting lines. -/
structure Sim (D : List Bool) (A B : List Ev) : Prop where
  /-- The first word closes up the directions. -/
  left : Valid A D
  /-- The second word closes up the directions. -/
  right : Valid B D
  /-- The words pair the ends alike. -/
  mate_eq : ∀ n < D.length, Contraction.mate A n = Contraction.mate B n
  /-- The words have the same value on fitting lines. -/
  zv_eq : ∀ L : List (TangleEnd C), L.map Prod.snd = D → Fit (Contraction.mate A) L →
    zv j α A L = zv j α B L

/-- A word that closes up is similar to itself. -/
theorem Sim.refl {D : List Bool} {A : List Ev} (h : Valid A D) : Sim j α D A A :=
  ⟨h, h, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Sim.symm {D : List Bool} {A B : List Ev} (h : Sim j α D A B) : Sim j α D B A :=
  ⟨h.right, h.left, fun n hn => (h.mate_eq n hn).symm, fun L hL hf =>
    (h.zv_eq L hL (hf.congr fun n hn => (h.mate_eq n (by simpa [← hL] using hn)).symm)).symm⟩

theorem Sim.trans {D : List Bool} {A B B' : List Ev} (h : Sim j α D A B) (h' : Sim j α D B B') :
    Sim j α D A B' :=
  ⟨h.left, h'.right, fun n hn => (h.mate_eq n hn).trans (h'.mate_eq n hn), fun L hL hf =>
    (h.zv_eq L hL hf).trans (h'.zv_eq L hL (hf.congr fun n hn =>
      h.mate_eq n (by simpa [← hL] using hn)))⟩

/-- One more event below keeps similarity. -/
theorem Sim.cons {D : List Bool} {A B : List Ev} (e : Ev) (hV : Valid (e :: A) D)
    (h : ∀ D', Valid A D' → Sim j α D' A B) : Sim j α D (e :: A) (e :: B) := by
  cases e with
  | cross i o =>
    obtain ⟨hi, hA⟩ := hV
    have s := h _ hA
    refine ⟨⟨hi, hA⟩, ⟨hi, s.right⟩, fun n hn => ?_, fun L hL hf => ?_⟩
    · simp only [Contraction.mate]
      rw [s.mate_eq]
      rw [Canon.SlicedTangle.length_swapAt, Equiv.swap_apply_def]
      split_ifs <;> omega
    · have hi' : i + 1 < L.length := by simpa [← hL] using hi
      refine pre_congr _ ?_
      rw [tgt_crossS o hi']
      exact s.zv_eq _ (by rw [map_swapAt, hL]) (hf.swapAt o hi')
  | cap i =>
    obtain ⟨hi, hd, hA⟩ := hV
    have s := h _ hA
    refine ⟨⟨hi, hd, hA⟩, ⟨hi, hd, s.right⟩, fun n hn => ?_, fun L hL hf => ?_⟩
    · simp only [Contraction.mate]
      split_ifs with h1 h2
      · rfl
      · rfl
      · rw [s.mate_eq]
        rw [length_erase2 hi]
        exact del2_lt (by omega) (by omega) h1 h2
    · have hi' : i + 1 < L.length := by simpa [← hL] using hi
      refine pre_congr _ ?_
      rw [tgt_capS]
      exact s.zv_eq _ (by simp [Contraction.erase2, ← hL, List.map_take, List.map_drop])
        (hf.erase2 hi')
  | cup i d =>
    obtain ⟨hi, hA⟩ := hV
    have s := h _ hA
    have hlen := length_insert2 hi d (!d)
    have hmi : mate A i = mate B i := s.mate_eq i (by omega)
    refine ⟨⟨hi, hA⟩, ⟨hi, s.right⟩, fun n hn => ?_, fun L hL hf => ?_⟩
    · simp only [Contraction.mate]
      rw [s.mate_eq (ins2 i n) (hlen ▸ ins2_lt i hn), s.mate_eq i (by omega),
        s.mate_eq (i + 1) (by omega)]
    · have hi' : i ≤ L.length := by simpa [← hL] using hi
      have hA' : Valid A (insert2 (L.map Prod.snd) i d !d) := hL ▸ hA
      have hmap : ∀ x : C, (insert2 L i (x, d) (x, !d)).map Prod.snd = insert2 D i d !d :=
        fun x => by simp [Contraction.insert2, ← hL, List.map_take, List.map_drop]
      simp only [zv, ← hmi]
      split_ifs with hc
      · refine closeV_congr i d fun X => ?_
        have e : L.take i ++ (pairLine d X X ++ L.drop i) = insert2 L i (X, d) (X, !d) := by
          simp [pairLine_self, Contraction.insert2]
        rw [e]
        exact s.zv_eq _ (hmap X) (hf.insert2_close d X hi' hc hA')
      · rw [show joinColour B L i = joinColour A L i by simp [joinColour, hmi]]
        refine pre_congr _ ?_
        rw [tgt_cupS]
        have hp : del2 i (mate A i) < L.length := by
          simpa using del2_mate_lt (D := L.map Prod.snd) (by simpa using hi') hA' hc
        exact s.zv_eq _ (hmap _) (hf.insert2_join d _ hi' hc hA' (getElem?_map_joinColour hp))

/-- A common word below keeps similarity. -/
theorem Sim.append : ∀ (b : List Ev) {D : List Bool} {A B : List Ev}, Valid (b ++ A) D →
    (∀ D', Valid A D' → Sim j α D' A B) → Sim j α D (b ++ A) (b ++ B)
  | [], D, _, _, hV, h => h D hV
  | e :: b, _, _, _, hV, h => Sim.cons e hV fun _ hD => Sim.append b hD h

end Lyubashenko.Contraction
