import Canon.Lemmas.Tangle.Coloured.ValueRules
import Canon.Lyubashenko.Proofs.Contraction.Reversal

/-!
# The events of a word of slabs

A word of slabs that closes up its bottom line has a word of events.  The colours that its class
admits are those that are equal on partners, and when the class has no closed component no
minimum of the word closes an arc on itself.

## Main definitions

* `Lyubashenko.Contraction.evOfSlab`: the event of a slab.

## Main results

* `Lyubashenko.Contraction.exists_slices_of_admits`, `Lyubashenko.Contraction.admits_of_fit`
* `Lyubashenko.Contraction.mate_ne_of_noCircles`
-/

open Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Canon Canon.SlicedTangle

namespace Lyubashenko.Contraction

universe u

/-- The event of a slab: a letter that runs downwards stands for an end that points upwards. -/
def evOfSlab : Slab sig → Ev
  | ⟨l, .box (p, _, _), _⟩ => .cross l.length p
  | ⟨l, .cup s, _⟩ => .cup l.length s
  | ⟨l, .cap _, _⟩ => .cap l.length

/-- The events of a word of slabs close up its bottom line. -/
theorem valid_evOfSlab : ∀ {W : List (Slab sig)} {v : List Bool},
    WordCat.IsPath v W [] → Valid (W.map evOfSlab) v
  | [], _, h => h
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩ => by
    have ih := valid_evOfSlab h
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      refine ⟨by simp [Slab.src, Gen.dom], ?_⟩
      simp only [Slab.src, Gen.dom, List.cons_append, List.nil_append]
      rw [swapAt_append]
      simpa [Slab.tgt, Gen.cod] using ih
    | cup s =>
      refine ⟨by simp [Slab.src, Gen.dom], ?_⟩
      simp only [Slab.src, Gen.dom, List.nil_append]
      rw [insert2_append]
      simpa [Slab.tgt, Gen.cod] using ih
    | cap s =>
      refine ⟨by simp [Slab.src, Gen.dom], by simp [Slab.src, Gen.dom], ?_⟩
      simp only [Slab.src, Gen.dom, List.cons_append, List.nil_append]
      rw [erase2_append]
      simpa [Slab.tgt, Gen.cod] using ih

/-- Admitted colours label a sliced word with the events of the slabs. -/
theorem exists_slices_of_admits {S : Type u} [Nonempty S] :
    ∀ {W : List (Slab sig)} {v : List Bool} (h : WordCat.IsPath v W []) {vb : List (S × Bool)},
      vb.map Prod.snd = v →
        (FramedHom.stacking.wordClass W h).Admits (vb.map Prod.fst) ([] : List S) →
          ∃ w : List (Slice S (NoCoupon S)),
            SlicedTangle.IsPath vb w [] ∧ evs w = W.map evOfSlab
  | [], _, h, vb, hv, _ => by
    obtain rfl := h
    exact ⟨[], List.map_eq_nil_iff.1 hv, rfl⟩
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩, vb, hv, hA => by
    obtain ⟨β, hs, hw⟩ := (FramedHom.stacking.admits_comp_iff
      (FramedHom.stacking.slabClass ⟨l, g, r⟩) (FramedHom.stacking.wordClass W h)).1 hA
    obtain ⟨a, m, m', c, hα, rfl, hla, hlc, hg⟩ :=
      (admits_slabClass_iff FramedHom.stacking ⟨l, g, r⟩).1 hs
    obtain ⟨La, rfl, rfl⟩ := FramedHom.exists_coloured a l hla
    obtain ⟨Lc, rfl, rfl⟩ := FramedHom.exists_coloured c r hlc
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      obtain ⟨x, y, rfl, rfl⟩ := hg
      obtain rfl : vb = La ++ (x, s) :: (y, t) :: Lc :=
        FramedHom.eq_of_map_fst_snd hα hv (by simp) (by simp [Slab.src, Gen.dom])
      obtain ⟨w, hp, he⟩ := exists_slices_of_admits h (vb := La ++ (y, t) :: (x, s) :: Lc)
        (by simp [Slab.tgt, Gen.cod]) (by simpa using hw)
      exact ⟨⟨La, .crossing (x, s) (y, t) p, Lc⟩ :: w,
        ⟨rfl, by simpa [Slice.tgt, Generator.tgt] using hp⟩,
        by simp [← he, evs, evOf, evOfSlab]⟩
    | cup s =>
      obtain ⟨x, rfl, rfl⟩ := hg
      obtain rfl : vb = La ++ Lc :=
        FramedHom.eq_of_map_fst_snd hα hv (by simp) (by simp [Slab.src, Gen.dom])
      obtain ⟨w, hp, he⟩ := exists_slices_of_admits h (vb := La ++ (x, s) :: (x, !s) :: Lc)
        (by simp [Slab.tgt, Gen.cod]) (by simpa using hw)
      exact ⟨⟨La, .cup (x, s), Lc⟩ :: w,
        ⟨rfl, by simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using hp⟩,
        by simp [← he, evs, evOf, evOfSlab]⟩
    | cap s =>
      obtain ⟨x, rfl, rfl⟩ := hg
      obtain rfl : vb = La ++ (x, !s) :: (x, s) :: Lc :=
        FramedHom.eq_of_map_fst_snd hα hv (by simp) (by simp [Slab.src, Gen.dom])
      obtain ⟨w, hp, he⟩ := exists_slices_of_admits h (vb := La ++ Lc)
        (by simp [Slab.tgt, Gen.cod]) (by simpa using hw)
      exact ⟨⟨La, .cap (x, !s), Lc⟩ :: w,
        ⟨by simp [Slice.src, Generator.src, TangleEnd.flip],
          by simpa [Slice.tgt, Generator.tgt] using hp⟩,
        by simp [← he, evs, evOf, evOfSlab]⟩

/-- A fitting line gets two fitting ends at a minimum: the colour of the arc that it continues,
or any colour when it closes an arc on itself. -/
theorem Fit.exists_insert2 {S : Type u} [Nonempty S] {w : List Ev} {L : List (TangleEnd S)}
    {i : ℕ} {d : Bool} (hV : Valid (.cup i d :: w) (L.map Prod.snd))
    (h : Fit (mate (.cup i d :: w)) L) :
    ∃ x, Fit (mate w) (insert2 L i (x, d) (x, !d)) := by
  obtain ⟨hi, hw⟩ := hV
  simp only [List.length_map] at hi
  have hm := hw.mate
  have hlen : (insert2 (L.map Prod.snd) i d !d).length = L.length + 2 := by
    rw [length_insert2 (by simpa using hi)]; simp
  have hlt : ∀ n < L.length + 2, mate w n < L.length + 2 := fun n hn => hlen ▸ hm.lt n (hlen ▸ hn)
  have hinv : ∀ n < L.length + 2, mate w (mate w n) = n := fun n hn => hm.inv n (hlen ▸ hn)
  have hne : ∀ n < L.length + 2, mate w n ≠ n := fun n hn => hm.ne (hlen ▸ hn)
  have hcases : ∀ n < L.length + 2, n = i ∨ n = i + 1 ∨ ∃ n' < L.length, n = ins2 i n' := by
    intro n hn
    rcases Nat.lt_trichotomy n i with h | h | h
    · exact Or.inr (Or.inr ⟨n, by omega, by simp [ins2, h]⟩)
    · exact Or.inl h
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · exact Or.inr (Or.inl h'.symm)
      · exact Or.inr (Or.inr ⟨n - 2, by omega, by unfold ins2; split_ifs <;> omega⟩)
  obtain ⟨x, hx⟩ : ∃ x : S, mate w i = i + 1 ∨
      ∀ a < L.length, mate w i = ins2 i a → L[a]?.map Prod.fst = some x := by
    rcases hcases _ (hlt i (by omega)) with e | e | ⟨a, ha, e⟩
    · exact absurd e (hne i (by omega))
    · exact ⟨Classical.arbitrary S, Or.inl e⟩
    · refine ⟨L[a].1, Or.inr fun a' ha' e' => ?_⟩
      obtain rfl : a' = a := by
        rw [e] at e'
        unfold ins2 at e'
        split_ifs at e' <;> omega
      simp [ha]
  refine ⟨x, fun n hn => ?_⟩
  rw [length_insert2 hi] at hn
  have colour : ∀ m, (m = i ∨ m = i + 1) →
      (insert2 L i (x, d) (x, !d))[m]?.map Prod.fst = some x := by
    rintro m (rfl | rfl) <;> simp [getElem?_insert2_left hi, getElem?_insert2_right hi]
  have old : ∀ a, (insert2 L i (x, d) (x, !d))[ins2 i a]? = L[a]? := getElem?_insert2 hi _ _
  -- a place outside whose partner is one of the two new ends has their colour
  have key : ∀ a < L.length, (mate w (ins2 i a) = i ∨ mate w (ins2 i a) = i + 1) →
      L[a]?.map Prod.fst = some x := by
    intro a ha hp
    have hb : ins2 i a < L.length + 2 := by unfold ins2; split_ifs <;> omega
    have hb' : ins2 i a ≠ i ∧ ins2 i a ≠ i + 1 := by unfold ins2; split_ifs <;> omega
    have hna : mate w i ≠ i + 1 := by
      intro e
      have e' := hinv i (by omega)
      rw [e] at e'
      rcases hp with hp | hp <;> have := hinv _ hb <;> rw [hp] at this <;> omega
    replace hx := hx.resolve_left hna
    rcases hp with hp | hp
    · have := hinv _ hb
      rw [hp] at this
      exact hx a ha this
    · rcases hcases _ (hlt i (by omega)) with e | e | ⟨c, hc, e⟩
      · exact absurd e (hne i (by omega))
      · exact absurd e hna
      · have hc' : mate w (ins2 i c) = i := by rw [← e, hinv i (by omega)]
        have e' : mate (.cup i d :: w) a = c := by
          simp only [mate, hp, if_neg (show i + 1 ≠ i by omega), if_pos, e]
          unfold ins2 del2; split_ifs <;> omega
        rw [← h a ha, e']
        exact hx c hc e
  rcases hcases n hn with rfl | rfl | ⟨a, ha, rfl⟩
  · rcases hcases _ (hlt n (by omega)) with e | e | ⟨c, hc, e⟩
    · exact absurd e (hne n (by omega))
    · rw [colour _ (Or.inl rfl), colour _ (Or.inr e)]
    · rw [colour _ (Or.inl rfl), e, old]
      exact key c hc (Or.inl (by rw [← e, hinv _ (by omega)]))
  · rcases hcases _ (hlt (i + 1) (by omega)) with e | e | ⟨c, hc, e⟩
    · rw [colour _ (Or.inr rfl), colour _ (Or.inl e)]
    · exact absurd e (hne _ (by omega))
    · rw [colour _ (Or.inr rfl), e, old]
      exact key c hc (Or.inr (by rw [← e, hinv _ (by omega)]))
  · rw [old]
    have hb : ins2 i a < L.length + 2 := by omega
    rcases hcases _ (hlt _ hb) with e | e | ⟨c, hc, e⟩
    · rw [colour _ (Or.inl e), key a ha (Or.inl e)]
    · rw [colour _ (Or.inr e), key a ha (Or.inr e)]
    · rw [e, old]
      have hc' : ins2 i c ≠ i ∧ ins2 i c ≠ i + 1 := by unfold ins2; split_ifs <;> omega
      have e' : mate (.cup i d :: w) a = c := by
        simp only [mate, e, if_neg hc'.1, if_neg hc'.2]
        unfold ins2 del2; split_ifs <;> omega
      rw [← e']
      exact h a ha

/-- Colours that are equal on partners are admitted. -/
theorem admits_of_fit {S : Type u} [Nonempty S] :
    ∀ {W : List (Slab sig)} {v : List Bool} (h : WordCat.IsPath v W []) {vb : List (S × Bool)},
      vb.map Prod.snd = v → Fit (mate (W.map evOfSlab)) vb →
        (FramedHom.stacking.wordClass W h).Admits (vb.map Prod.fst) ([] : List S)
  | [], _, h, vb, hv, _ => by
    obtain rfl := h
    obtain rfl := List.map_eq_nil_iff.1 hv
    exact (FramedHom.admits_strands_iff _).2 ⟨rfl, rfl⟩
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩, vb, hv, hf => by
    have hV : Valid ((⟨l, g, r⟩ :: W).map evOfSlab) (vb.map Prod.snd) :=
      hv ▸ valid_evOfSlab (W := ⟨l, g, r⟩ :: W) ⟨rfl, h⟩
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      obtain ⟨La, M, Lc, rfl, rfl, hM, rfl⟩ : ∃ La M Lc, vb = La ++ (M ++ Lc) ∧
          La.map Prod.snd = l ∧ M.map Prod.snd = [s, t] ∧ Lc.map Prod.snd = r := by
        obtain ⟨La, R, rfl, hl, hR⟩ := List.map_eq_append_iff.1 hv
        obtain ⟨M, Lc, rfl, hM, hc⟩ := List.map_eq_append_iff.1 hR
        exact ⟨La, M, Lc, rfl, hl, hM, hc⟩
      match M, hM with
      | [(x, s'), (y, t')], hM =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hM
        obtain ⟨rfl, rfl⟩ := hM
        have hf' := Fit.swapAt (L := La ++ ([(x, s'), (y, t')] ++ Lc)) (i := La.length) p
          (by simp) (by simpa [evOfSlab] using hf)
        rw [show La ++ ([(x, s'), (y, t')] ++ Lc) = La ++ (x, s') :: (y, t') :: Lc from rfl,
          swapAt_append] at hf'
        have hA := admits_of_fit h (vb := La ++ (y, t') :: (x, s') :: Lc)
          (by simp [Slab.tgt, Gen.cod]) hf'
        exact (FramedHom.stacking.admits_comp_iff (FramedHom.stacking.slabClass _)
          (FramedHom.stacking.wordClass W h)).2 ⟨_, (admits_slabClass_iff _
            ⟨La.map Prod.snd, .box (p, s', t'), Lc.map Prod.snd⟩).2
          ⟨La.map Prod.fst, [x, y], [y, x], Lc.map Prod.fst, by simp, rfl, by simp, by simp,
            x, y, rfl, rfl⟩, by simpa using hA⟩
    | cup s =>
      obtain ⟨La, Lc, rfl, rfl, rfl⟩ : ∃ La Lc, vb = La ++ Lc ∧
          La.map Prod.snd = l ∧ Lc.map Prod.snd = r := by
        obtain ⟨La, R, rfl, hl, hR⟩ := List.map_eq_append_iff.1 hv
        exact ⟨La, R, rfl, hl, hR⟩
      obtain ⟨x, hf'⟩ := Fit.exists_insert2 (L := La ++ Lc) (i := La.length) (d := s)
        (by simpa [evOfSlab] using hV) (by simpa [evOfSlab] using hf)
      rw [insert2_append] at hf'
      have hA := admits_of_fit h (vb := La ++ (x, s) :: (x, !s) :: Lc)
        (by simp [Slab.tgt, Gen.cod]) hf'
      exact (FramedHom.stacking.admits_comp_iff (FramedHom.stacking.slabClass _)
        (FramedHom.stacking.wordClass W h)).2 ⟨_, (admits_slabClass_iff _
          ⟨La.map Prod.snd, .cup s, Lc.map Prod.snd⟩).2
        ⟨La.map Prod.fst, [], [x, x], Lc.map Prod.fst, by simp, rfl, by simp, by simp,
          x, rfl, rfl⟩, by simpa using hA⟩
    | cap s =>
      obtain ⟨La, M, Lc, rfl, rfl, hM, rfl⟩ : ∃ La M Lc, vb = La ++ (M ++ Lc) ∧
          La.map Prod.snd = l ∧ M.map Prod.snd = [!s, s] ∧ Lc.map Prod.snd = r := by
        obtain ⟨La, R, rfl, hl, hR⟩ := List.map_eq_append_iff.1 hv
        obtain ⟨M, Lc, rfl, hM, hc⟩ := List.map_eq_append_iff.1 hR
        exact ⟨La, M, Lc, rfl, hl, hM, hc⟩
      match M, hM with
      | [(x, s'), (y, t')], hM =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hM
        obtain ⟨rfl, rfl⟩ := hM
        have e := hf La.length (by simp)
        simp [evOfSlab, mate] at e
        subst e
        have hf' := Fit.erase2 (L := La ++ ([(y, !t'), (y, t')] ++ Lc)) (i := La.length)
          (by simp) (by simpa [evOfSlab] using hf)
        rw [show La ++ ([(y, !t'), (y, t')] ++ Lc) = La ++ (y, !t') :: (y, t') :: Lc from rfl,
          erase2_append] at hf'
        have hA := admits_of_fit h (vb := La ++ Lc) (by simp [Slab.tgt, Gen.cod]) hf'
        exact (FramedHom.stacking.admits_comp_iff (FramedHom.stacking.slabClass _)
          (FramedHom.stacking.wordClass W h)).2 ⟨_, (admits_slabClass_iff _
            ⟨La.map Prod.snd, .cap t', Lc.map Prod.snd⟩).2
          ⟨La.map Prod.fst, [y, y], [], Lc.map Prod.fst, by simp, rfl, by simp, by simp,
            y, rfl, rfl⟩, by simpa using hA⟩

/-- Without closed components no minimum closes an arc on itself. -/
theorem mate_ne_of_noCircles {l r : List Bool} {s : Bool} {W : List (Slab sig)}
    (h : WordCat.IsPath (Slab.src ⟨l, .cup s, r⟩) (⟨l, .cup s, r⟩ :: W) [])
    (hc : (FramedHom.stacking.wordClass (⟨l, .cup s, r⟩ :: W) h).NoCircles) :
    mate (W.map evOfSlab) l.length ≠ l.length + 1 := by
  intro e
  let La : List (Bool × Bool) := l.map fun b => (false, b)
  let Lc : List (Bool × Bool) := r.map fun b => (false, b)
  let mid : Bool → List (Bool × Bool) := fun x => La ++ (x, s) :: (x, !s) :: Lc
  have hm := (valid_evOfSlab h.2).mate
  have hmid : ∀ x, (FramedHom.stacking.wordClass W h.2).Admits ((mid x).map Prod.fst)
      ([] : List Bool) := by
    intro x
    have hs : (mid x).map Prod.snd = Slab.tgt (⟨l, .cup s, r⟩ : Slab sig) := by
      simp [mid, La, Lc, Slab.tgt, Gen.cod, Function.comp_def]
    refine admits_of_fit h.2 hs fun n hn => ?_
    have hn' : n < (Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)).length := by
      rw [← hs, List.length_map]; exact hn
    have col : ∀ k, k < (mid x).length → (mid x)[k]?.map Prod.fst =
        some (if k = l.length ∨ k = l.length + 1 then x else false) := by
      intro k hk
      rcases Nat.lt_trichotomy k l.length with hk' | hk' | hk'
      · rw [List.getElem?_append_left (by simpa [La] using hk')]
        simp [La, hk', hk'.ne, show k ≠ l.length + 1 by omega]
      · simp [mid, La, hk']
      · rw [List.getElem?_append_right (by simp [La]; omega)]
        obtain ⟨q, rfl⟩ : ∃ q, k = l.length + 1 + q := ⟨k - (l.length + 1), by omega⟩
        have : l.length + 1 + q - La.length = q + 1 := by simp [La]; omega
        rw [this]
        cases q with
        | zero => simp
        | succ q =>
          rw [if_neg (by omega)]
          simp [mid, La, Lc] at hk ⊢
          simp [show q < r.length by omega]
    have hlt : mate (W.map evOfSlab) n < (mid x).length := by
      have := hm.lt n hn'
      rwa [← hs, List.length_map] at this
    rw [col _ hlt, col _ hn]
    have hl : l.length < (Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)).length := by
      simp [Slab.tgt, Gen.cod]
    have e' := hm.inv _ hl
    rw [e] at e'
    congr 1
    refine if_congr ⟨fun hp => ?_, fun hp => ?_⟩ rfl rfl
    · rcases hp with hp | hp <;> have := hm.inv n hn' <;> rw [hp] at this <;> omega
    · rcases hp with rfl | rfl <;> omega
  have hslab : ∀ x, (FramedHom.stacking.slabClass (⟨l, .cup s, r⟩ : Slab sig)).Admits
      ((La ++ Lc).map Prod.fst) ((mid x).map Prod.fst) := fun x =>
    (admits_slabClass_iff _ _).2 ⟨La.map Prod.fst, [], [x, x], Lc.map Prod.fst, by simp,
      by simp [mid], by simp [La], by simp [Lc], x, rfl, rfl⟩
  have := FramedHom.stacking.admits_comp_mid_unique hc (hslab true) (hmid true) (hslab false)
    (hmid false)
  simp [mid] at this

end Lyubashenko.Contraction
