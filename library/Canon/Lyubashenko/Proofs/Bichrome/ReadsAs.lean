import Canon.Lyubashenko.Proofs.Bichrome.KeptMoves
import Canon.Lyubashenko.Proofs.Bichrome.Reading
import Canon.Lyubashenko.Proofs.Contraction.MovesStrand
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.HalfTurn

/-!
# Words read on recoloured lines

A word without closing minima reads, below any upper part and on a line with other red colours, as
a word of slices with those colours.  Crossings, maxima, single curls and hence full turns of
bundles do so.

## Main definitions

* `Lyubashenko.Bichrome.ReadsAs`: a word reads as a word of slices from a line to a line.

## Main results

* `Lyubashenko.Bichrome.ReadsAs.append`: composites read as composites.
* `Lyubashenko.Bichrome.readsAs_cupFree`: crossings and maxima.
* `Lyubashenko.Bichrome.readsAs_curlWord`: curls.
* `Lyubashenko.Bichrome.readsAs_fullTurnWord`: full turns.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein.RibbonLevel

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Lists

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Events followed by events that close up the line above them close up the line below. -/
theorem valid_evs_append {g : List Ev} : ∀ {u : List (Slice κ (NoCoupon κ))}
    {s t : List (TangleEnd κ)}, IsPath s u t → Valid g (t.map Prod.snd) →
      Valid (evs u ++ g) (s.map Prod.snd)
  | [], _, _, h, hg => by obtain rfl := h; exact hg
  | ⟨l, x, r⟩ :: u, _, _, ⟨rfl, h⟩, hg => by
    have ih := valid_evs_append h hg
    have el : l.length = (l.map Prod.snd).length := (List.length_map _).symm
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      refine ⟨by simp [Slice.src, Generator.src], ?_⟩
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append, List.map_append,
        List.map_cons]
      rw [el, swapAt_append]
      simpa [Slice.tgt, Generator.tgt, evs, evOf] using ih
    | cup a =>
      refine ⟨by simp [Slice.src, Generator.src], ?_⟩
      simp only [Slice.src, Generator.src, List.nil_append, List.map_append]
      rw [el, insert2_append]
      simpa [Slice.tgt, Generator.tgt, evs, evOf, TangleEnd.flip] using ih
    | cap a =>
      refine ⟨by simp [Slice.src, Generator.src], ?_, ?_⟩
      · simp [Slice.src, Generator.src, TangleEnd.flip]
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append, List.map_append,
        List.map_cons]
      rw [el, erase2_append]
      simpa [Slice.tgt, Generator.tgt, evs, evOf] using ih

/-- A coupon-free path is a path with any coupons allowed. -/
theorem isPath_map_liftNoCoupon : ∀ {G : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)},
    IsPath s G t → IsPath s (G.map (Slice.liftNoCoupon (Coupon := Coupon))) t
  | [], _, _, h => h
  | ⟨l, g, r⟩ :: G, _, _, ⟨hs, h⟩ => by
    cases g with
    | coupon box => exact nomatch box
    | _ => exact ⟨hs, isPath_map_liftNoCoupon h⟩

variable (red : κ → Prop)

/-- The normal form depends on the outer strands only through their numbers. -/
theorem nf_whisker_congr {l r l' r' : List (TangleEnd κ)} (hl : l.length = l'.length)
    (hr : r.length = r'.length) : ∀ W : List (Slice κ Coupon),
      (nf red (W.map (Slice.whisker · l r))).ends = (nf red (W.map (Slice.whisker · l' r'))).ends ∧
      (nf red (W.map (Slice.whisker · l r))).vec = (nf red (W.map (Slice.whisker · l' r'))).vec ∧
      evs (nf red (W.map (Slice.whisker · l r))).word =
        evs (nf red (W.map (Slice.whisker · l' r'))).word
  | [] => ⟨rfl, rfl, rfl⟩
  | x :: W => by
    obtain ⟨e₁, e₂, e₃⟩ := nf_whisker_congr hl hr W
    have key : (low red (x.whisker l r)).ends = (low red (x.whisker l' r')).ends ∧
        (low red (x.whisker l r)).vec = (low red (x.whisker l' r')).vec ∧
        evs (low red (x.whisker l r)).word = evs (low red (x.whisker l' r')).word := by
      rcases hk : keep red x.gen with _ | g
      · rw [low_of_keep_none (x := x.whisker l r) hk, low_of_keep_none (x := x.whisker l' r') hk]
        exact ⟨rfl, rfl, evs_carryWord_congr (by simp [Slice.whisker, hl]) rfl
          (by simp [Slice.whisker, hr]) rfl⟩
      · rw [low_of_keep (x := x.whisker l r) hk, low_of_keep (x := x.whisker l' r') hk]
        refine ⟨rfl, rfl, ?_⟩
        cases g with
        | coupon box => exact nomatch box
        | _ => simp [evs, evOf, Slice.whisker, hl]
    simp only [List.map_cons, nf, Normal.below, evs_append, evs_map_whisker_right]
    exact ⟨by rw [key.1, e₁], by rw [key.2.1, e₁, e₂], by rw [key.2.2, e₃]⟩

theorem evs_halfTurnWord_congr {κ' : Type w} (o : Bool) :
    ∀ {r : List (TangleEnd κ)} {r' : List (TangleEnd κ')}, r.length = r'.length →
      evs (halfTurnWord o r) = evs (halfTurnWord o r')
  | [], [], _ => rfl
  | a :: r, a' :: r', h => by
    have e : r.length = r'.length := Nat.succ_injective (by simpa using h)
    have e₂ : r.reverse.length = r'.reverse.length := by simpa using e
    simp only [halfTurnWord, evs_append, evs_map_whisker, evs_halfTurnWord_congr o e,
      evs_braidWord_congr o e₂ (t := [a]) (t' := [a']) rfl]
    rfl

theorem cupFree_halfTurnWord (o : Bool) : ∀ r : List (TangleEnd κ), CupFree (halfTurnWord o r)
  | [] => by simp [CupFree, halfTurnWord]
  | a :: r => by
    rw [halfTurnWord]
    exact (cupFree_braidWord _ _ _).append ((cupFree_halfTurnWord o r).map_whisker _ _)

theorem map_liftNoCoupon_halfTurnWord (o : Bool) : ∀ r : List (TangleEnd κ),
    (halfTurnWord o r).map (Slice.liftNoCoupon (Coupon := Coupon)) = halfTurnWord o r
  | [] => rfl
  | a :: r => by
    simp only [halfTurnWord, List.map_append, map_liftNoCoupon_whisker,
      map_liftNoCoupon_halfTurnWord o r, map_liftNoCoupon_braidWord]

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (red : C → Prop)

/-- Below every upper part, the normal form of `W` on the line `L` reads as the word `V` from `L`
to `T`. -/
structure ReadsAs (W : List (Sl C)) (L : List (TangleEnd C)) (V : List (Sl C))
    (T : List (TangleEnd C)) : Prop where
  /-- The word that is read leads from the line to the other. -/
  path : IsPath L V T
  /-- The lowered ends are created from no points. -/
  vec : IsPath [] (nf red W).vec (nf red W).ends
  /-- Events that close up the upper line close up the lower one. -/
  valid : ∀ (g : List Ev) (R : List (TangleEnd C)), Valid g ((T ++ R).map Prod.snd) →
    Valid (evs (nf red W).word ++ g) ((L ++ ((nf red W).ends ++ R)).map Prod.snd)
  /-- Colours fit below as they fit above. -/
  fit : ∀ (g : List Ev) (R : List (TangleEnd C)), Valid g ((T ++ R).map Prod.snd) →
    (Fit (mate (evs (nf red W).word ++ g)) (L ++ ((nf red W).ends ++ R)) ↔
      Fit (mate g) (T ++ R))
  /-- The family below is the family above pulled back along the word. -/
  value : ∀ (g : List Ev) (R : List (TangleEnd C)), Valid g ((T ++ R).map Prod.snd) →
    Fit (mate g) (T ++ R) →
      pullW ((nf red W).vec.map (Slice.whisker · L R))
          (zv j α (evs (nf red W).word ++ g)) (L ++ R) =
        pullW (V.map (Slice.whisker · [] R)) (zv j α g) (L ++ R)

variable {j α red}

/-- Composites read as composites. -/
theorem ReadsAs.append {W W' V V' : List (Sl C)} {L M T : List (TangleEnd C)}
    (h : ReadsAs j α red W L V M) (h' : ReadsAs j α red W' M V' T) :
    ReadsAs j α red (W ++ W') L (V ++ V') T := by
  set B := (nf red W).ends
  set B' := (nf red W').ends with hB'
  have hends : (nf red (W ++ W')).ends = B ++ B' := by simp [nf_append, Normal.below, B, B']
  have hword : ∀ g, evs (nf red (W ++ W')).word ++ g =
      evs (nf red W).word ++ (evs (nf red W').word ++ g) := by
    simp [nf_append, Normal.below, evs_append]
  have hV : ∀ {g R}, Valid g ((T ++ R).map Prod.snd) →
      Valid (evs (nf red W').word ++ g) ((M ++ (B' ++ R)).map Prod.snd) := h'.valid _ _
  refine ⟨h.path.append h'.path, ?_, fun g R hg => ?_, fun g R hg => ?_, fun g R hg hf => ?_⟩
  · rw [hends]
    simpa [nf_append, Normal.below, B, B'] using h'.vec.append
      (by simpa using h.vec.whisker [] B')
  · rw [hends, hword, List.append_assoc]
    exact h.valid _ _ (hV hg)
  · rw [hends, hword, List.append_assoc, h.fit _ _ (hV hg)]
    exact h'.fit g R hg
  · have hf' := (h'.fit g R hg).2 hf
    have e := h.value _ _ (hV hg) hf'
    have pv : IsPath (L ++ R) ((nf red W').vec.map (Slice.whisker · L R)) (L ++ (B' ++ R)) := by
      simpa [B'] using h'.vec.whisker L R
    have hcomm := pullW_comm h.path (v := (nf red W').vec.map (Slice.whisker · [] R))
      (R := R) (R' := B' ++ R) (by simpa [B'] using h'.vec.whisker [] R)
      (zv j α (evs (nf red W').word ++ g))
    refine Eq.trans ?_ ((pullW_congr pv e).trans ?_)
    · rw [hword]
      simp [nf_append, Normal.below, pullW_append, Function.comp_def, Slice.whisker_whisker, B']
    refine Eq.trans ?_ (hcomm.symm.trans ?_)
    · simp [Function.comp_def, Slice.whisker_whisker]
    rw [List.map_append, pullW_append]
    refine Eq.trans ?_ (pullW_congr (by simpa using h.path.whisker [] R) (h'.value g R hg hf))
    simp [Function.comp_def, Slice.whisker_whisker]

/-- A word without red minima reads as any word with its normal form on recoloured lines. -/
theorem readsAs_of_no_red_cup {W V : List (Sl C)} {L T : List (TangleEnd C)}
    (hV : IsPath L V T) (hs : IsSeparated red V)
    (hc : ∀ x ∈ V, ∀ a, keep red x.gen ≠ some (.cup a))
    (he : (nf red W).ends = (nf red V).ends) (hv : (nf red W).vec = (nf red V).vec)
    (hw : evs (nf red W).word = evs (nf red V).word) : ReadsAs j α red W L V T := by
  have r := reads_nf hV hs
  have hcf : CupFree (nf red V).word := cupFree_nf hc
  have hp : ∀ R, IsPath (L ++ ((nf red V).ends ++ R))
      ((nf red V).word.map (Slice.whisker · [] R)) (T ++ R) := fun R => by
    simpa using r.word.whisker [] R
  refine ⟨hV, ?_, fun g R hg => ?_, fun g R hg => ?_, fun g R hg _ => ?_⟩
  · rw [hv, he]
    exact r.vec
  · rw [hw, he, ← evs_map_whisker_right (nf red V).word R]
    exact valid_evs_append (hp R) hg
  · rw [hw, he, ← evs_map_whisker_right (nf red V).word R]
    exact fit_cupFree_iff g (hp R) (hcf.map_whisker _ _)
  · rw [hw, hv]
    exact pullW_nf red g hV hs hc R

/-- Crossings and maxima read as the slices of the same events. -/
theorem readsAs_cupFree {G G' : List (Slice C (NoCoupon C))} (hG : CupFree G) (hG' : CupFree G')
    (he : evs G = evs G') {L T : List (TangleEnd C)} (hp : IsPath L G' T) :
    ReadsAs j α red (G.map Slice.liftNoCoupon) L (G'.map Slice.liftNoCoupon) T := by
  have n := nf_lift (Coupon := Box C) (red := red) (w := G) (fun z hz a ha => absurd ha (hG z hz a))
  have n' := nf_lift (Coupon := Box C) (red := red) (w := G') (fun z hz a ha => absurd ha (hG' z hz a))
  have hk : ∀ x ∈ G'.map (Slice.liftNoCoupon (Coupon := Box C)), ∃ g, keep red x.gen = some g ∧
      ∀ a, g ≠ .cup a := by
    intro x hx
    obtain ⟨⟨l, g, r⟩, hz, rfl⟩ := List.mem_map.1 hx
    refine ⟨g, ?_, hG' _ hz⟩
    cases g with
    | coupon box => exact nomatch box
    | cup a => exact absurd rfl (hG' _ hz a)
    | _ => rfl
  refine readsAs_of_no_red_cup (isPath_map_liftNoCoupon hp) (fun x hx h => ?_) (fun x hx a h => ?_)
    (by rw [n, n']) (by rw [n, n']) (by rw [n, n']; exact he) <;>
  obtain ⟨g, hg, hg'⟩ := hk x hx
  · simp [hg] at h
  · exact hg' a (Option.some.inj (hg.symm.trans h))

/-- A curl reads as the curl of the colour on its strand. -/
theorem readsAs_curlWord {a a' : TangleEnd C} (o : Bool) (hd : a'.2 = a.2)
    (hblue : ¬ red a.1 → a' = a) {l r l' r' : List (TangleEnd C)} (hl : l'.length = l.length)
    (hr : r'.length = r.length) :
    ReadsAs j α red ((curlWord a o).map (Slice.whisker · l r)) (l' ++ a' :: r')
      ((curlWord a' o).map (Slice.whisker · l' r')) (l' ++ a' :: r') := by
  have hp : IsPath (l' ++ a' :: r') ((curlWord (Coupon := Box C) a' o).map
      (Slice.whisker · l' r')) (l' ++ a' :: r') := (isPath_curlWord a' o).whisker l' r'
  by_cases hred : red a.1
  swap
  · obtain rfl := hblue hred
    obtain ⟨e₁, e₂, e₃⟩ := nf_whisker_congr red hl.symm hr.symm (curlWord (Coupon := Box C) a' o)
    refine readsAs_of_no_red_cup hp (fun x hx h => ?_) (fun x hx b h => ?_) e₁ e₂ e₃ <;>
      simp only [curlWord, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx <;>
      rcases hx with rfl | rfl | rfl
    · simp [block, Slice.whisker, Generator.src, Generator.tgt, dualEnds, hred, TangleEnd.flip]
    · simp [Slice.whisker, keep] at h
    · simp [Slice.whisker, keep] at h
    · simp [Slice.whisker, keep, hred] at h
    · simp [Slice.whisker, keep] at h
    · simp [Slice.whisker, keep] at h
  -- a red curl is kept and continues its strand
  let G : List (Slice C (NoCoupon C)) := (curlWord a o).map (Slice.whisker · l r)
  have hG : (curlWord a o).map (Slice.whisker · l r) =
      G.map (Slice.liftNoCoupon (Coupon := Box C)) := by
    simp [G, Slice.liftNoCoupon, Generator.liftNoCoupon, Slice.whisker]
  have n := nf_lift (Coupon := Box C) (red := red) (w := G) fun z hz b hb => by
    simp only [G, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp [Slice.whisker] at hb
    exact hb ▸ hred
  have hev : evs G = [.cup (l'.length + 1) a'.2, .cross l'.length o, .cap (l'.length + 1)] := by
    simp [G, evs, evOf, Slice.whisker, hl, hd]
  rw [hG]
  have hvalid : ∀ (g : List Ev) (R : List (TangleEnd C)),
      Valid g ((l' ++ a' :: r' ++ R).map Prod.snd) →
      Valid (evs G ++ g) ((l' ++ a' :: r' ++ R).map Prod.snd) := fun g R hg => by
    have := valid_evs_append
      ((isPath_curlWord (Coupon := NoCoupon C) a' o).whisker l' (r' ++ R))
      (g := g) (by simpa using hg)
    rw [hev]
    simpa [evs, evOf, Slice.whisker] using this
  have hne : ∀ (g : List Ev) (R : List (TangleEnd C)),
      Valid g ((l' ++ a' :: r' ++ R).map Prod.snd) → mate g l'.length ≠ l'.length :=
    fun g R hg => hg.mate.ne (by simp)
  refine ⟨hp, by rw [n]; rfl, fun g R hg => ?_, fun g R hg => ?_, fun g R hg hf => ?_⟩
  · rw [n]
    exact hvalid g R hg
  · rw [n]
    have hm : ∀ i, mate (evs G ++ g) i = mate g i := by
      rw [hev]
      exact mate_curlRight (hne g R hg)
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · simpa [hm] using h i (by simpa using hi)
    · simpa [hm] using h i (by simpa using hi)
  · rw [n]
    simp only [List.map_nil, pullW_nil]
    obtain ⟨c1, c2⟩ := mate_curlRight_inner (o := o) (hne g R hg)
    have hcol : joinColour (.cross l'.length o :: .cap (l'.length + 1) :: g)
        (l' ++ a' :: (r' ++ R)) (l'.length + 1) = a'.1 := by
      rw [joinColour, c2]
      have h := hf l'.length (by simp)
      have hlt : mate g l'.length < (l' ++ a' :: (r' ++ R)).length := by
        simpa using hg.mate.lt l'.length (by simp)
      simp only [List.append_assoc, List.cons_append] at h
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem hlt] at h
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
      simp [endAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, h]
    have e1 := zv_cup_join_succ (j := j) (α := α) _ a'.2 l' (r' ++ R) a' c1
    rw [hcol] at e1
    have p1 : IsPath (l' ++ a' :: (r' ++ R)) [(⟨l' ++ [a'], .cup a', r' ++ R⟩ : Sl C)]
        (l' ++ a' :: a' :: a'.flip :: (r' ++ R)) := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have p2 : IsPath (l' ++ a' :: a' :: a'.flip :: (r' ++ R))
        [(⟨l', .crossing a' a' o, a'.flip :: (r' ++ R)⟩ : Sl C)]
        (l' ++ a' :: a' :: a'.flip :: (r' ++ R)) := ⟨rfl, rfl⟩
    have e := e1.trans (pullW_congr p1 ((zv_cross_append _ o l' _ a' a').trans
      (pullW_congr p2 (zv_cap_succ g l' (r' ++ R) a' a' a'.flip))))
    rw [hev]
    refine eq_of_line_eq (show l' ++ a' :: r' ++ R = l' ++ a' :: (r' ++ R) by simp) ?_
    simpa [curlWord, Slice.whisker, List.append_assoc, pullW_cons] using e

/-- Curls on the strands of a bundle read as curls on recoloured strands. -/
theorem readsAs_curlsEachWord (o : Bool) : ∀ {s s' : List (TangleEnd C)},
    Recoloured red s s' → ∀ {l r l' r' : List (TangleEnd C)}, l'.length = l.length →
      r'.length = r.length →
      ReadsAs j α red ((curlsEachWord o s).map (Slice.whisker · l r)) (l' ++ (s' ++ r'))
        ((curlsEachWord o s').map (Slice.whisker · l' r')) (l' ++ (s' ++ r'))
  | _, _, .nil, l, r, l', r', _, _ => by
    simpa [curlsEachWord] using
      readsAs_cupFree (G := ([] : List (Slice C (NoCoupon C)))) (G' := [])
        (by simp [CupFree]) (by simp [CupFree]) rfl (rfl : IsPath (l' ++ r') [] (l' ++ r'))
  | _, _, .cons (a := a) (b := a') (l₁ := s) (l₂ := s') hab t, l, r, l', r', hl, hr => by
    have h₁ := readsAs_curlWord (j := j) (α := α) (red := red) (a := a) (a' := a') o hab.1.symm
      (fun h => (hab.2 h).symm) (l := l) (l' := l') (r := s ++ r) (r' := s' ++ r') hl
      (by simp [hr, t.length_eq])
    have h₂ := readsAs_curlsEachWord o t (l := l ++ [a]) (r := r) (l' := l' ++ [a']) (r' := r')
      (by simp [hl]) hr
    simpa [curlsEachWord, Function.comp_def, Slice.whisker_whisker] using
      h₁.append (by simpa using h₂)

/-- A full turn reads as the full turn of the recoloured strands. -/
theorem readsAs_fullTurnWord (o : Bool) {s s' : List (TangleEnd C)} (hs : Recoloured red s s')
    (r r' : List (TangleEnd C)) (hr : r'.length = r.length) :
    ReadsAs j α red ((fullTurnWord o s).map (Slice.whisker · [] r)) (s' ++ r')
      ((fullTurnWord o s').map (Slice.whisker · [] r')) (s' ++ r') := by
  have hlen : s.length = s'.length := hs.length_eq.symm
  have half : ∀ {x x' : List (TangleEnd C)}, x.length = x'.length →
      ReadsAs j α red ((halfTurnWord o x).map (Slice.whisker · [] r)) (x'.reverse ++ r')
        ((halfTurnWord o x').map (Slice.whisker · [] r')) (x' ++ r') := by
    intro x x' h
    have key :=
      readsAs_cupFree (j := j) (α := α) (red := red)
        ((cupFree_halfTurnWord o x).map_whisker [] r)
        ((cupFree_halfTurnWord o x').map_whisker [] r')
        (by simp [evs_halfTurnWord_congr o h])
        (by simpa using (isPath_halfTurnWord o x').whisker [] r')
    rw [map_liftNoCoupon_whisker, map_liftNoCoupon_halfTurnWord, map_liftNoCoupon_whisker,
      map_liftNoCoupon_halfTurnWord] at key
    exact key
  have h₁ := half (x := s.reverse) (x' := s'.reverse) (by simpa using hlen)
  have h₂ := readsAs_curlsEachWord (j := j) (α := α) (red := red) o
    (List.forall₂_reverse_iff.2 hs) (l := []) (l' := []) (r := r) (r' := r') rfl hr
  have h₃ := half hlen
  simp only [List.reverse_reverse, List.nil_append] at h₁ h₂
  simpa [fullTurnWord] using h₁.append (h₂.append h₃)

end Lyubashenko.Bichrome
