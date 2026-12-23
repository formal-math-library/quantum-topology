import Canon.Lyubashenko.Proofs.Bichrome.MappedReading
import Canon.Lyubashenko.Proofs.Bichrome.ReadsAs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourSubstitution

/-!
# The minima of one red colour lowered as blue minima

A map of colours sends one red colour to a blue one and fixes the others.  If no minimum of that
colour closes an arc on itself, the normal form of a word and that of the word with mapped colours
are related: the second has further ends, created from those of the first by a word of minima and
of the colours that are blue.

## Main definitions

* `Lyubashenko.Bichrome.IsBlueing`: the hypotheses on the map of colours.

## Main results

* `Lyubashenko.Bichrome.IsBlueing.exists_related`: the two normal forms are related.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u}

/-- The map of colours sends the red colour `c` to a blue one and keeps the other colours with
their kinds. -/
structure IsBlueing (red red' : C → Prop) (σ : C → C) (c : C) : Prop where
  /-- The colour that is changed is red. -/
  red_colour : red c
  /-- Its image is blue. -/
  blue : ¬ red' (σ c)
  /-- The other colours are fixed. -/
  fix : ∀ X, X ≠ c → σ X = X
  /-- The other colours keep their kinds. -/
  kind : ∀ X, X ≠ c → (red' X ↔ red X)

namespace IsBlueing

variable {red red' : C → Prop} {σ : C → C} {c : C}

theorem ne_of_blue (hσ : IsBlueing red red' σ c) {X : C} (h : ¬ red X) : X ≠ c :=
  fun e => h (e ▸ hσ.red_colour)

theorem blue_of_blue (hσ : IsBlueing red red' σ c) {X : C} (h : ¬ red X) : ¬ red' X :=
  fun h' => h ((hσ.kind X (hσ.ne_of_blue h)).1 h')

theorem map_eq_self (hσ : IsBlueing red red' σ c) {s : List (TangleEnd C)}
    (h : ∀ a ∈ s, ¬ red a.1) : s.map (Prod.map σ _root_.id) = s :=
  map_ends_eq_self fun a ha => hσ.fix a.1 (hσ.ne_of_blue (h a ha))

end IsBlueing

/-- Crossings of bundles with mapped colours. -/
theorem map_mapColours_braidWord {κ : Type u} {κ' : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (f : κ → κ')
    (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))) (o : Bool) :
    ∀ s t : List (TangleEnd κ), (braidWord o s t).map (Slice.mapColours f g) =
      braidWord o (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))
  | [], _ => rfl
  | a :: s, t => by
    simp [braidWord, map_mapColours_whisker f g, map_mapColours_passRight f g,
      map_mapColours_braidWord f g o s t]

/-- Carrying words with mapped colours. -/
theorem map_mapColours_carryWord {κ : Type u} {κ' : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (f : κ → κ')
    (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))
    (l s r b t : List (TangleEnd κ)) :
    (carryWord l s r b t).map (Slice.mapColours f g) =
      carryWord (l.map (Prod.map f _root_.id)) (s.map (Prod.map f _root_.id))
        (r.map (Prod.map f _root_.id)) (b.map (Prod.map f _root_.id))
        (t.map (Prod.map f _root_.id)) := by
  simp [carryWord, map_mapColours_whisker f g, map_mapColours_braidWord f g,
    map_mapColours_capsWord f g]

/-- An end at a place of a recoloured line has its colour if that is blue. -/
theorem Recoloured.getElem?_of_blue {κ : Type u} {red : κ → Prop} :
    ∀ {S L : List (TangleEnd κ)}, Recoloured red S L → ∀ {n : ℕ} {X : κ}, ¬ red X →
      S[n]?.map Prod.fst = some X → L[n]?.map Prod.fst = some X
  | _, _, .nil, _, _, _, h => by simp at h
  | _, _, .cons hab t, 0, X, hX, h => by
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h ⊢
    rw [← hab.2 (h.symm ▸ hX), h]
  | _, _, .cons hab t, n + 1, X, hX, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact Recoloured.getElem?_of_blue t hX h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [HasZeroMorphisms C]

/-- A slice with mapped colours, the coupons with fixed ends kept. -/
abbrev blueSlice (σ : C → C) : Sl C → Sl C :=
  Slice.mapColours σ (fun {_ _} box => substituteBox σ box)

/-- A generator with fixed ends is fixed. -/
theorem mapColours_gen_eq_self {σ : C → C} {g : Generator C (Box C)}
    (h : ∀ a ∈ g.src ++ g.tgt, σ a.1 = a.1) :
    g.mapColours σ (fun {_ _} box => substituteBox σ box) = g := by
  cases g with
  | crossing a b o =>
    obtain ⟨ha, hb⟩ : σ a.1 = a.1 ∧ σ b.1 = b.1 :=
      ⟨h a (by simp [Generator.src]), h b (by simp [Generator.src])⟩
    simp [Generator.mapColours, Prod.map, ha, hb]
  | cap a =>
    have ha : σ a.1 = a.1 := h a (by simp [Generator.src])
    simp [Generator.mapColours, Prod.map, ha]
  | cup a =>
    have ha : σ a.1 = a.1 := h a (by simp [Generator.tgt])
    simp [Generator.mapColours, Prod.map, ha]
  | @coupon s t box =>
    exact congrArg (fun a : CouponLabel C (CouponColour C) =>
      (Generator.coupon a.box : Generator C (Box C)))
      (CouponLabel.mapColours_substituteBox (σ := σ) ⟨s, t, box⟩ h)

namespace IsBlueing

variable {red red' : C → Prop} {σ : C → C} {c : C}

omit [HasZeroMorphisms C] in
/-- The ends of a generator with a blue block are blue. -/
theorem not_red_src_tgt {g : Generator C (Box C)} (h : ∀ a ∈ block g, ¬ red a.1) :
    ∀ a ∈ g.src ++ g.tgt, ¬ red a.1 := fun a ha => by
  rcases List.mem_append.1 ha with ha | ha
  · exact h a.flip (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem ha)))
  · exact h a (List.mem_append_right _ ha)

/-- A lowered generator is fixed. -/
theorem mapColours_lowered (hσ : IsBlueing red red' σ c) {g : Generator C (Box C)}
    (h : ∀ a ∈ block g, ¬ red a.1) :
    g.mapColours σ (fun {_ _} box => substituteBox σ box) = g :=
  mapColours_gen_eq_self fun a ha => hσ.fix a.1 (hσ.ne_of_blue (not_red_src_tgt h a ha))

omit [HasZeroMorphisms C] in
/-- A lowered generator stays lowered. -/
theorem keep_lowered (hσ : IsBlueing red red' σ c) {g : Generator C (Box C)}
    (hk : keep red g = none) (h : ∀ a ∈ block g, ¬ red a.1) : keep red' g = none := by
  cases g with
  | crossing a b o => simp [keep] at hk
  | cap a => simp [keep] at hk
  | cup a =>
    have ha : ¬ red' a.1 :=
      hσ.blue_of_blue (not_red_src_tgt h a (by simp [Generator.tgt, Generator.src]))
    simp [keep, ha]
  | coupon box => rfl

/-- Other kept generators stay kept. -/
theorem keep_kept (hσ : IsBlueing red red' σ c) {g : Generator C (Box C)}
    {y : Generator C (NoCoupon C)} (hk : keep red g = some y)
    (hy : ∀ a, y = .cup a → a.1 ≠ c) :
    keep red' (g.mapColours σ (fun {_ _} box => substituteBox σ box)) =
      some (y.mapColours σ (fun {_ _} box => nomatch box)) := by
  cases g with
  | crossing a b o => cases hk; rfl
  | cap a => cases hk; rfl
  | cup a =>
    have ha : red a.1 := by
      simp only [keep] at hk
      split_ifs at hk with h
      exact h
    simp only [keep, ha, if_true, Option.some.injEq] at hk
    subst hk
    have hne := hy a rfl
    have : red' (σ a.1) := by rw [hσ.fix _ hne]; exact (hσ.kind _ hne).2 ha
    simp [Generator.mapColours, keep, this]
  | coupon box => simp [keep] at hk

/-- The word with mapped colours is separated. -/
theorem isSeparated_blueSlice (hσ : IsBlueing red red' σ c) {W : List (Sl C)}
    (sW : IsSeparated red W) : IsSeparated red' (W.map (blueSlice σ)) := by
  intro z hz hk a ha
  obtain ⟨⟨l, g, r⟩, hx, rfl⟩ := List.mem_map.1 hz
  simp only [Slice.mapColours] at hk ha
  rcases hk₀ : keep red g with _ | y
  · have hb : ∀ a ∈ block g, ¬ red a.1 := sW _ hx hk₀
    rw [hσ.mapColours_lowered hb] at ha
    exact hσ.blue_of_blue (hb a ha)
  · by_cases hy : ∀ a, y = .cup a → a.1 ≠ c
    · rw [hσ.keep_kept hk₀ hy] at hk
      exact absurd hk (by simp)
    · push Not at hy
      obtain ⟨e, rfl, he⟩ := hy
      obtain rfl : g = .cup e := (liftNoCoupon_of_keep hk₀).symm
      simp only [Generator.mapColours, block, Generator.src, Generator.tgt, dualEnds, List.map_nil,
        List.reverse_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simpa [TangleEnd.flip, Prod.map, he] using hσ.blue

end IsBlueing

variable [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

/-- Blue ends at the right of the line move to the ends. -/
theorem Related.shift {S b R B₁ B₂ : List (TangleEnd C)} {Φ₁ Φ₂ : List (Sl C)}
    {G₁ G₂ : List (Slice C (NoCoupon C))} (hb : ∀ a ∈ b, ¬ red a.1)
    (h : Related j α red (S ++ b) R B₁ B₂ Φ₁ Φ₂ G₁ G₂) :
    Related j α red S (b ++ R) (b ++ B₁) (b ++ B₂) (Φ₁.map (Slice.whisker · b []))
      (Φ₂.map (Slice.whisker · b [])) G₁ G₂ := by
  have up : ∀ {B Φ G}, IsUpper red (S ++ b) R B Φ G →
      IsUpper red S (b ++ R) (b ++ B) (Φ.map (Slice.whisker · b [])) G := fun {B Φ G} u =>
    ⟨by simpa using u.create.whisker b [], by simpa using u.word,
      fun a ha => (List.mem_append.1 ha).elim (hb a) (u.blue a)⟩
  refine ⟨up h.fst, up h.snd, fun L hL => ?_, fun L hL hf => ?_⟩
  · simpa using h.fit (L ++ b) (hL.append (.refl b))
  · have e := h.value (L ++ b) (hL.append (.refl b)) (by simpa using hf)
    refine eq_of_line_eq (List.append_assoc L b R).symm ?_
    simpa [Function.comp_def, Slice.whisker_whisker] using e

/-- A word that creates the common ends is put below both parts. -/
theorem Related.precomp {S R R' B₁ B₂ : List (TangleEnd C)} {Φ₀ Φ₁ Φ₂ : List (Sl C)}
    {G₁ G₂ : List (Slice C (NoCoupon C))} (hΦ : IsPath R' Φ₀ R)
    (h : Related j α red S R B₁ B₂ Φ₁ Φ₂ G₁ G₂) :
    Related j α red S R' B₁ B₂ (Φ₀ ++ Φ₁) (Φ₀ ++ Φ₂) G₁ G₂ := by
  refine ⟨⟨hΦ.append h.fst.create, h.fst.word, h.fst.blue⟩,
    ⟨hΦ.append h.snd.create, h.snd.word, h.snd.blue⟩, h.fit, fun L hL hf => ?_⟩
  rw [List.map_append, List.map_append, pullW_append, pullW_append]
  exact pullW_congr (t := L ++ R) (by simpa using hΦ.whisker L []) (h.value L hL hf)

/-- Related parts compose. -/
theorem Related.trans {S R B₁ B₂ B₃ : List (TangleEnd C)} {Φ₁ Φ₂ Φ₃ : List (Sl C)}
    {G₁ G₂ G₃ : List (Slice C (NoCoupon C))}
    (h : Related j α red S R B₁ B₂ Φ₁ Φ₂ G₁ G₂)
    (h' : Related j α red S R B₂ B₃ Φ₂ Φ₃ G₂ G₃) :
    Related j α red S R B₁ B₃ Φ₁ Φ₃ G₁ G₃ :=
  ⟨h.fst, h'.snd, fun L hL => (h.fit L hL).trans (h'.fit L hL),
    fun L hL hf => (h.value L hL hf).trans (h'.value L hL ((h.fit L hL).1 hf))⟩

/-- A minimum of a blue colour that continues an arc, kept and lowered. -/
theorem related_blue_cup {l r E : List (TangleEnd C)} {a : TangleEnd C}
    {G : List (Slice C (NoCoupon C))} (ha : ¬ red a.1) (hE : ∀ e ∈ E, ¬ red e.1)
    (hG : IsPath (l ++ a :: a.flip :: r ++ E) G [])
    (hm : mate (evs G) l.length ≠ l.length + 1) :
    Related j α red (l ++ r) E E ([a, a.flip] ++ E) [] [⟨[], .cup a, E⟩]
      (⟨l, .cup a, r ++ E⟩ :: G)
      ((carryWord l [] r [a, a.flip] [a, a.flip]).map (Slice.whisker · [] E) ++ G) := by
  set b : List (TangleEnd C) := [a, a.flip]
  have hbb : ∀ e ∈ b, ¬ red e.1 := by
    simp only [b, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha, ha⟩
  have hcp : IsPath ((l ++ r ++ b) ++ E)
      ((carryWord (Coupon := NoCoupon C) l [] r b b).map (Slice.whisker · [] E))
      (l ++ a :: a.flip :: r ++ E) := by
    simpa [b, dualEnds] using (isPath_carryWord (Coupon := NoCoupon C) l [] r b).whisker [] E
  have u₁ : IsUpper red (l ++ r) E E [] (⟨l, .cup a, r ++ E⟩ :: G) :=
    ⟨rfl, ⟨by simp [Slice.src, Generator.src],
      by simpa [Slice.tgt, Generator.tgt] using hG⟩, hE⟩
  have u₂ : IsUpper red (l ++ r) E (b ++ E) [⟨[], .cup a, E⟩]
      ((carryWord l [] r b b).map (Slice.whisker · [] E) ++ G) :=
    ⟨by simp [IsPath, b, Slice.src, Slice.tgt, Generator.src, Generator.tgt],
      by simpa using hcp.append hG,
      fun e he => (List.mem_append.1 he).elim (hbb e) (hE e)⟩
  have key : ∀ L, Recoloured red (l ++ r) L → ∃ l' r', L = l' ++ r' ∧ l'.length = l.length ∧
      r'.length = r.length ∧ Valid (evs G) ((l' ++ b ++ r' ++ E).map Prod.snd) ∧
      Recoloured red ((l ++ r) ++ E) ((l' ++ r') ++ E) := by
    intro L hL
    obtain ⟨l', r', rfl, hl, hr⟩ := hL.of_append
    refine ⟨l', r', rfl, hl.length_eq, hr.length_eq, ?_, (hl.append hr).append (.refl E)⟩
    simpa [b, hl.map_snd, hr.map_snd] using valid_evs hG
  -- the colour of the arc that is continued
  have hcol : ∀ {l' r' : List (TangleEnd C)}, l'.length = l.length →
      Recoloured red ((l ++ r) ++ E) ((l' ++ r') ++ E) →
      joinColour (evs G) ((l' ++ r') ++ E) l.length = a.1 ∧
        ((l' ++ r') ++ E)[del2 l.length (mate (evs G) l.length)]?.map Prod.fst = some a.1 := by
    intro l' r' hl hL
    have hV : Valid (evs G) (insert2 ((l ++ (r ++ E)).map Prod.snd) l.length a.2 !a.2) := by
      have e : insert2 ((l ++ (r ++ E)).map Prod.snd) l.length a.2 (!a.2) =
          (l ++ a :: a.flip :: r ++ E).map Prod.snd := by
        rw [List.map_append, ← List.length_map (f := Prod.snd) (as := l), insert2_append]
        simp [TangleEnd.flip]
      exact e ▸ valid_evs hG
    have hp := del2_mate_lt (by simp) hV hm
    rw [List.length_map] at hp
    have hne : mate (evs G) l.length ≠ l.length := (valid_evs hG).mate.ne (by simp)
    have hf := fit_evs hG l.length (by simp)
    rw [List.append_assoc l (a :: a.flip :: r) E, List.cons_append, List.cons_append,
      ← insert2_append l (r ++ E) a a.flip, ← ins2_del2 hne hm, getElem?_insert2 (by simp),
      getElem?_insert2_left (by simp), getElem?_map_joinColour hp] at hf
    have hX : joinColour (evs G) (l ++ (r ++ E)) l.length = a.1 := by simpa using hf
    have h₀ : ((l ++ r) ++ E)[del2 l.length (mate (evs G) l.length)]?.map Prod.fst = some a.1 := by
      rw [List.append_assoc, getElem?_map_joinColour hp, hX]
    have h₁ := hL.getElem?_of_blue ha h₀
    refine ⟨?_, h₁⟩
    obtain ⟨e, he, hea⟩ := Option.map_eq_some_iff.1 h₁
    simp only [List.append_assoc] at he
    simp [joinColour, endAt, List.getD_eq_getElem?_getD, he, hea]
  have read : ∀ {l' r' : List (TangleEnd C)}, l'.length = l.length → r'.length = r.length →
      ReadsAs j α red [(⟨l, .cup a, r⟩ : Sl C)] (l' ++ r') [⟨l', .cup a, r'⟩]
        (l' ++ b ++ r') := by
    intro l' r' hl hr
    have hk : ∀ p q : List (TangleEnd C), keep red (⟨p, .cup a, q⟩ : Sl C).gen = none :=
      fun _ _ => by simp [keep, ha]
    refine readsAs_of_no_red_cup
      (by simp [IsPath, b, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (fun x hx _ e he => ?_) (fun x hx e => ?_) ?_ ?_ ?_
    · obtain rfl := List.mem_singleton.1 hx
      refine hbb e ?_
      simpa [block, b, Generator.src, Generator.tgt, dualEnds] using he
    · obtain rfl := List.mem_singleton.1 hx
      simp [keep, ha]
    all_goals
      rw [nf_singleton, nf_singleton, low_of_keep_none (hk l r), low_of_keep_none (hk l' r')]
    exact evs_carryWord_congr hl.symm rfl hr.symm rfl
  have hlow : nf red [(⟨l, .cup a, r⟩ : Sl C)] =
      (⟨b, [⟨[], .cup a, []⟩], carryWord l [] r b b⟩ : Normal C (Box C)) := by
    rw [nf_singleton, low_of_keep_none (x := (⟨l, .cup a, r⟩ : Sl C)) (by simp [keep, ha])]
    simp [block, blockWord, b, Generator.src, Generator.tgt, dualEnds, cupsWord]
  refine ⟨u₁, u₂, fun L hL => ?_, fun L hL hf => ?_⟩
  all_goals
    obtain ⟨l', r', rfl, hl, hr, hv, hLE⟩ := key L hL
    obtain ⟨hjc, hget⟩ := hcol hl hLE
    have hi : l.length ≤ ((l' ++ r') ++ E).length := by simp [hl]
    have hins : insert2 ((l' ++ r') ++ E) l.length (a.1, a.2) (a.1, !a.2) =
        l' ++ b ++ r' ++ E := by
      rw [List.append_assoc, ← hl, insert2_append]
      simp [b, TangleEnd.flip]
    have hvd : Valid (evs G)
        (insert2 (((l' ++ r') ++ E).map Prod.snd) l.length a.2 !a.2) := by
      have : (insert2 ((l' ++ r') ++ E) l.length (a.1, a.2) (a.1, !a.2)).map Prod.snd =
          insert2 (((l' ++ r') ++ E).map Prod.snd) l.length a.2 !a.2 := by
        simp [Contraction.insert2, List.map_take, List.map_drop]
      rw [← this, hins]
      exact hv
    have hfit : Fit (mate (.cup l.length a.2 :: evs G)) ((l' ++ r') ++ E) ↔
        Fit (mate (evs G)) (l' ++ b ++ r' ++ E) := by
      rw [← hins]
      exact ⟨fun h => h.insert2_join a.2 a.1 hi hm hvd hget, fun h => fit_cup hi (hins ▸ hv) h⟩
    have h₂ := read hl hr
  · have := h₂.fit (evs G) E hv
    rw [hlow] at this
    simp only [evs_cons, evOf, evs_append, evs_map_whisker_right]
    exact hfit.trans this.symm
  · have e := h₂.value (evs G) E hv (hfit.1 (by simpa [evs_cons, evOf] using hf))
    rw [hlow] at e
    simp only [evs_cons, evOf, evs_append, evs_map_whisker_right, List.map_nil, pullW_nil]
    refine Eq.trans ?_ (Eq.trans e.symm (by simp [Slice.whisker]))
    have e₁ := zv_cup_join (j := j) (α := α) (evs G) a.2 l' (r' ++ E) (hl.symm ▸ hm)
    rw [hl, show l' ++ (r' ++ E) = (l' ++ r') ++ E by simp, hjc] at e₁
    simpa [Slice.whisker] using e₁

namespace IsBlueing

variable {red' : C → Prop} {σ : C → C} {c : C}

/-- **The minima of the changed colour are lowered**, if none of them closes an arc on itself. -/
theorem exists_related (hσ : IsBlueing red red' σ c) (hj : IsRightDualCoend F j) :
    ∀ {W : List (Sl C)} {L : List (TangleEnd C)}, IsPath L W [] → IsSeparated red W →
    (∀ b x a, W = b ++ x :: a → ∀ e : TangleEnd C, keep red x.gen = some (.cup e) → e.1 = c →
      mate (evs (nf red a).word) x.left.length ≠ x.left.length + 1) →
    ∃ Φ : List (Sl C),
      Related j α red' (L.map (Prod.map σ _root_.id)) (nf red W).ends (nf red W).ends
        (nf red' (W.map (blueSlice σ))).ends [] Φ ((nf red W).word.map (bareMap σ))
        (nf red' (W.map (blueSlice σ))).word ∧
      WordIsotopic [] (nf red' (W.map (blueSlice σ))).ends (nf red' (W.map (blueSlice σ))).vec
        ((nf red W).vec ++ Φ)
  | [], _, h, _, _ => by
    obtain rfl := h
    have u : IsUpper red' ([] : List (TangleEnd C)) [] [] [] [] :=
      ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
    exact ⟨[], ⟨u, u, fun _ _ => Iff.rfl, fun _ _ _ => rfl⟩, .refl rfl⟩
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩, hs, hn => by
    have hs' : IsSeparated red W := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    obtain ⟨Φ, hrel, hiso⟩ := hσ.exists_related hj h hs'
      fun b x a e => hn (⟨l, g, r⟩ :: b) x a (by simp [e])
    have rW := reads_nf h hs'
    set E := (nf red W).ends
    set W' := W.map (blueSlice σ)
    set B := (nf red' W').ends
    set σ' : TangleEnd C → TangleEnd C := Prod.map σ _root_.id
    have eE : E.map σ' = E := hσ.map_eq_self rW.blue
    have hEblue : ∀ a ∈ E, ¬ red' a.1 := fun a ha => hσ.blue_of_blue (rW.blue a ha)
    have hΦ := hrel.snd.create
    have hZ : ¬ red' (σ c) := hσ.blue
    let z : Sl C := blueSlice σ ⟨l, g, r⟩
    have hz : (⟨l, g, r⟩ :: W).map (blueSlice σ) = z :: W' := rfl
    have eword : ∀ u : List (Slice C (NoCoupon C)),
        (u.map (Slice.whisker · [] E)).map (bareMap σ) =
          (u.map (bareMap σ)).map (Slice.whisker · [] E) := fun u => by
      rw [map_mapColours_whisker, eE]
      simp
    rw [hz]
    -- a lowered blue block
    have lowered : ∀ (g' : Generator C (Box C)) (b : List (TangleEnd C)),
        z.gen = g' → keep red' g' = none → block g' = b → (∀ a ∈ b, ¬ red' a.1) →
        Related j α red' ((l.map σ' ++ (g'.src ++ r.map σ'))) (b ++ E) (b ++ E) (b ++ B) []
          (Φ.map (Slice.whisker · b []))
          ((carryWord (l.map σ') g'.src (r.map σ') b g'.tgt).map (Slice.whisker · [] E) ++
            (nf red W).word.map (bareMap σ))
          ((carryWord (l.map σ') g'.src (r.map σ') b g'.tgt).map (Slice.whisker · [] B) ++
            (nf red' W').word) ∧
        (nf red' (z :: W')).ends = b ++ B ∧
        (nf red' (z :: W')).vec =
          (nf red' W').vec ++ (blockWord g').map (Slice.whisker · [] B) ∧
        (nf red' (z :: W')).word =
          (carryWord (l.map σ') g'.src (r.map σ') b g'.tgt).map (Slice.whisker · [] B) ++
            (nf red' W').word ∧
        WordIsotopic [] (b ++ B) ((nf red' W').vec ++ (blockWord g').map (Slice.whisker · [] B))
          ((nf red W).vec ++ (blockWord g').map (Slice.whisker · [] E) ++
            Φ.map (Slice.whisker · b [])) := by
      rintro g' b rfl hk rfl hb
      have hlow : low red' z = ⟨block z.gen, blockWord z.gen,
          carryWord (l.map σ') z.gen.src (r.map σ') (block z.gen) z.gen.tgt⟩ :=
        low_of_keep_none (x := z) hk
      have hp : IsPath (l.map σ' ++ (z.gen.src ++ r.map σ') ++ block z.gen)
          (carryWord (Coupon := NoCoupon C) (l.map σ') z.gen.src (r.map σ') (block z.gen)
            z.gen.tgt) ((⟨l, g, r⟩ : Sl C).tgt.map σ') := by
        have e : (⟨l, g, r⟩ : Sl C).tgt.map σ' = l.map σ' ++ (z.gen.tgt ++ r.map σ') := by
          simp [z, σ', Slice.tgt, Slice.mapColours, Generator.tgt_mapColours]
        rw [e]
        simpa [block] using isPath_carryWord (Coupon := NoCoupon C) (l.map σ') z.gen.src
          (r.map σ') z.gen.tgt
      have h₁ := (hrel.prepend hj hZ hp fun y hy a ha =>
        absurd ha (cupFree_carryWord _ _ _ _ _ y hy a)).shift hb
      refine ⟨by simpa using h₁, by simp [nf, Normal.below, hlow, B],
        by simp [nf, Normal.below, hlow, B], by simp [nf, Normal.below, hlow, B], ?_⟩
      have pb := isPath_blockWord z.gen
      have e₁ := hiso.appendRight (v := (blockWord z.gen).map (Slice.whisker · [] B))
        (u := block z.gen ++ B) (by simpa using pb.whisker [] B)
      have e₂ := (wordIsotopic_comm pb hΦ []).symm
      simp only [List.nil_append, List.append_nil, map_whisker_nil] at e₂
      have e₃ := e₂.appendLeft rW.vec
      simp only [List.append_assoc] at e₁ e₃ ⊢
      exact e₁.trans e₃
    by_cases hcup : ∃ e, keep red g = some (.cup e) ∧ e.1 = c
    · -- a minimum of the changed colour
      obtain ⟨e, hk, he⟩ := hcup
      obtain rfl : g = .cup e := (liftNoCoupon_of_keep hk).symm
      have ha : ¬ red' (σ e.1) := he ▸ hσ.blue
      obtain ⟨h₁, hends, hvec, hword, hI⟩ :=
        lowered (.cup (σ' e)) [σ' e, (σ' e).flip] rfl (by simp [keep, σ', ha])
          (by simp [block, Generator.src, Generator.tgt, dualEnds]) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨ha, ha⟩)
      have hnf₀ : nf red (⟨l, .cup e, r⟩ :: W : List (Sl C)) =
          (⟨E, (nf red W).vec, ⟨l, .cup e, r ++ E⟩ :: (nf red W).word⟩ : Normal C (Box C)) := by
        simp [nf, Normal.below, low_of_keep (x := (⟨l, .cup e, r⟩ : Sl C)) hk, E, Slice.whisker]
      have hG := hrel.fst.word
      have hm := hn [] _ W rfl e hk he
      have hcupRel := related_blue_cup (j := j) (α := α) (red := red') (a := σ' e) ha hEblue
        (l := l.map σ') (r := r.map σ') (G := (nf red W).word.map (bareMap σ))
        (by simpa [σ', Slice.tgt, Generator.tgt, TangleEnd.flip] using hG)
        (by simpa [evs_map_bareMap] using hm)
      have hcreate : IsPath E [(⟨[], .cup (σ' e), E⟩ : Sl C)] ([σ' e, (σ' e).flip] ++ E) := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have h₂ := hcupRel.trans (by simpa [Generator.src, Generator.tgt] using h₁.precomp hcreate)
      refine ⟨⟨[], .cup (σ' e), E⟩ :: Φ.map (Slice.whisker · [σ' e, (σ' e).flip] []), ?_, ?_⟩
      · rw [hnf₀, hends, hword]
        simpa [Slice.src, Generator.src, Generator.tgt, σ', Slice.mapColours,
          Generator.mapColours, eE] using h₂
      · rw [hnf₀, hends, hvec]
        simpa [blockWord, cupsWord, Generator.src, dualEnds, Slice.whisker] using hI
    rcases hk : keep red g with _ | y
    · -- a lowered generator
      have hb := hs _ List.mem_cons_self hk
      have hg : z.gen = g := hσ.mapColours_lowered hb
      have es : g.src.map σ' = g.src :=
        hσ.map_eq_self fun a ha => not_red_src_tgt hb a (List.mem_append_left _ ha)
      have et : g.tgt.map σ' = g.tgt :=
        hσ.map_eq_self fun a ha => not_red_src_tgt hb a (List.mem_append_right _ ha)
      have eb : (block g).map σ' = block g := hσ.map_eq_self hb
      obtain ⟨h₁, hends, hvec, hword, hI⟩ := lowered g (block g) hg (hσ.keep_lowered hk hb) rfl
        fun a ha => hσ.blue_of_blue (hb a ha)
      have hnf₀ : nf red (⟨l, g, r⟩ :: W : List (Sl C)) =
          (⟨block g ++ E, (nf red W).vec ++ (blockWord g).map (Slice.whisker · [] E),
            (carryWord l g.src r (block g) g.tgt).map (Slice.whisker · [] E) ++
              (nf red W).word⟩ : Normal C (Box C)) := by
        simp [nf, Normal.below, low_of_keep_none (x := (⟨l, g, r⟩ : Sl C)) hk, E]
      refine ⟨Φ.map (Slice.whisker · (block g) []), ?_, ?_⟩
      · rw [hnf₀, hends, hword]
        simpa [List.map_append, eword, map_mapColours_carryWord, Slice.src, es, et, eb, σ']
          using h₁
      · rw [hnf₀, hends, hvec]
        simpa using hI
    · -- a kept generator
      have hy : ∀ a, y = .cup a → a.1 ≠ c := fun a ha he => hcup ⟨a, ha ▸ hk, he⟩
      have hk' := hσ.keep_kept hk hy
      let x : Slice C (NoCoupon C) := bareMap σ ⟨l, y, r⟩
      have hnf₀ : nf red (⟨l, g, r⟩ :: W : List (Sl C)) =
          (⟨E, (nf red W).vec, ⟨l, y, r ++ E⟩ :: (nf red W).word⟩ : Normal C (Box C)) := by
        simp [nf, Normal.below, low_of_keep (x := (⟨l, g, r⟩ : Sl C)) hk, E, Slice.whisker]
      have hl : low red' z = ⟨[], [], [x]⟩ := low_of_keep (x := z) hk'
      have hnf' : nf red' (z :: W') =
          (⟨B, (nf red' W').vec, x.whisker [] B :: (nf red' W').word⟩ : Normal C (Box C)) := by
        simp [nf, Normal.below, hl, B]
      obtain ⟨esrc, etgt⟩ := src_tgt_of_keep hk
      have hx : x.tgt = (⟨l, g, r⟩ : Sl C).tgt.map σ' := by
        simp [x, σ', Slice.tgt, Slice.mapColours, Generator.tgt_mapColours, etgt]
      have hc : ∀ a, x.gen = .cup a → red' a.1 := by
        intro a ha
        cases y with
        | coupon box => exact nomatch box
        | cup b =>
          simp only [x, Slice.mapColours, Generator.mapColours, Generator.cup.injEq] at ha
          subst ha
          have hne := hy b rfl
          show red' (σ b.1)
          rw [hσ.fix _ hne]
          exact (hσ.kind _ hne).2 (red_of_keep_cup hk)
        | crossing => simp [x, Slice.mapColours, Generator.mapColours] at ha
        | cap => simp [x, Slice.mapColours, Generator.mapColours] at ha
      refine ⟨Φ, ?_, ?_⟩
      · rw [hnf₀, hnf']
        have e := hrel.cons hj hZ hx hc
        simpa [x, σ', Slice.mapColours, Slice.whisker, Slice.src, Generator.src_mapColours, esrc,
          eE] using e
      · rw [hnf₀, hnf']
        exact hiso

end IsBlueing

end Lyubashenko.Bichrome

end
