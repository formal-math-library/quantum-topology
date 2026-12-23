import Canon.Lyubashenko.Proofs.Bichrome.Recolour

/-!
# Upper parts with one value below

Two upper parts above a line, each with blue ends created from a common list of ends, are related
when they give one family on the lines with recoloured red ends.  This is kept under crossings,
maxima and red minima below.

## Main definitions

* `Lyubashenko.Bichrome.Related`: the relation.

## Main results

* `Lyubashenko.Bichrome.closeV_rightV`: a word on the right passes the closing of an arc.
* `Lyubashenko.Bichrome.Related.prepend`: related parts stay related above a common word.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- A family pulled back along a word on the last ends of a line, as many as `R` has. -/
def rightV (R : List (TangleEnd C)) (Φ : List (Sl C)) (K : Val C) : Val C := fun M =>
  pullW (Φ.map (Slice.whisker · (M.take (M.length - R.length)) [])) K M

theorem rightV_append (T R : List (TangleEnd C)) (Φ : List (Sl C)) (K : Val C) :
    rightV R Φ K (T ++ R) = pullW (Φ.map (Slice.whisker · T [])) K (T ++ R) := by
  simp [rightV]

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A word on the right passes the closing of an arc. -/
theorem closeV_rightV (hj : IsRightDualCoend F j) {R B : List (TangleEnd C)} {Φ : List (Sl C)}
    (hΦ : IsPath R Φ B) {l r : List (TangleEnd C)} {d : Bool} {K H : Val C}
    (hH : IsLift j l (r ++ B) d K H) :
    pullW (Φ.map (Slice.whisker · (l ++ r) [])) (closeV j α l.length d K) ((l ++ r) ++ R) =
      closeV j α l.length d (rightV R Φ K) ((l ++ r) ++ R) := by
  have hlift : IsLift j l (r ++ R) d (rightV R Φ K)
      (pullW (Φ.map (Slice.whisker · (l ++ (F, true) :: r) [])) H) := by
    intro X
    have pX : IsPath ((l ++ (pairLine d X X ++ r))) [legS j l r d X] (l ++ (F, true) :: r) := by
      simp [legS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have e := pullW_comm pX hΦ H
    simp only [List.map_cons, List.map_nil, legS, Slice.whisker, List.nil_append] at e
    have e₀ : rightV R Φ K (l ++ (pairLine d X X ++ r) ++ R) =
        pullW (Φ.map (Slice.whisker · (l ++ (pairLine d X X ++ r)) []))
          (pullW [legS j l (r ++ B) d X] H) (l ++ (pairLine d X X ++ r) ++ R) := by
      rw [rightV_append]
      refine pullW_congr (t := l ++ (pairLine d X X ++ r) ++ B)
        (by simpa using hΦ.whisker (l ++ (pairLine d X X ++ r)) []) ?_
      exact eq_of_line_eq (by simp) (hH X).symm
    refine eq_of_line_eq (show l ++ (pairLine d X X ++ (r ++ R)) =
      l ++ (pairLine d X X ++ r) ++ R by simp) ?_
    exact e.trans e₀.symm
  refine eq_of_line_eq (show l ++ r ++ R = l ++ (r ++ R) by simp) ?_
  rw [closeV_eq hj hlift]
  have p₀ : IsPath (l ++ r) [pointS l r α] (l ++ (F, true) :: r) := by
    simp [pointS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have e := pullW_comm p₀ hΦ H
  simp only [List.map_cons, List.map_nil, pointS, Slice.whisker, List.nil_append] at e
  refine eq_of_line_eq (show l ++ (r ++ R) = l ++ r ++ R by simp) ?_
  refine Eq.trans (pullW_congr (t := l ++ r ++ B) (by simpa using hΦ.whisker (l ++ r) []) ?_)
    e.symm
  exact eq_of_line_eq (by simp) (closeV_eq (α := α) hj hH)

/-- An upper part above the line `S`: its word and the word that creates its blue ends from `R`. -/
structure IsUpper (red : C → Prop) (S R B : List (TangleEnd C)) (Φ : List (Sl C))
    (G : List (Slice C (NoCoupon C))) : Prop where
  /-- The ends are created from `R`. -/
  create : IsPath R Φ B
  /-- The word closes the line and the ends. -/
  word : IsPath (S ++ B) G []
  /-- The ends are blue. -/
  blue : ∀ a ∈ B, ¬ red a.1

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem IsUpper.valid {red : C → Prop} {S R B L : List (TangleEnd C)} {Φ : List (Sl C)}
    {G : List (Slice C (NoCoupon C))} (h : IsUpper red S R B Φ G) (hL : Recoloured red S L) :
    Valid (evs G) ((L ++ B).map Prod.snd) := by
  simpa [hL.map_snd] using valid_evs h.word

variable (j α) in
/-- Two upper parts with one family on the lines with recoloured red ends. -/
structure Related (red : C → Prop) (S R B₁ B₂ : List (TangleEnd C)) (Φ₁ Φ₂ : List (Sl C))
    (G₁ G₂ : List (Slice C (NoCoupon C))) : Prop where
  /-- The first part. -/
  fst : IsUpper red S R B₁ Φ₁ G₁
  /-- The second part. -/
  snd : IsUpper red S R B₂ Φ₂ G₂
  /-- Colours fit alike. -/
  fit : ∀ L, Recoloured red S L →
    (Fit (mate (evs G₁)) (L ++ B₁) ↔ Fit (mate (evs G₂)) (L ++ B₂))
  /-- The families are one. -/
  value : ∀ L, Recoloured red S L → Fit (mate (evs G₁)) (L ++ B₁) →
    pullW (Φ₁.map (Slice.whisker · L [])) (zv j α (evs G₁)) (L ++ R) =
      pullW (Φ₂.map (Slice.whisker · L [])) (zv j α (evs G₂)) (L ++ R)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The events of a slice and a word above it. -/
theorem evs_cons (x : Slice C (NoCoupon C)) (w : List (Slice C (NoCoupon C))) :
    evs (x :: w) = evOf x :: evs w :=
  rfl

variable {red : C → Prop} {S R B₁ B₂ : List (TangleEnd C)} {Φ₁ Φ₂ : List (Sl C)}
  {G₁ G₂ : List (Slice C (NoCoupon C))}

/-- A slice with its lines, read below a word on the right. -/
theorem pullW_below {T R B : List (TangleEnd C)} {Φ : List (Sl C)} (hΦ : IsPath R Φ B) {x : Sl C}
    (hT : x.tgt = T) {K K' : Val C}
    (hK : K (x.src ++ B) = pullW [x.whisker [] B] K' (x.src ++ B)) :
    pullW (Φ.map (Slice.whisker · x.src [])) K (x.src ++ R) =
      pullW [x.whisker [] R] (pullW (Φ.map (Slice.whisker · T [])) K') (x.src ++ R) := by
  have e := pullW_comm (w := [x]) (L := x.src) (T := T) ⟨rfl, hT⟩ hΦ K'
  exact (pullW_congr (by simpa using hΦ.whisker x.src []) hK).trans e.symm

/-- Related parts stay related above a common crossing, maximum or red minimum. -/
theorem Related.cons (hj : IsRightDualCoend F j) {Z : C} (hZ : ¬ red Z)
    (h : Related j α red S R B₁ B₂ Φ₁ Φ₂ G₁ G₂) {x : Slice C (NoCoupon C)} (hx : x.tgt = S)
    (hc : ∀ a, x.gen = .cup a → red a.1) :
    Related j α red x.src R B₁ B₂ Φ₁ Φ₂ (x.whisker [] B₁ :: G₁) (x.whisker [] B₂ :: G₂) := by
  have up : ∀ {B Φ G}, IsUpper red S R B Φ G →
      IsUpper red x.src R B Φ (x.whisker [] B :: G) := fun {B Φ G} u =>
    ⟨u.create, ⟨by simp [Slice.src_whisker], by simpa [Slice.tgt_whisker, hx] using u.word⟩,
      u.blue⟩
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o =>
    simp only [Slice.tgt, Generator.tgt, List.cons_append, List.nil_append] at hx
    have split : ∀ L, Recoloured red (l ++ a :: b :: r) L → ∃ l' a' b' r',
        L = l' ++ a' :: b' :: r' ∧ l'.length = l.length ∧
          Recoloured red S (l' ++ b' :: a' :: r') := by
      intro L hL
      obtain ⟨l', q, rfl, hl, hq⟩ := hL.of_append
      match q, hq with
      | _, .cons (b := a') ha (.cons (b := b') (l₂ := r') hb hr) =>
        exact ⟨l', a', b', r', rfl, hl.length_eq,
          hx ▸ hl.append (.cons hb (.cons ha hr))⟩
    have step : ∀ (l' r' B : List (TangleEnd C)) (a' b' : TangleEnd C) (g : List Ev),
        l'.length = l.length →
        (Fit (mate (.cross l.length o :: g)) ((l' ++ a' :: b' :: r') ++ B) ↔
          Fit (mate g) ((l' ++ b' :: a' :: r') ++ B)) ∧
        zv j α (.cross l.length o :: g) ((l' ++ a' :: b' :: r') ++ B) =
          pullW [⟨l', .crossing a' b' o, r' ++ B⟩] (zv j α g) ((l' ++ a' :: b' :: r') ++ B) := by
      intro l' r' B a' b' g hl
      rw [← hl]
      refine ⟨?_, eq_of_line_eq (by simp) (zv_cross_append g o l' (r' ++ B) a' b')⟩
      simp only [List.append_assoc, List.cons_append]
      rw [fit_cross_iff o (by simp), swapAt_append]
    refine ⟨up h.fst, up h.snd, fun L hL => ?_, fun L hL hf => ?_⟩
    · obtain ⟨l', a', b', r', rfl, hl, hS⟩ := split L (by simpa [Slice.src, Generator.src] using hL)
      simp only [evs_cons, evOf, Slice.whisker, List.nil_append]
      rw [(step l' r' B₁ a' b' _ hl).1, (step l' r' B₂ a' b' _ hl).1]
      exact h.fit _ hS
    · obtain ⟨l', a', b', r', rfl, hl, hS⟩ := split L (by simpa [Slice.src, Generator.src] using hL)
      have hf' : Fit (mate (evs G₁)) ((l' ++ b' :: a' :: r') ++ B₁) :=
        (step l' r' B₁ a' b' _ hl).1.1 (by simpa [evs_cons, evOf, Slice.whisker] using hf)
      let y : Sl C := ⟨l', .crossing a' b' o, r'⟩
      have e₁ := pullW_below h.fst.create (x := y) (T := l' ++ b' :: a' :: r') rfl
        (step l' r' B₁ a' b' (evs G₁) hl).2
      have e₂ := pullW_below h.snd.create (x := y) (T := l' ++ b' :: a' :: r') rfl
        (step l' r' B₂ a' b' (evs G₂) hl).2
      refine e₁.trans ((pullW_congr (t := (l' ++ b' :: a' :: r') ++ R) ?_
        (h.value _ hS hf')).trans e₂.symm)
      simp [y, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]
  | cap a =>
    simp only [Slice.tgt, Generator.tgt, List.nil_append] at hx
    have split : ∀ L, Recoloured red (l ++ a :: a.flip :: r) L → ∃ l' a' b' r',
        L = l' ++ a' :: b' :: r' ∧ l'.length = l.length ∧ b'.2 = !a'.2 ∧
          Recoloured red S (l' ++ r') := by
      intro L hL
      obtain ⟨l', q, rfl, hl, hq⟩ := hL.of_append
      match q, hq with
      | _, .cons (b := a') ha (.cons (b := b') (l₂ := r') hb hr) =>
        exact ⟨l', a', b', r', rfl, hl.length_eq, by rw [← ha.1, ← hb.1]; rfl,
          hx ▸ hl.append hr⟩
    have step : ∀ (l' r' B : List (TangleEnd C)) (a' b' : TangleEnd C) (g : List Ev),
        l'.length = l.length →
        (Fit (mate (.cap l.length :: g)) ((l' ++ a' :: b' :: r') ++ B) ↔
          b'.1 = a'.1 ∧ Fit (mate g) ((l' ++ r') ++ B)) ∧
        zv j α (.cap l.length :: g) ((l' ++ a' :: b' :: r') ++ B) =
          pullW [⟨l', .cap a', r' ++ B⟩] (zv j α g) ((l' ++ a' :: b' :: r') ++ B) := by
      intro l' r' B a' b' g hl
      rw [← hl]
      refine ⟨?_, eq_of_line_eq (by simp) (zv_cap_append g l' (r' ++ B) a' b')⟩
      simp only [List.append_assoc, List.cons_append]
      refine ⟨fun hf => ?_, fun hf => ?_⟩
      · have e := hf l'.length (by simp)
        simp [mate] at e
        refine ⟨e, ?_⟩
        rwa [fit_cap_iff (by simp) (by simp [e]), erase2_append] at hf
      · rw [fit_cap_iff (by simp) (by simp [hf.1]), erase2_append]
        exact hf.2
    refine ⟨up h.fst, up h.snd, fun L hL => ?_, fun L hL hf => ?_⟩
    · obtain ⟨l', a', b', r', rfl, hl, -, hS⟩ :=
        split L (by simpa [Slice.src, Generator.src] using hL)
      have e := h.fit _ hS
      simp only [evs_cons, evOf, Slice.whisker, List.nil_append]
      rw [(step l' r' _ a' b' _ hl).1, (step l' r' _ a' b' _ hl).1]
      exact and_congr_right fun _ => e
    · obtain ⟨l', a', b', r', rfl, hl, hd, hS⟩ :=
        split L (by simpa [Slice.src, Generator.src] using hL)
      obtain ⟨hb, hf'⟩ :=
        (step l' r' B₁ a' b' _ hl).1.1 (by simpa [evs_cons, evOf, Slice.whisker] using hf)
      obtain rfl : b' = a'.flip := Prod.ext hb hd
      let y : Sl C := ⟨l', .cap a', r'⟩
      have e₁ := pullW_below h.fst.create (x := y) (T := l' ++ r') rfl
        (step l' r' B₁ a' a'.flip (evs G₁) hl).2
      have e₂ := pullW_below h.snd.create (x := y) (T := l' ++ r') rfl
        (step l' r' B₂ a' a'.flip (evs G₂) hl).2
      refine e₁.trans ((pullW_congr (t := (l' ++ r') ++ R) ?_
        (h.value _ hS hf')).trans e₂.symm)
      simp [y, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]
  | cup a =>
    have ha := hc a rfl
    simp only [Slice.tgt, Generator.tgt, List.cons_append, List.nil_append] at hx
    subst hx
    have split : ∀ L, Recoloured red (l ++ r) L → ∃ l' r', L = l' ++ r' ∧ l'.length = l.length ∧
        ∀ X : C, Recoloured red (l ++ a :: a.flip :: r) (l' ++ (X, a.2) :: (X, !a.2) :: r') := by
      intro L hL
      obtain ⟨l', r', rfl, hl, hr⟩ := hL.of_append
      refine ⟨l', r', rfl, hl.length_eq, fun X => hl.append (.cons ⟨rfl, fun h => ?_⟩
        (.cons ⟨rfl, fun h => ?_⟩ hr))⟩
      · exact absurd ha h
      · exact absurd ha h
    -- the arcs of the minimum are paired alike
    have hm₁ := mate_eq_of_fit_iff hZ (valid_evs h.fst.word) (valid_evs h.snd.word)
      (fit_evs h.fst.word) (fit_evs h.snd.word) h.fst.blue h.snd.blue (fun L hL => (h.fit L hL).1)
      (n := l.length) (Y := a) (by simp) ha
    have ins : ∀ (l' r' B : List (TangleEnd C)) (X : C),
        insert2 ((l' ++ r') ++ B) l'.length (X, a.2) (X, !a.2) =
          (l' ++ (X, a.2) :: (X, !a.2) :: r') ++ B := fun l' r' B X => by
      simp only [List.append_assoc, List.cons_append]
      exact insert2_append l' (r' ++ B) _ _
    have lift_fit : ∀ {B Φ G}, IsUpper red (l ++ a :: a.flip :: r) R B Φ G →
        ∀ {l' r' : List (TangleEnd C)}, l'.length = l.length →
          (∀ X : C, Recoloured red (l ++ a :: a.flip :: r)
            (l' ++ (X, a.2) :: (X, !a.2) :: r')) →
        (Fit (mate (.cup l.length a.2 :: evs G)) ((l' ++ r') ++ B) ↔
          ∃ X, Fit (mate (evs G)) ((l' ++ (X, a.2) :: (X, !a.2) :: r') ++ B)) := by
      intro B Φ G u l' r' hl hS
      rw [← hl]
      have hi : l'.length ≤ ((l' ++ r') ++ B).length := by simp
      have hv : ∀ X : C, Valid (evs G)
          ((insert2 ((l' ++ r') ++ B) l'.length (X, a.2) (X, !a.2)).map Prod.snd) := fun X => by
        rw [ins]; exact u.valid (hS X)
      refine ⟨fun hf => ?_, fun ⟨X, hX⟩ => ?_⟩
      · have hV : Valid (evs G) (insert2 (((l' ++ r') ++ B).map Prod.snd) l'.length a.2 !a.2) := by
          simpa [Contraction.insert2, List.map_take, List.map_drop] using hv (𝟙_ C)
        by_cases hm : mate (evs G) l'.length = l'.length + 1
        · exact ⟨𝟙_ C, by rw [← ins]; exact hf.insert2_close a.2 _ hi hm hV⟩
        · refine ⟨joinColour (evs G) ((l' ++ r') ++ B) l'.length, ?_⟩
          rw [← ins]
          exact hf.insert2_join a.2 _ hi hm hV (getElem?_map_joinColour
            (by simpa using del2_mate_lt (D := ((l' ++ r') ++ B).map Prod.snd) (d := a.2)
                  (by simp) hV hm))
      · exact fit_cup hi (hv X) (by rwa [ins])
    refine ⟨up h.fst, up h.snd, fun L hL => ?_, fun L hL hf => ?_⟩
    · obtain ⟨l', r', rfl, hl, hS⟩ := split L (by simpa [Slice.src, Generator.src] using hL)
      simp only [evs_cons, evOf, Slice.whisker, List.nil_append]
      rw [lift_fit h.fst hl hS, lift_fit h.snd hl hS]
      exact exists_congr fun X => h.fit _ (hS X)
    · obtain ⟨l', r', rfl, hl, hS⟩ := split L (by simpa [Slice.src, Generator.src] using hL)
      simp only [evs_cons, evOf, Slice.whisker, List.nil_append] at hf
      show pullW (Φ₁.map (Slice.whisker · (l' ++ r') [])) (zv j α (.cup l.length a.2 :: evs G₁))
          ((l' ++ r') ++ R) =
        pullW (Φ₂.map (Slice.whisker · (l' ++ r') [])) (zv j α (.cup l.length a.2 :: evs G₂))
          ((l' ++ r') ++ R)
      have hp₁ : IsPath (l ++ a :: a.flip :: r ++ B₁) G₁ [] := h.fst.word
      have hV : ∀ {B Φ G}, IsUpper red (l ++ a :: a.flip :: r) R B Φ G → ∀ X : C,
          Valid (evs G) (insert2 (((l' ++ r') ++ B).map Prod.snd) l'.length a.2 !a.2) :=
        fun {B Φ G} u X => by
        have := u.valid (hS X)
        simpa [Contraction.insert2, List.map_take, List.map_drop] using this
      have hj₁ : (l ++ a :: a.flip :: r)[l.length]? = some a := by simp
      by_cases hcl : mate (evs G₁) l.length = l.length + 1
      · have hcl' : mate (evs G₂) l.length = l.length + 1 := hm₁.1 ▸ hcl
        have lifts : ∀ {B Φ G}, IsUpper red (l ++ a :: a.flip :: r) R B Φ G →
            mate (evs G) l.length = l.length + 1 →
            ∃ H, IsLift j l' (r' ++ B) a.2 (zv j α (evs G)) H := by
          intro B Φ G u hm
          refine exists_isLift_zv hj ?_ (hl ▸ hm)
          simpa using u.valid (hS (𝟙_ C))
        obtain ⟨H₁, hH₁⟩ := lifts h.fst hcl
        obtain ⟨H₂, hH₂⟩ := lifts h.snd hcl'
        have close : ∀ G : List (Slice C (NoCoupon C)), mate (evs G) l.length = l.length + 1 →
            zv j α (.cup l.length a.2 :: evs G) = closeV j α l'.length a.2 (zv j α (evs G)) :=
          fun G hm => by funext L; simp [zv, hm, hl]
        rw [close G₁ hcl, close G₂ hcl', closeV_rightV hj h.fst.create hH₁,
          closeV_rightV hj h.snd.create hH₂]
        refine closeV_congr _ _ fun X => ?_
        have e : ((l' ++ r') ++ R).take l'.length ++
            (pairLine a.2 X X ++ ((l' ++ r') ++ R).drop l'.length) =
            (l' ++ (X, a.2) :: (X, !a.2) :: r') ++ R := by
          rw [List.append_assoc, (take_drop_length l' (r' ++ R)).1,
            (take_drop_length l' (r' ++ R)).2, pairLine_self]
          simp
        rw [e, rightV_append, rightV_append]
        refine h.value _ (hS X) ?_
        rw [← ins]
        exact (hl.symm ▸ hf).insert2_close a.2 X (by simp) (hl.symm ▸ hcl) (hV h.fst X)
      · have hcl' : mate (evs G₂) l.length ≠ l.length + 1 := hm₁.1 ▸ hcl
        set X := joinColour (evs G₁) ((l' ++ r') ++ B₁) l.length with hX
        have hp : ∀ {B Φ G}, IsUpper red (l ++ a :: a.flip :: r) R B Φ G →
            mate (evs G) l.length ≠ l.length + 1 →
            del2 l.length (mate (evs G) l.length) < ((l' ++ r') ++ B).length := by
          intro B Φ G u hm
          simpa using del2_mate_lt (D := ((l' ++ r') ++ B).map Prod.snd) (d := a.2)
            (by simp; omega) (hl ▸ hV u (𝟙_ C)) hm
        have hfX : Fit (mate (evs G₁)) ((l' ++ (X, a.2) :: (X, !a.2) :: r') ++ B₁) := by
          rw [← ins, hl]
          exact hf.insert2_join a.2 X (by simp; omega) hcl (hl ▸ hV h.fst X)
            (getElem?_map_joinColour (hp h.fst hcl))
        have hX₂ : joinColour (evs G₂) ((l' ++ r') ++ B₂) l.length = X := by
          have f₂ := (h.fit _ (hS X)).1 hfX
          rw [← ins, hl] at f₂
          have hi : l.length ≤ ((l' ++ r') ++ B₂).length := by simp; omega
          have e := f₂ l.length (by
            rw [length_insert2 hi]; omega)
          have hne : mate (evs G₂) l.length ≠ l.length := (valid_evs h.snd.word).mate.ne (by simp)
          rw [← ins2_del2 hne hcl', getElem?_insert2 hi, getElem?_insert2_left hi,
            getElem?_map_joinColour (hp h.snd hcl')] at e
          simpa using e
        let y : Sl C := ⟨l', .cup (X, a.2), r'⟩
        have rd : ∀ {B Φ G}, IsUpper red (l ++ a :: a.flip :: r) R B Φ G →
            mate (evs G) l.length ≠ l.length + 1 →
            joinColour (evs G) ((l' ++ r') ++ B) l.length = X →
            zv j α (.cup l.length a.2 :: evs G) (y.src ++ B) =
              pullW [y.whisker [] B] (zv j α (evs G)) (y.src ++ B) := by
          intro B Φ G u hm hcol
          have e := zv_cup_join (j := j) (α := α) (evs G) a.2 l' (r' ++ B) (hl ▸ hm)
          rw [hl, ← List.append_assoc, hcol] at e
          simpa [y, Slice.src, Slice.whisker, Generator.src] using e
        have e₁ := pullW_below h.fst.create (x := y)
          (T := l' ++ (X, a.2) :: (X, !a.2) :: r') rfl (rd h.fst hcl hX.symm)
        have e₂ := pullW_below h.snd.create (x := y)
          (T := l' ++ (X, a.2) :: (X, !a.2) :: r') rfl (rd h.snd hcl' hX₂)
        have e := e₁.trans ((pullW_congr (t := (l' ++ (X, a.2) :: (X, !a.2) :: r') ++ R)
          (by simp [y, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            TangleEnd.flip]) (h.value _ (hS X) hfX)).trans e₂.symm)
        simpa [y, Slice.src, Generator.src] using e

/-- Related parts stay related above a common word with red minima. -/
theorem Related.prepend (hj : IsRightDualCoend F j) {Z : C} (hZ : ¬ red Z)
    (h : Related j α red S R B₁ B₂ Φ₁ Φ₂ G₁ G₂) :
    ∀ {u : List (Slice C (NoCoupon C))} {S₀ : List (TangleEnd C)}, IsPath S₀ u S →
      (∀ x ∈ u, ∀ a, x.gen = .cup a → red a.1) →
      Related j α red S₀ R B₁ B₂ Φ₁ Φ₂ (u.map (Slice.whisker · [] B₁) ++ G₁)
        (u.map (Slice.whisker · [] B₂) ++ G₂)
  | [], _, hp, _ => by obtain rfl := hp; exact h
  | x :: u, _, hp, hc => by
    obtain ⟨rfl, hp⟩ := hp
    exact (Related.prepend hj hZ h hp fun y hy => hc y (List.mem_cons_of_mem x hy)).cons hj hZ rfl
      (hc x List.mem_cons_self)

end Lyubashenko.Bichrome
