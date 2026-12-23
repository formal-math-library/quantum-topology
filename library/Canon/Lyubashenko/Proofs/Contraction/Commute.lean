import Canon.Lyubashenko.Proofs.Contraction.Value

/-!
# Morphisms on one strand pass events

A morphism on one strand of a line is pulled back through an event of a word to the place where
the event carries the strand, unless the event is a maximum on that strand.

## Main results

* `Lyubashenko.Contraction.pullW_interchange`: distant events commute.
* `Lyubashenko.Contraction.closeV_slice_left`, `Lyubashenko.Contraction.closeV_slice_right`: a
  distant event passes the closing of an arc.
* `Lyubashenko.Contraction.arrV_crossS`, `Lyubashenko.Contraction.arrV_capS`,
  `Lyubashenko.Contraction.arrV_cupS`, `Lyubashenko.Contraction.arrV_closeV`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- Distant events commute. -/
theorem pullW_interchange (g h : Generator C (Box C)) (l m r : List (TangleEnd C)) (K : Val C) :
    pullW [⟨l, g, m ++ (h.src ++ r)⟩, ⟨l ++ (g.tgt ++ m), h, r⟩] K
        (l ++ (g.src ++ (m ++ (h.src ++ r)))) =
      pullW [⟨l ++ (g.src ++ m), h, r⟩, ⟨l, g, m ++ (h.tgt ++ r)⟩] K
        (l ++ (g.src ++ (m ++ (h.src ++ r)))) := by
  have e := pullW_eq_of_evalEq (evalEq_interchange id boxMap g h m) l r
    (L := l ++ (g.src ++ (m ++ (h.src ++ r)))) (t := l ++ (g.tgt ++ (m ++ (h.tgt ++ r))))
    (t' := l ++ (g.tgt ++ (m ++ (h.tgt ++ r))))
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker]) K
  simpa [Slice.whisker] using e

/-- A word of slices followed by a family. -/
theorem pullW_run (a b : List (Sl C)) (K : Val C) (L : List (TangleEnd C)) :
    pullW a (pullW b K) L = pullW (a ++ b) K L :=
  (congrFun (pullW_append a b K) L).symm

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- Families that agree on a line agree on an equal line. -/
theorem eq_of_line_eq {K K' : Val C} {L L' : List (TangleEnd C)} (e : L = L')
    (h : K L' = K' L') : K L = K' L := by
  subst e
  exact h

/-- An event to the left of a closed arc passes its closing. -/
theorem closeV_slice_left (hj : IsRightDualCoend F j) (g : Generator C (Box C))
    (l m r : List (TangleEnd C)) (d : Bool) {K K₀ H : Val C}
    (hK : ∀ X : C, K₀ (l ++ (g.src ++ (m ++ (pairLine d X X ++ r)))) =
      pullW [⟨l, g, m ++ (pairLine d X X ++ r)⟩] K (l ++ (g.src ++ (m ++ (pairLine d X X ++ r)))))
    (hH : IsLift j (l ++ (g.tgt ++ m)) r d K H) :
    closeV j α (l ++ (g.src ++ m)).length d K₀ (l ++ (g.src ++ (m ++ r))) =
      pullW [⟨l, g, m ++ r⟩] (closeV j α (l ++ (g.tgt ++ m)).length d K)
        (l ++ (g.src ++ (m ++ r))) := by
  have hlift : IsLift j (l ++ (g.src ++ m)) r d K₀
      (pullW [⟨l, g, m ++ ((F, true) :: r)⟩] H) := by
    intro X
    have e := pullW_interchange g (.coupon (legBox j d X)) l m r H
    have hpath : IsPath (l ++ (g.src ++ (m ++ (pairLine d X X ++ r))))
        [(⟨l, g, m ++ (pairLine d X X ++ r)⟩ : Sl C)] (l ++ (g.tgt ++ (m ++ (pairLine d X X ++ r))))
        := ⟨rfl, rfl⟩
    rw [pullW_run]
    refine eq_of_line_eq (show l ++ (g.src ++ m) ++ (pairLine d X X ++ r) =
      l ++ (g.src ++ (m ++ (pairLine d X X ++ r))) by simp [List.append_assoc]) ?_
    refine Eq.trans e.symm ?_
    refine Eq.trans ?_ (hK X).symm
    refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr hpath ?_)
    exact eq_of_line_eq (show l ++ (g.tgt ++ (m ++ (pairLine d X X ++ r))) =
      l ++ (g.tgt ++ m) ++ (pairLine d X X ++ r) by simp [List.append_assoc]) (hH X)
  have e1 : closeV j α (l ++ (g.src ++ m)).length d K₀ (l ++ (g.src ++ (m ++ r))) =
      pullW [pointS (l ++ (g.src ++ m)) r α, ⟨l, g, m ++ ((F, true) :: r)⟩] H
        (l ++ (g.src ++ (m ++ r))) := by
    exact eq_of_line_eq (show l ++ (g.src ++ (m ++ r)) = l ++ (g.src ++ m) ++ r by
      simp [List.append_assoc]) ((closeV_eq (α := α) hj hlift).trans (pullW_run _ _ _ _))
  rw [e1]
  refine (pullW_interchange g (.coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv)) l m r
    H).symm.trans ?_
  refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr
    (show IsPath (l ++ (g.src ++ (m ++ r))) [(⟨l, g, m ++ r⟩ : Sl C)]
      (l ++ (g.tgt ++ (m ++ r))) from ⟨rfl, rfl⟩) ?_)
  exact eq_of_line_eq (show l ++ (g.tgt ++ (m ++ r)) = l ++ (g.tgt ++ m) ++ r by
    simp [List.append_assoc]) (closeV_eq (α := α) hj hH).symm

/-- An event to the right of a closed arc passes its closing. -/
theorem closeV_slice_right (hj : IsRightDualCoend F j) (g : Generator C (Box C))
    (l m r : List (TangleEnd C)) (d : Bool) {K K₀ H : Val C}
    (hK : ∀ X : C, K₀ (l ++ (pairLine d X X ++ (m ++ (g.src ++ r)))) =
      pullW [⟨l ++ (pairLine d X X ++ m), g, r⟩] K (l ++ (pairLine d X X ++ (m ++ (g.src ++ r)))))
    (hH : IsLift j l (m ++ (g.tgt ++ r)) d K H) :
    closeV j α l.length d K₀ (l ++ (m ++ (g.src ++ r))) =
      pullW [⟨l ++ m, g, r⟩] (closeV j α l.length d K) (l ++ (m ++ (g.src ++ r))) := by
  have hlift : IsLift j l (m ++ (g.src ++ r)) d K₀
      (pullW [⟨l ++ ((F, true) :: m), g, r⟩] H) := by
    intro X
    have e := pullW_interchange (.coupon (legBox j d X)) g l m r H
    have hpath : IsPath (l ++ (pairLine d X X ++ (m ++ (g.src ++ r))))
        [(⟨l ++ (pairLine d X X ++ m), g, r⟩ : Sl C)]
        (l ++ (pairLine d X X ++ (m ++ (g.tgt ++ r)))) :=
      ⟨by simp [Slice.src, List.append_assoc], by simp [IsPath, Slice.tgt, List.append_assoc]⟩
    simp only [pullW_run]
    refine Eq.trans e ?_
    refine Eq.trans ?_ (hK X).symm
    refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr hpath ?_)
    exact hH X
  rw [closeV_eq hj hlift, pullW_run]
  refine (pullW_interchange (.coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv)) g l m r
    H).trans ?_
  refine Eq.trans (congrFun (pullW_append [_] [_] H) _) (pullW_congr
    (show IsPath (l ++ (m ++ (g.src ++ r))) [(⟨l ++ m, g, r⟩ : Sl C)] (l ++ (m ++ (g.tgt ++ r)))
      from ⟨by simp [Slice.src, List.append_assoc], by simp [IsPath, Slice.tgt, List.append_assoc]⟩)
    ?_)
  exact (closeV_eq hj hH).symm

omit [HasZeroMorphisms C] in
theorem exists_split {β : Type*} {L : List β} {p : ℕ} {a : β} (h : L[p]? = some a) :
    ∃ l r, L = l ++ a :: r ∧ l.length = p := by
  obtain ⟨hp, ha⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨L.take p, L.drop (p + 1), by rw [← ha, List.cons_getElem_drop_succ, List.take_append_drop],
    by simp; omega⟩

/-- A family pulled back along a morphism on the strand at a place. -/
def arrV (p : ℕ) {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C) : Val C :=
  fun L => pullW [arrowS (L.take p) (L.drop (p + 1)) f] K L

theorem arrV_append {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C)
    (l r : List (TangleEnd C)) :
    arrV l.length f K (l ++ a :: r) = pullW [arrowS l r f] K (l ++ a :: r) := by
  simp [arrV]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem crossS_append (l r : List (TangleEnd C)) (a b : TangleEnd C) (o : Bool) :
    crossS (l ++ a :: b :: r) l.length o = ⟨l, .crossing a b o, r⟩ := by
  simp [crossS, endAt, List.getD_eq_getElem?_getD]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem capS_append (l r : List (TangleEnd C)) (a b : TangleEnd C) :
    capS (l ++ a :: b :: r) l.length = ⟨l, .cap a, r⟩ := by
  simp [capS, endAt, List.getD_eq_getElem?_getD]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem cupS_append (l r : List (TangleEnd C)) (c : TangleEnd C) :
    cupS (l ++ r) l.length c = ⟨l, .cup c, r⟩ := by
  simp [cupS]

/-- A morphism on a strand, then a slice read off from the line, as a word of two slices. -/
theorem arrV_pre {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C)
    (S : List (TangleEnd C) → Sl C) (l r : List (TangleEnd C)) :
    arrV l.length f (fun L => pre (S L) K L) (l ++ a :: r) =
      pullW [arrowS l r f, S (l ++ b :: r)] K (l ++ a :: r) :=
  (arrV_append f _ l r).trans ((pullW_congr
    (show IsPath (l ++ a :: r) [arrowS l r f] (l ++ b :: r) from ⟨rfl, rfl⟩)
    (show (fun L => pre (S L) K L) (l ++ b :: r) = pullW [S (l ++ b :: r)] K (l ++ b :: r) from
      rfl)).trans (pullW_run _ _ _ _))

/-- A slice, then a morphism on a strand, as a word of two slices. -/
theorem pre_arrV {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C) {p : ℕ}
    (x : Sl C) {L l r : List (TangleEnd C)} (hx : x.src = L) (hl : x.tgt = l ++ a :: r)
    (hp : l.length = p) :
    pre x (arrV p f K) L = pullW [x, arrowS l r f] K L := by
  subst hp
  exact (pullW_congr (show IsPath L [x] (l ++ a :: r) from ⟨hx, hl⟩)
    (arrV_append f K l r)).trans (pullW_run _ _ _ _)

/-- A morphism on a strand passes a crossing. -/
theorem arrV_crossS {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C)
    {M : List (TangleEnd C)} {p i : ℕ} (o : Bool) (hi : i + 1 < M.length)
    (hp : M[p]? = some a) :
    arrV p f (fun L => pre (crossS L i o) K L) M =
      pre (crossS M i o) (arrV (Equiv.swap i (i + 1) p) f K) M := by
  obtain ⟨l, r, rfl, rfl⟩ := exists_split hp
  rw [arrV_pre]
  rcases lt_trichotomy l.length i with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, i = l.length + (k + 1) :=
      ⟨i - l.length - 1, by omega⟩
    obtain ⟨m, x, r', rfl, rfl⟩ : ∃ m x r', r = m ++ x :: r' ∧ m.length = k := by
      obtain ⟨m, r', e, e'⟩ := exists_split (L := r) (p := k) (a := r[k]'(by simp at hi; omega))
        (by simp)
      exact ⟨m, _, r', e, e'⟩
    obtain ⟨y, r, rfl⟩ : ∃ y r, r' = y :: r := by
      cases r' with
      | nil => simp at hi; omega
      | cons y r => exact ⟨y, r, rfl⟩
    have hl : ∀ c : TangleEnd C, l.length + (m.length + 1) = (l ++ c :: m).length := fun c => by
      simp
    have e1 : crossS (l ++ a :: (m ++ x :: y :: r)) (l.length + (m.length + 1)) o =
        ⟨l ++ a :: m, .crossing x y o, r⟩ := by
      rw [hl a, ← crossS_append (l ++ a :: m) r x y o]; simp
    have e2 : crossS (l ++ b :: (m ++ x :: y :: r)) (l.length + (m.length + 1)) o =
        ⟨l ++ b :: m, .crossing x y o, r⟩ := by
      rw [hl b, ← crossS_append (l ++ b :: m) r x y o]; simp
    rw [e1, e2, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      pre_arrV f K _ (l := l) (r := m ++ y :: x :: r) (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) rfl]
    exact pullW_interchange (.coupon (arrow f)) (.crossing x y o) l m r K
  · subst h
    obtain ⟨y, r, rfl⟩ : ∃ y r', r = y :: r' := by
      cases r with
      | nil => simp at hi
      | cons y r => exact ⟨y, r, rfl⟩
    rw [crossS_append, crossS_append, Equiv.swap_apply_left,
      pre_arrV f K _ (l := l ++ [y]) (r := r) (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) (by simp)]
    have e := pullW_eq_of_evalEq (evalEq_arrow_crossingLeft f y o) l r
      (L := l ++ a :: y :: r) (t := l ++ y :: b :: r) (t' := l ++ y :: b :: r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
      K
    simpa [Slice.whisker, arrowS] using e
  · rcases Nat.lt_or_ge (i + 1) l.length with h' | h'
    · obtain ⟨l₀, x, l₁, rfl, rfl⟩ : ∃ l₀ x l₁, l = l₀ ++ x :: l₁ ∧ l₀.length = i := by
        obtain ⟨l₀, l₁, e, e'⟩ := exists_split (L := l) (p := i) (a := l[i]'h) (by simp)
        exact ⟨l₀, _, l₁, e, e'⟩
      obtain ⟨y, m, rfl⟩ : ∃ y m, l₁ = y :: m := by
        cases l₁ with
        | nil => simp at h'
        | cons y m => exact ⟨y, m, rfl⟩
      have e : ∀ c : TangleEnd C, (l₀ ++ x :: y :: m) ++ c :: r = l₀ ++ x :: y :: (m ++ c :: r) :=
        fun c => by simp
      rw [e a, e b, crossS_append, crossS_append,
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),
        pre_arrV f K _ (l := l₀ ++ y :: x :: m) (r := r) (by simp [Slice.src, Generator.src])
          (by simp [Slice.tgt, Generator.tgt]) (by simp)]
      exact (pullW_interchange (.crossing x y o) (.coupon (arrow f)) l₀ m r K).symm
    · obtain ⟨l₀, x, rfl⟩ : ∃ l₀ x, l = l₀ ++ [x] :=
        ⟨l.dropLast, l.getLast (by intro e; simp [e] at h),
          (List.dropLast_append_getLast _).symm⟩
      obtain rfl : i = l₀.length := by simp at h h'; omega
      rw [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append,
        crossS_append, crossS_append,
        show (l₀ ++ [x]).length = l₀.length + 1 by simp, Equiv.swap_apply_right,
        pre_arrV f K _ (l := l₀) (r := x :: r) (by simp [Slice.src, Generator.src])
          (by simp [Slice.tgt, Generator.tgt]) rfl]
      have e := pullW_eq_of_evalEq (evalEq_arrow_crossingRight f x o) l₀ r
        (L := l₀ ++ x :: a :: r) (t := l₀ ++ b :: x :: r) (t' := l₀ ++ b :: x :: r)
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          arrowS])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          arrowS]) K
      simpa [Slice.whisker, arrowS] using e

/-- A morphism on a strand passes a maximum on other strands. -/
theorem arrV_capS {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C)
    {M : List (TangleEnd C)} {p i : ℕ} (hi : i + 1 < M.length) (hp : M[p]? = some a)
    (h₀ : p ≠ i) (h₁ : p ≠ i + 1) (hd : M[i + 1]? = M[i]?.map TangleEnd.flip) :
    arrV p f (fun L => pre (capS L i) K L) M = pre (capS M i) (arrV (del2 i p) f K) M := by
  obtain ⟨l₀, x, r₀, rfl, rfl⟩ : ∃ l₀ x r₀, M = l₀ ++ x :: r₀ ∧ l₀.length = i := by
    obtain ⟨l₀, r₀, e, e'⟩ := exists_split (L := M) (p := i) (a := M[i]'(by omega)) (by simp)
    exact ⟨l₀, _, r₀, e, e'⟩
  obtain ⟨r, rfl⟩ : ∃ r, r₀ = x.flip :: r := by
    cases r₀ with
    | nil => simp at hi
    | cons y r =>
      refine ⟨r, ?_⟩
      simp at hd
      rw [hd]
  rcases Nat.lt_or_ge p l₀.length with h | h
  · obtain ⟨l, m, rfl, rfl⟩ := exists_split (L := l₀) (p := p) (a := a) <| by
      rw [← hp, List.getElem?_append_left h]
    have e : ∀ c : TangleEnd C,
        (l ++ c :: m) ++ x :: x.flip :: r = l ++ c :: (m ++ x :: x.flip :: r) := fun c => by simp
    rw [e a, arrV_pre, ← e b, ← e a, show (l ++ a :: m).length = (l ++ b :: m).length by simp,
      capS_append, show (l ++ b :: m).length = (l ++ a :: m).length by simp, capS_append,
      del2, if_pos h,
      pre_arrV f K _ (l := l) (r := m ++ r) (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) rfl, e a]
    exact pullW_interchange (.coupon (arrow f)) (.cap x) l m r K
  · obtain ⟨k, rfl⟩ : ∃ k, p = l₀.length + (k + 2) := ⟨p - l₀.length - 2, by omega⟩
    obtain ⟨m, r, rfl, rfl⟩ := exists_split (L := r) (p := k) (a := a) <| by
      simpa [List.getElem?_append] using hp
    have e : ∀ c : TangleEnd C,
        l₀ ++ x :: x.flip :: (m ++ c :: r) = (l₀ ++ x :: x.flip :: m) ++ c :: r := fun c => by simp
    rw [show l₀.length + (m.length + 2) = (l₀ ++ x :: x.flip :: m).length by simp, e a, arrV_pre,
      ← e b, ← e a, capS_append, capS_append, del2, if_neg (by simp),
      pre_arrV f K _ (l := l₀ ++ m) (r := r) (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) (by simp; omega)]
    exact (pullW_interchange (.cap x) (.coupon (arrow f)) l₀ m r K).symm

/-- A morphism on a strand passes a minimum. -/
theorem arrV_cupS {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (K : Val C)
    {M : List (TangleEnd C)} {p i : ℕ} (c : TangleEnd C) (hi : i ≤ M.length)
    (hp : M[p]? = some a) :
    arrV p f (fun L => pre (cupS L i c) K L) M = pre (cupS M i c) (arrV (ins2 i p) f K) M := by
  obtain ⟨l₀, r₀, rfl, rfl⟩ : ∃ l₀ r₀, M = l₀ ++ r₀ ∧ l₀.length = i :=
    ⟨M.take i, M.drop i, (List.take_append_drop i M).symm, by simp; omega⟩
  rcases Nat.lt_or_ge p l₀.length with h | h
  · obtain ⟨l, m, rfl, rfl⟩ := exists_split (L := l₀) (p := p) (a := a) <| by
      rw [← hp, List.getElem?_append_left h]
    have e : ∀ c' : TangleEnd C, (l ++ c' :: m) ++ r₀ = l ++ c' :: (m ++ r₀) := fun c' => by simp
    rw [e a, arrV_pre, ← e b, ← e a, show (l ++ a :: m).length = (l ++ b :: m).length by simp,
      cupS_append, show (l ++ b :: m).length = (l ++ a :: m).length by simp, cupS_append,
      ins2, if_pos h,
      pre_arrV f K _ (l := l) (r := m ++ c :: c.flip :: r₀) (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) rfl, e a]
    exact pullW_interchange (.coupon (arrow f)) (.cup c) l m r₀ K
  · obtain ⟨m, r, rfl, hm⟩ := exists_split (L := r₀) (p := p - l₀.length) (a := a) <| by
      rw [← hp, List.getElem?_append_right h]
    obtain rfl : p = (l₀ ++ m).length := by simp; omega
    rw [← List.append_assoc, arrV_pre, List.append_assoc, List.append_assoc,
      cupS_append, cupS_append, ins2, if_neg (by simp),
      pre_arrV f K _ (l := l₀ ++ c :: c.flip :: m) (r := r) (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) (by simp; omega)]
    exact (pullW_interchange (.cup c) (.coupon (arrow f)) l₀ m r K).symm

/-- A morphism on a strand passes the closing of an arc. -/
theorem arrV_closeV (hj : IsRightDualCoend F j) {a b : TangleEnd C}
    (f : endObject id a ⟶ endObject id b) (K : Val C) {M : List (TangleEnd C)} {p i : ℕ}
    (d : Bool) (hi : i ≤ M.length) (hp : M[p]? = some a)
    (hH : ∃ H, IsLift j ((M.set p b).take i) ((M.set p b).drop i) d K H) :
    arrV p f (closeV j α i d K) M = closeV j α i d (arrV (ins2 i p) f K) M := by
  obtain ⟨H, hH⟩ := hH
  obtain ⟨l₀, r₀, rfl, rfl⟩ : ∃ l₀ r₀, M = l₀ ++ r₀ ∧ l₀.length = i :=
    ⟨M.take i, M.drop i, (List.take_append_drop i M).symm, by simp; omega⟩
  rcases Nat.lt_or_ge p l₀.length with h | h
  · obtain ⟨l, m, rfl, rfl⟩ := exists_split (L := l₀) (p := p) (a := a) <| by
      rw [← hp, List.getElem?_append_left h]
    have hset : ((l ++ a :: m) ++ r₀).set l.length b = (l ++ b :: m) ++ r₀ := by
      simp
    rw [hset, show (l ++ a :: m).length = (l ++ b :: m).length by simp] at hH
    obtain ⟨e1, e2⟩ := take_drop_length (l ++ b :: m) r₀
    rw [e1, e2] at hH
    have hins : ins2 (l ++ a :: m).length l.length = l.length := if_pos h
    rw [hins]
    refine Eq.trans ?_ (eq_of_line_eq (show l ++ a :: m ++ r₀ = l ++ ([a] ++ (m ++ r₀)) by simp)
      (closeV_slice_left hj (.coupon (arrow f)) l m r₀ d (fun X => ?_) hH).symm)
    · show _ = pullW [(⟨l, .coupon (arrow f), m ++ r₀⟩ : Sl C)]
        (closeV j α (l ++ b :: m).length d K) _
      simp [arrV, arrowS]
    · exact arrV_append f K l (m ++ (pairLine d X X ++ r₀))
  · obtain ⟨m, r, rfl, hm⟩ := exists_split (L := r₀) (p := p - l₀.length) (a := a) <| by
      rw [← hp, List.getElem?_append_right h]
    obtain rfl : p = (l₀ ++ m).length := by simp; omega
    have hset : (l₀ ++ (m ++ a :: r)).set (l₀ ++ m).length b = l₀ ++ (m ++ b :: r) := by
      simp
    rw [hset] at hH
    obtain ⟨e1, e2⟩ := take_drop_length l₀ (m ++ b :: r)
    rw [e1, e2] at hH
    have hins : ins2 l₀.length (l₀ ++ m).length = (l₀ ++ m).length + 2 := if_neg (by simp)
    rw [hins]
    refine Eq.trans ?_ (closeV_slice_right hj (.coupon (arrow f)) l₀ m r d (fun X => ?_) hH).symm
    · exact eq_of_line_eq (show l₀ ++ (m ++ a :: r) = (l₀ ++ m) ++ a :: r by simp)
        (arrV_append f _ (l₀ ++ m) r)
    · have hl : (l₀ ++ (pairLine d X X ++ m)).length = (l₀ ++ m).length + 2 := by
        cases d <;> simp <;> omega
      rw [← hl]
      exact eq_of_line_eq (show l₀ ++ (pairLine d X X ++ (m ++ a :: r)) =
        (l₀ ++ (pairLine d X X ++ m)) ++ a :: r by simp)
        (arrV_append f K (l₀ ++ (pairLine d X X ++ m)) r)

end Lyubashenko.Contraction
