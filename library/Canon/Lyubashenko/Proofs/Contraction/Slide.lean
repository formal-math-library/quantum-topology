import Canon.Lyubashenko.Proofs.Contraction.Commute

/-!
# The value of a word is dinatural in the colours of its arcs

A morphism on the upward end of an arc on the bottom line of a word may be moved to the downward
end of the same arc as its mate.  In particular the family in the colour of an arc between
neighbouring ends factors through the legs of the coend.

## Main results

* `Lyubashenko.Contraction.slide`: dinaturality in the colour of an arc.
* `Lyubashenko.Contraction.exists_isLift_zv`: the families to be closed factor through the legs.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- Pullbacks along one slice agree when the families agree where it ends. -/
theorem pre_congr (x : Sl C) {K K' : Val C} {L : List (TangleEnd C)} (h : K x.tgt = K' x.tgt) :
    pre x K L = pre x K' L := by
  unfold pre
  rw [h]

/-- The pullback along a slice on a line where it does not start is zero. -/
theorem pre_eq_zero (x : Sl C) (K : Val C) {L : List (TangleEnd C)} (h : x.src ≠ L) :
    pre x K L = 0 := by
  simp [pre, h]

/-- A morphism on the upward strand at a place, pulled back. -/
def upV (p : ℕ) {A B : C} (g : A ⟶ B) (K : Val C) : Val C :=
  arrV p (a := (A, true)) (b := (B, true)) g K

/-- The mate of a morphism on the downward strand at a place, pulled back. -/
def downV (q : ℕ) {A B : C} (g : A ⟶ B) (K : Val C) : Val C :=
  arrV q (a := (B, false)) (b := (A, false)) (rightAdjointMate g) K

/-- Pullbacks along a morphism on a strand agree when the families agree behind it. -/
theorem arrV_congr {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) {K K' : Val C}
    {M : List (TangleEnd C)} {p : ℕ} (hp : M[p]? = some a)
    (h : K (M.set p b) = K' (M.set p b)) : arrV p f K M = arrV p f K' M := by
  obtain ⟨l, r, rfl, rfl⟩ := exists_split hp
  rw [show (l ++ a :: r).set l.length b = l ++ b :: r by simp] at h
  rw [arrV_append, arrV_append]
  exact pullW_congr (show IsPath (l ++ a :: r) [arrowS l r f] (l ++ b :: r) from ⟨rfl, rfl⟩) h

/-- A pullback along a morphism of a zero value is zero. -/
theorem arrV_eq_zero {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) {K : Val C}
    {M : List (TangleEnd C)} {p : ℕ} (hp : M[p]? = some a) (h : K (M.set p b) = 0) :
    arrV p f K M = 0 := by
  obtain ⟨l, r, rfl, rfl⟩ := exists_split hp
  rw [show (l ++ a :: r).set l.length b = l ++ b :: r by simp] at h
  rw [arrV_append, pullW_of_isPath (show IsPath (l ++ a :: r) [arrowS l r f] (l ++ b :: r) from
    ⟨rfl, rfl⟩), h, comp_zero]

/-- The closing depends only on the lines with the pair to be closed. -/
theorem closeV_congr (i : ℕ) (d : Bool) {K K' : Val C} {L : List (TangleEnd C)}
    (h : ∀ X : C, K (L.take i ++ (pairLine d X X ++ L.drop i)) =
      K' (L.take i ++ (pairLine d X X ++ L.drop i))) :
    closeV j α i d K L = closeV j α i d K' L := by
  have e : IsLift j (L.take i) (L.drop i) d K = IsLift j (L.take i) (L.drop i) d K' := by
    funext H
    simp only [IsLift, h]
  unfold closeV
  revert e
  generalize IsLift j (L.take i) (L.drop i) d K = P
  rintro rfl
  rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem tgt_crossS {L : List (TangleEnd C)} {i : ℕ} (o : Bool) (h : i + 1 < L.length) :
    (crossS L i o).tgt = swapAt L i := by
  obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, L = l ++ r ∧ l.length = i :=
    ⟨L.take i, L.drop i, (List.take_append_drop i L).symm, by simp; omega⟩
  obtain ⟨a, b, r, rfl⟩ : ∃ a b r', r = a :: b :: r' := by
    match r, h with
    | [], h => simp at h; omega
    | [a], h => simp at h
    | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
  rw [crossS_append]
  clear h
  induction l with
  | nil => rfl
  | cons c l ih => exact congrArg (List.cons c) ih

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem map_swapAt {β γ : Type*} (f : β → γ) : ∀ (L : List β) (i : ℕ),
    (swapAt L i).map f = swapAt (L.map f) i
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], i + 1 => by cases i <;> rfl
  | a :: b :: L, 0 => rfl
  | a :: b :: L, i + 1 => congrArg (List.cons (f a)) (map_swapAt f (b :: L) i)

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The pair line with one colour is the line of the two ends of a minimum. -/
theorem pairLine_self {C : Type u} : ∀ (d : Bool) (X : C), pairLine d X X = [(X, d), (X, !d)]
  | true, _ => rfl
  | false, _ => rfl

/-- A family with the sliding property of the arc between two neighbouring ends factors through
the legs. -/
theorem exists_isLift_of_slide (hj : IsRightDualCoend F j) {K : Val C}
    {l r : List (TangleEnd C)} {d : Bool}
    (h : ∀ {A B : C} (g : A ⟶ B),
      upV (if d then l.length else l.length + 1) g K (l ++ (pairLine d A B ++ r)) =
        downV (if d then l.length + 1 else l.length) g K (l ++ (pairLine d A B ++ r))) :
    ∃ H, IsLift j l r d K H := by
  refine exists_isLift hj _ _ d _ fun A B g => ?_
  have e := h g
  have hsucc : ∀ {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) (c : TangleEnd C)
      (r : List (TangleEnd C)), arrV (l.length + 1) f K (l ++ c :: a :: r) =
        pullW [arrowS (l ++ [c]) r f] K (l ++ c :: a :: r) := fun f c r => by
    rw [show l.length + 1 = (l ++ [c]).length by simp,
      show ∀ a, l ++ c :: a :: r = (l ++ [c]) ++ a :: r from fun a => by simp]
    exact arrV_append f K _ r
  cases d
  · have e' : arrV (l.length + 1) (a := (A, true)) (b := (B, true)) g K
        (l ++ (B, false) :: (A, true) :: r) =
        arrV l.length (a := (B, false)) (b := (A, false)) (rightAdjointMate g) K
        (l ++ (B, false) :: (A, true) :: r) := e
    have e₂ := (hsucc (a := (A, true)) (b := (B, true)) g (B, false) r).symm.trans (e'.trans
      (arrV_append (a := (B, false)) (b := (A, false)) (rightAdjointMate g) K l ((A, true) :: r)))
    simpa [upW, downW, upS, downS, arrowS, Slice.whisker] using e₂
  · have e' : arrV l.length (a := (A, true)) (b := (B, true)) g K
        (l ++ (A, true) :: (B, false) :: r) =
        arrV (l.length + 1) (a := (B, false)) (b := (A, false)) (rightAdjointMate g) K
        (l ++ (A, true) :: (B, false) :: r) := e
    have e₂ := (arrV_append (a := (A, true)) (b := (B, true)) g K l ((B, false) :: r)).symm.trans
      (e'.trans (hsucc (a := (B, false)) (b := (A, false)) (rightAdjointMate g) (A, true) r))
    simpa [upW, downW, upS, downS, arrowS, Slice.whisker] using e₂

/-- The value of a word is dinatural in the colour of each arc on its bottom line. -/
theorem slide (hj : IsRightDualCoend F j) : ∀ {w : List Ev} {D : List Bool}, Valid w D →
    ∀ {A B : C} (g : A ⟶ B) {M : List (TangleEnd C)} {p q : ℕ}, M.map Prod.snd = D →
      M[p]? = some (A, true) → M[q]? = some (B, false) → mate w p = q →
      upV p g (zv j α w) M = downV q g (zv j α w) M
  | [], D, h, A, B, g, M, p, q, hM, hp, _, _ => by
    obtain rfl : D = [] := h
    simp_all
  | .cross i o :: w, D, ⟨hi, h⟩, A, B, g, M, p, q, hM, hp, hq, hpq => by
    have hi' : i + 1 < M.length := by simpa [← hM] using hi
    refine (arrV_crossS _ (zv j α w) o hi' hp).trans (Eq.trans ?_
      (arrV_crossS _ (zv j α w) o hi' hq).symm)
    refine pre_congr _ ?_
    rw [tgt_crossS o hi']
    refine slide hj h g (by rw [map_swapAt, hM]) ?_ ?_ ?_
    · rw [getElem?_swapAt _ _ _ hi', Equiv.swap_apply_self, hp]
    · rw [getElem?_swapAt _ _ _ hi', Equiv.swap_apply_self, hq]
    · rw [← hpq]
      simp [mate]
  | .cap i :: w, D, hV@⟨hi, hdir, h⟩, A, B, g, M, p, q, hM, hp, hq, hpq => by
    have hi' : i + 1 < M.length := by simpa [← hM] using hi
    have hne : p ≠ q := fun e => by simp [e, hq] at hp
    by_cases hpi : p = i
    · subst hpi
      obtain rfl : q = p + 1 := by simpa [mate] using hpq.symm
      obtain ⟨l, r, rfl, rfl⟩ := exists_split hp
      obtain ⟨r, rfl⟩ : ∃ r', r = (B, false) :: r' := by
        cases r with
        | nil => simp at hi'
        | cons y r => simp at hq; exact ⟨r, by rw [hq]⟩
      have eup : upV l.length g (zv j α (.cap l.length :: w)) (l ++ (A, true) :: (B, false) :: r) =
          pullW [upS l ((B, false) :: r) g, ⟨l, .cap (B, true), r⟩] (zv j α w)
            (l ++ (A, true) :: (B, false) :: r) := by
        refine (arrV_pre _ (zv j α w) _ l _).trans ?_
        rw [capS_append]; rfl
      have edown : downV (l.length + 1) g (zv j α (.cap l.length :: w))
          (l ++ (A, true) :: (B, false) :: r) =
          pullW [downS (l ++ [(A, true)]) r g, ⟨l, .cap (A, true), r⟩] (zv j α w)
            (l ++ (A, true) :: (B, false) :: r) := by
        rw [show l.length + 1 = (l ++ [(A, true)]).length by simp,
          show l ++ (A, true) :: (B, false) :: r = (l ++ [(A, true)]) ++ (B, false) :: r by simp]
        refine (arrV_pre _ (zv j α w) _ _ _).trans ?_
        rw [show (l ++ [(A, true)]) ++ (A, false) :: r = l ++ (A, true) :: (A, false) :: r by simp,
          capS_append]
        rfl
      rw [eup, edown]
      have e := pullW_eq_of_evalEq (evalEq_arrow_cap true g) l r
        (L := l ++ (A, true) :: (B, false) :: r) (t := l ++ r) (t' := l ++ r)
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          upS, arrowS, TangleEnd.flip])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          downS, arrowS, TangleEnd.flip]) (zv j α w)
      simpa [Slice.whisker, upS, downS, arrowS] using e
    by_cases hpi' : p = i + 1
    · subst hpi'
      obtain rfl : q = i := by simpa [mate] using hpq.symm
      obtain ⟨l, r, rfl, rfl⟩ := exists_split hq
      obtain ⟨r, rfl⟩ : ∃ r', r = (A, true) :: r' := by
        cases r with
        | nil => simp at hi'
        | cons y r => simp at hp; exact ⟨r, by rw [hp]⟩
      have eup : upV (l.length + 1) g (zv j α (.cap l.length :: w))
          (l ++ (B, false) :: (A, true) :: r) =
          pullW [upS (l ++ [(B, false)]) r g, ⟨l, .cap (B, false), r⟩] (zv j α w)
            (l ++ (B, false) :: (A, true) :: r) := by
        rw [show l.length + 1 = (l ++ [(B, false)]).length by simp,
          show l ++ (B, false) :: (A, true) :: r = (l ++ [(B, false)]) ++ (A, true) :: r by simp]
        refine (arrV_pre _ (zv j α w) _ _ _).trans ?_
        rw [show (l ++ [(B, false)]) ++ (B, true) :: r = l ++ (B, false) :: (B, true) :: r by simp,
          capS_append]
        rfl
      have edown : downV l.length g (zv j α (.cap l.length :: w))
          (l ++ (B, false) :: (A, true) :: r) =
          pullW [downS l ((A, true) :: r) g, ⟨l, .cap (A, false), r⟩] (zv j α w)
            (l ++ (B, false) :: (A, true) :: r) := by
        refine (arrV_pre _ (zv j α w) _ l _).trans ?_
        rw [capS_append]; rfl
      rw [eup, edown]
      have e := pullW_eq_of_evalEq (evalEq_arrow_cap false g) l r
        (L := l ++ (B, false) :: (A, true) :: r) (t := l ++ r) (t' := l ++ r)
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          downS, arrowS, TangleEnd.flip])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          upS, arrowS, TangleEnd.flip]) (zv j α w)
      simpa [Slice.whisker, upS, downS, arrowS] using e.symm
    -- an arc that goes on above the maximum
    have hlt : ∀ {k : ℕ} {c : TangleEnd C}, M[k]? = some c → k < D.length := fun hk => by
      simpa [← hM] using (List.getElem?_eq_some_iff.1 hk).1
    have hqi : q ≠ i := fun e => hpi' <| by
      have := (Valid.mate (w := .cap i :: w) hV).inv p (hlt hp)
      rw [hpq, e] at this
      simpa [mate] using this.symm
    have hqi' : q ≠ i + 1 := fun e => hpi <| by
      have := (Valid.mate (w := .cap i :: w) hV).inv p (hlt hp)
      rw [hpq, e] at this
      simpa [mate] using this.symm
    by_cases hd : M[i + 1]? = M[i]?.map TangleEnd.flip
    · refine (arrV_capS _ (zv j α w) hi' hp hpi hpi' hd).trans (Eq.trans ?_
        (arrV_capS _ (zv j α w) hi' hq hqi hqi' hd).symm)
      refine pre_congr _ ?_
      have htgt : (capS M i).tgt = erase2 M i := by simp [capS, Slice.tgt, Generator.tgt, erase2]
      rw [htgt]
      refine slide hj h g (by simp [erase2, ← hM, List.map_take, List.map_drop]) ?_ ?_ ?_
      · rw [getElem?_erase2 hi', ins2_del2 hpi hpi', hp]
      · rw [getElem?_erase2 hi', ins2_del2 hqi hqi', hq]
      · have := congrArg (del2 i) hpq
        simp only [mate, if_neg hpi, if_neg hpi'] at this
        rw [← this, del2_ins2]
    · have hz : ∀ {k : ℕ} (c : TangleEnd C), k ≠ i → k ≠ i + 1 →
          zv j α (.cap i :: w) (M.set k c) = 0 := by
        intro k c h1 h2
        refine pre_eq_zero _ _ fun e => hd ?_
        have hlen : ((M.set k c).take i).length = i := by simp; omega
        have e1 := congrArg (fun L => L[i]?) e
        have e2 := congrArg (fun L => L[i + 1]?) e
        simp only [Slice.src, capS, Generator.src] at e1 e2
        rw [List.getElem?_append_right (by omega)] at e1 e2
        simp [hlen, h1, h2] at e1 e2
        rw [← e1, ← e2]
        rfl
      exact (arrV_eq_zero _ hp (hz _ hpi hpi')).trans (arrV_eq_zero _ hq (hz _ hqi hqi')).symm
  | .cup i d :: w, D, hV@⟨hi, h⟩, A, B, g, M, p, q, hM, hp, hq, hpq => by
    have hi' : i ≤ M.length := by simpa [← hM] using hi
    have hpl : p < M.length := (List.getElem?_eq_some_iff.1 hp).1
    have hne : p ≠ q := fun e => by simp [e, hq] at hp
    have hm := Valid.mate h
    have hlen := length_insert2 hi d (!d)
    have hpl' : ins2 i p < (insert2 D i d !d).length := by
      rw [hlen, ← hM, List.length_map]
      exact ins2_lt i hpl
    have hil : i < (insert2 D i d !d).length := by omega
    have hil' : i + 1 < (insert2 D i d !d).length := by omega
    have hmap : ∀ (N : List (TangleEnd C)) (c : TangleEnd C), c.2 = d → N.map Prod.snd = D →
        (cupS N i c).tgt.map Prod.snd = insert2 D i d !d := fun N c hc hN => by
      simp [cupS, Slice.tgt, Generator.tgt, insert2, ← hN, List.map_take, List.map_drop, hc,
        TangleEnd.flip]
    have hget : ∀ (c : TangleEnd C) (k : ℕ), (cupS M i c).tgt[ins2 i k]? = M[k]? := fun c k => by
      simpa [cupS, Slice.tgt, Generator.tgt, insert2] using getElem?_insert2 hi' c c.flip k
    have hgetL : ∀ (c : TangleEnd C), (cupS M i c).tgt[i]? = some c := fun c => by
      simpa [cupS, Slice.tgt, Generator.tgt, insert2] using getElem?_insert2_left hi' c c.flip
    have hgetR : ∀ (c : TangleEnd C), (cupS M i c).tgt[i + 1]? = some c.flip := fun c => by
      simpa [cupS, Slice.tgt, Generator.tgt, insert2] using getElem?_insert2_right hi' c c.flip
    by_cases hclose : mate w i = i + 1
    · -- an arc beside a closed one
      have hclose' : mate w (i + 1) = i := by rw [← hclose, hm.inv _ hil]
      have hr : mate w (ins2 i p) = ins2 i q := by
        have hr1 : mate w (ins2 i p) ≠ i := fun e => by
          have := hm.inv _ hpl'; rw [e, hclose] at this; exact (ins2_ne i p).2 this.symm
        have hr2 : mate w (ins2 i p) ≠ i + 1 := fun e => by
          have := hm.inv _ hpl'; rw [e, hclose'] at this; exact (ins2_ne i p).1 this.symm
        simp only [mate, if_neg hr1, if_neg hr2] at hpq
        rw [← hpq, ins2_del2 hr1 hr2]
      have hlift : ∀ (N : List (TangleEnd C)), N.map Prod.snd = D →
          ∃ H, IsLift j (N.take i) (N.drop i) d (zv j α w) H := by
        intro N hN
        refine exists_isLift_of_slide hj fun {A' B'} g' => ?_
        have hiN : i ≤ N.length := by simpa [← hN] using hi
        have hl : (N.take i).length = i := by simp; omega
        have hline : (N.take i ++ (pairLine d A' B' ++ N.drop i)).map Prod.snd =
            insert2 D i d !d := by
          cases d <;> simp [insert2, ← hN, List.map_take, List.map_drop]
        rw [hl]
        cases d
        · exact slide hj h g' hline (by simp [hl])
            (by simp [hl]) hclose'
        · exact slide hj h g' hline (by simp [hl])
            (by simp [hl]) hclose
      have hset : ∀ (k : ℕ) (c : TangleEnd C) (x : Bool), M[k]?.map Prod.snd = some x → c.2 = x →
          (M.set k c).map Prod.snd = D := fun k c x hk hc => by
        rw [List.map_set, hM]
        have : D[k]? = some x := by rw [← hM, List.getElem?_map, hk]
        refine List.ext_getElem? fun n => ?_
        rw [List.getElem?_set]
        split_ifs with h1 h2 <;> simp_all
      have eup : upV p g (zv j α (.cup i d :: w)) M =
          closeV j α i d (upV (ins2 i p) g (zv j α w)) M := by
        refine Eq.trans (arrV_congr _ (K' := closeV j α i d (zv j α w)) hp ?_)
          (arrV_closeV hj _ _ d hi' hp (hlift _ (hset p _ true (by simp [hp]) rfl)))
        simp [zv, hclose]
      have edown : downV q g (zv j α (.cup i d :: w)) M =
          closeV j α i d (downV (ins2 i q) g (zv j α w)) M := by
        refine Eq.trans (arrV_congr _ (K' := closeV j α i d (zv j α w)) hq ?_)
          (arrV_closeV hj _ _ d hi' hq (hlift _ (hset q _ false (by simp [hq]) rfl)))
        simp [zv, hclose]
      rw [eup, edown]
      refine closeV_congr i d fun X => ?_
      have hline : M.take i ++ (pairLine d X X ++ M.drop i) = (cupS M i (X, d)).tgt := by
        simp [cupS, Slice.tgt, Generator.tgt, pairLine_self, TangleEnd.flip]
      rw [hline]
      exact slide hj h g (hmap M _ rfl hM) (by rw [hget, hp]) (by rw [hget, hq]) hr
    · -- a minimum that continues an arc
      have hjoin : ∀ N, zv j α (.cup i d :: w) N =
          pre (cupS N i (joinColour w N i, d)) (zv j α w) N := fun N => by simp [zv, hclose]
      have key : ∀ {a b : TangleEnd C} (f : endObject id a ⟶ endObject id b) {k : ℕ},
          M[k]? = some a → ∀ (c : C), joinColour w (M.set k b) i = c →
          arrV k f (zv j α (.cup i d :: w)) M =
            pre (cupS M i (c, d)) (arrV (ins2 i k) f (zv j α w)) M := by
        intro a b f k hk c hc
        refine Eq.trans (arrV_congr f (K' := fun L => pre (cupS L i (c, d)) (zv j α w) L) hk ?_)
          (arrV_cupS f _ (c, d) hi' hk)
        rw [hjoin, hc]
      have hmi : mate w i ≠ i := hm.ne hil
      have hcol : ∀ (k : ℕ) (c : TangleEnd C), del2 i (mate w i) ≠ k →
          joinColour w (M.set k c) i = joinColour w M i := fun k c hk => by
        simp [joinColour, endAt, List.getD_eq_getElem?_getD, Ne.symm hk]
      have hcol' : ∀ (k : ℕ) (c : TangleEnd C), del2 i (mate w i) = k → k < M.length →
          joinColour w (M.set k c) i = c.1 := fun k c hk hkl => by
        simp [joinColour, endAt, List.getD_eq_getElem?_getD, hk, hkl]
      by_cases hr1 : mate w (ins2 i p) = i
      · have hmi' : mate w i = ins2 i p := by have e := hm.inv _ hpl'; rwa [hr1] at e
        have hr2 : mate w (ins2 i p) ≠ i + 1 := by omega
        have hq' : q = del2 i (mate w (i + 1)) := by simp [← hpq, mate, hr1]
        have hm1 : mate w (i + 1) ≠ i := fun e => by
          have := hm.inv _ hil'; rw [e, hmi'] at this; exact (ins2_ne i p).2 this
        have hins : ins2 i q = mate w (i + 1) := by rw [hq', ins2_del2 hm1 (hm.ne hil')]
        obtain rfl : d = false := by
          have := hm.dir i hil
          rw [hmi', getElem?_insert2 hi, getElem?_insert2_left hi, ← hM, List.getElem?_map, hp]
            at this
          simpa using this.symm
        refine (key (a := (A, true)) (b := (B, true)) g hp B
            (hcol' p _ (by rw [hmi', del2_ins2]) hpl)).trans (Eq.trans ?_
          (key (a := (B, false)) (b := (A, false)) (rightAdjointMate g) hq A (by
            rw [hcol q _ (by rw [hmi', del2_ins2]; exact hne)]
            simp [joinColour, endAt, List.getD_eq_getElem?_getD, hmi', del2_ins2, hp])).symm)
        have s1 : pre (cupS M i (B, false)) (upV (ins2 i p) g (zv j α w)) M =
            pre (cupS M i (B, false)) (downV i g (zv j α w)) M :=
          pre_congr _ (slide hj h g (hmap M _ rfl hM) (by rw [hget, hp]) (hgetL _) hr1)
        have s2 : pre (cupS M i (A, false)) (upV (i + 1) g (zv j α w)) M =
            pre (cupS M i (A, false)) (downV (ins2 i q) g (zv j α w)) M :=
          pre_congr _ (slide hj h g (hmap M _ rfl hM) (hgetR _) (by rw [hget, hq]) hins.symm)
        refine s1.trans (Eq.trans ?_ s2)
        refine (pre_arrV (a := (B, false)) (b := (A, false)) (rightAdjointMate g) (zv j α w)
            (cupS M i (B, false)) (L := M) (l := M.take i) (r := (B, true) :: M.drop i)
            (by simp [cupS, Slice.src, Generator.src])
            (by simp [cupS, Slice.tgt, Generator.tgt, TangleEnd.flip]) (by simp; omega)).trans
          (Eq.trans ?_ (pre_arrV (a := (A, true)) (b := (B, true)) g (zv j α w)
            (cupS M i (A, false)) (L := M) (l := M.take i ++ [(A, false)]) (r := M.drop i)
            (by simp [cupS, Slice.src, Generator.src])
            (by simp [cupS, Slice.tgt, Generator.tgt, TangleEnd.flip]) (by simp; omega)).symm)
        have e := pullW_eq_of_evalEq (evalEq_arrow_cup false g) (M.take i) (M.drop i)
          (L := M) (t := M.take i ++ (A, false) :: (B, true) :: M.drop i)
          (t' := M.take i ++ (A, false) :: (B, true) :: M.drop i)
          (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            downS, arrowS, TangleEnd.flip])
          (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            upS, arrowS, TangleEnd.flip]) (zv j α w)
        simpa [Slice.whisker, cupS, upS, downS, arrowS] using e
      by_cases hr2 : mate w (ins2 i p) = i + 1
      · have hmi1 : mate w (i + 1) = ins2 i p := by rw [← hr2, hm.inv _ hpl']
        have hq' : q = del2 i (mate w i) := by simp [← hpq, mate, hr2]
        have hins : ins2 i q = mate w i := by rw [hq', ins2_del2 hmi hclose]
        obtain rfl : d = true := by
          have := hm.dir (i + 1) hil'
          rw [hmi1, getElem?_insert2 hi, getElem?_insert2_right hi, ← hM, List.getElem?_map, hp]
            at this
          simpa using this.symm
        refine (key (a := (A, true)) (b := (B, true)) g hp B (by
            rw [hcol p _ (by rw [← hq']; exact hne.symm)]
            simp [joinColour, endAt, List.getD_eq_getElem?_getD, ← hq', hq])).trans (Eq.trans ?_
          (key (a := (B, false)) (b := (A, false)) (rightAdjointMate g) hq A
            (hcol' q _ hq'.symm (List.getElem?_eq_some_iff.1 hq).1)).symm)
        have s1 : pre (cupS M i (B, true)) (upV (ins2 i p) g (zv j α w)) M =
            pre (cupS M i (B, true)) (downV (i + 1) g (zv j α w)) M :=
          pre_congr _ (slide hj h g (hmap M _ rfl hM) (by rw [hget, hp]) (hgetR _) hr2)
        have s2 : pre (cupS M i (A, true)) (upV i g (zv j α w)) M =
            pre (cupS M i (A, true)) (downV (ins2 i q) g (zv j α w)) M :=
          pre_congr _ (slide hj h g (hmap M _ rfl hM) (hgetL _) (by rw [hget, hq]) hins.symm)
        refine s1.trans (Eq.trans ?_ s2)
        refine (pre_arrV (a := (B, false)) (b := (A, false)) (rightAdjointMate g) (zv j α w)
            (cupS M i (B, true)) (L := M) (l := M.take i ++ [(B, true)]) (r := M.drop i)
            (by simp [cupS, Slice.src, Generator.src])
            (by simp [cupS, Slice.tgt, Generator.tgt, TangleEnd.flip]) (by simp; omega)).trans
          (Eq.trans ?_ (pre_arrV (a := (A, true)) (b := (B, true)) g (zv j α w)
            (cupS M i (A, true)) (L := M) (l := M.take i) (r := (A, false) :: M.drop i)
            (by simp [cupS, Slice.src, Generator.src])
            (by simp [cupS, Slice.tgt, Generator.tgt, TangleEnd.flip]) (by simp; omega)).symm)
        have e := pullW_eq_of_evalEq (evalEq_arrow_cup true g) (M.take i) (M.drop i)
          (L := M) (t := M.take i ++ (B, true) :: (A, false) :: M.drop i)
          (t' := M.take i ++ (B, true) :: (A, false) :: M.drop i)
          (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            upS, arrowS, TangleEnd.flip])
          (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
            downS, arrowS, TangleEnd.flip]) (zv j α w)
        simpa [Slice.whisker, cupS, upS, downS, arrowS] using e.symm
      -- the two ends of the arc are away from the minimum
      have hr : mate w (ins2 i p) = ins2 i q := by
        have := hpq
        simp only [mate, if_neg hr1, if_neg hr2] at this
        rw [← this, ins2_del2 hr1 hr2]
      have hmi2 : ∀ k, (k = p ∨ k = q) → del2 i (mate w i) ≠ k := by
        intro k hk e
        have e' : mate w i = ins2 i k := by rw [← e, ins2_del2 hmi hclose]
        have := hm.inv i hil
        rw [e'] at this
        rcases hk with rfl | rfl
        · exact hr1 this
        · have h2 := hm.inv _ hpl'
          rw [hr, this] at h2
          exact (ins2_ne i p).1 h2.symm
      refine (key (a := (A, true)) (b := (B, true)) g hp _
          (hcol p _ (hmi2 p (Or.inl rfl)))).trans (Eq.trans ?_
        (key (a := (B, false)) (b := (A, false)) (rightAdjointMate g) hq _
          (hcol q _ (hmi2 q (Or.inr rfl)))).symm)
      exact pre_congr _ (slide hj h g (hmap M _ rfl hM) (by rw [hget, hp]) (by rw [hget, hq]) hr)

/-- The families in the colour of an arc between neighbouring ends factor through the legs. -/
theorem exists_isLift_zv (hj : IsRightDualCoend F j) {w : List Ev} {l r : List (TangleEnd C)}
    {d : Bool} (h : Valid w (l.map Prod.snd ++ d :: (!d) :: r.map Prod.snd))
    (hm : mate w l.length = l.length + 1) : ∃ H, IsLift j l r d (zv j α w) H := by
  have hm' : mate w (l.length + 1) = l.length := by
    rw [← hm, h.mate.inv _ (by simp)]
  refine exists_isLift_of_slide hj fun {A B} g => ?_
  cases d
  · exact slide hj h g (by simp) (by simp) (by simp)
      hm'
  · exact slide hj h g (by simp) (by simp) (by simp)
      hm

end Lyubashenko.Contraction
