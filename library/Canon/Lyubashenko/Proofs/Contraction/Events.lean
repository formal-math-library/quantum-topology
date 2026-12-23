import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Lyubashenko.Proofs.Contraction.InterchangeMinima

/-!
# The contraction of a sliced diagram

The word of events of a coupon-free sliced diagram closes up its bottom line, and the words of
diagrams that differ by Turaev moves have one contraction.

## Main definitions

* `Lyubashenko.Contraction.evs`: the word of events of a word of slices.

## Main results

* `Lyubashenko.Contraction.valid_evs`: the word of a diagram closes up.
* `Lyubashenko.Contraction.sim_of_equivalent`: equivalent diagrams have similar words.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w v u

variable {κ : Type w}

/-- The event of a slice. -/
def evOf : Slice κ (NoCoupon κ) → Ev
  | ⟨l, .crossing _ _ o, _⟩ => .cross l.length o
  | ⟨l, .cup a, _⟩ => .cup l.length a.2
  | ⟨l, .cap _, _⟩ => .cap l.length
  | ⟨_, .coupon box, _⟩ => nomatch box

/-- The events of a word of slices, the lowest first. -/
def evs (s : List (Slice κ (NoCoupon κ))) : List Ev := s.map evOf

theorem evs_append (s t : List (Slice κ (NoCoupon κ))) : evs (s ++ t) = evs s ++ evs t :=
  List.map_append

/-- The events of a word that ends on the empty line close up its first line. -/
theorem valid_evs : ∀ {w : List (Slice κ (NoCoupon κ))} {s : List (TangleEnd κ)},
    IsPath s w [] → Valid (evs w) (s.map Prod.snd)
  | [], _, h => by obtain rfl := h; rfl
  | ⟨l, g, r⟩ :: w, _, ⟨rfl, h⟩ => by
    have ih := valid_evs h
    have e : ∀ (t : List (TangleEnd κ)), (l ++ t).map Prod.snd = l.map Prod.snd ++ t.map Prod.snd :=
      fun t => List.map_append
    cases g with
    | crossing a b o =>
      refine ⟨by simp [Slice.src, Generator.src], ?_⟩
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append, e, List.map_cons]
      rw [show l.length = (l.map Prod.snd).length by simp, swapAt_append]
      simpa [Slice.tgt, Generator.tgt, evs, evOf] using ih
    | cup a =>
      refine ⟨by simp [Slice.src, Generator.src], ?_⟩
      simp only [Slice.src, Generator.src, List.nil_append, e]
      rw [show l.length = (l.map Prod.snd).length by simp, insert2_append]
      simpa [Slice.tgt, Generator.tgt, evs, evOf, TangleEnd.flip] using ih
    | cap a =>
      refine ⟨by simp [Slice.src, Generator.src], ?_, ?_⟩
      · simp [Slice.src, Generator.src, TangleEnd.flip]
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append, e, List.map_cons]
      rw [show l.length = (l.map Prod.snd).length by simp, erase2_append]
      simpa [Slice.tgt, Generator.tgt, evs, evOf] using ih
    | coupon box => exact nomatch box

section Lists

variable {α : Type w}

theorem exists_split_at {D : List α} {k : ℕ} (h : k < D.length) :
    ∃ l x r, D = l ++ x :: r ∧ l.length = k := by
  obtain ⟨l, r, e, e'⟩ := exists_split (L := D) (p := k) (a := D[k]) (by simp)
  exact ⟨l, _, r, e, e'⟩

theorem insert2_succ (l r : List α) (x a b : α) :
    insert2 (l ++ x :: r) (l.length + 1) a b = l ++ x :: a :: b :: r := by
  rw [show l ++ x :: r = (l ++ [x]) ++ r by simp, show l.length + 1 = (l ++ [x]).length by simp,
    insert2_append]
  simp

theorem swapAt_succ (l r : List α) (x a b : α) :
    swapAt (l ++ x :: a :: b :: r) (l.length + 1) = l ++ x :: b :: a :: r := by
  rw [show l ++ x :: a :: b :: r = (l ++ [x]) ++ a :: b :: r by simp,
    show l.length + 1 = (l ++ [x]).length by simp, swapAt_append]
  simp

theorem erase2_succ (l r : List α) (x a b : α) :
    erase2 (l ++ x :: a :: b :: r) (l.length + 1) = l ++ x :: r := by
  rw [show l ++ x :: a :: b :: r = (l ++ [x]) ++ a :: b :: r by simp,
    show l.length + 1 = (l ++ [x]).length by simp, erase2_append]
  simp

theorem getElem?_pair (l r : List α) (x a b : α) :
    (l ++ x :: a :: b :: r)[l.length + 1]? = some a ∧
      (l ++ x :: a :: b :: r)[l.length + 1 + 1]? = some b := by
  rw [show l ++ x :: a :: b :: r = (l ++ [x]) ++ a :: b :: r by simp,
    show l.length + 1 = (l ++ [x]).length by simp]
  exact ⟨by simp, by rw [List.getElem?_append_right (by omega)]; simp⟩

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A crossing and a remote maximum commute. -/
theorem sim_cross_cap {a : List Ev} {D : List Bool} {i p : ℕ} {o : Bool} (h : i + 1 < p)
    (hV : Valid (.cross i o :: .cap p :: a) D) :
    Sim j α D (.cross i o :: .cap p :: a) (.cap p :: .cross i o :: a) := by
  obtain ⟨hi, hp, hd, ha⟩ := hV
  rw [length_swapAt] at hp
  refine (sim_cap_cross (Or.inl ⟨h, rfl⟩) ⟨hp, ?_, ?_, ?_⟩).symm
  · rwa [getElem?_swapAt _ _ _ hi, getElem?_swapAt _ _ _ hi,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hd
  · rw [length_erase2 hp]; omega
  · rwa [← erase2_swapAt (k' := i) (Or.inl ⟨h, rfl⟩) hp hi]

/-- Distant events commute. -/
theorem sim_interchange (hj : IsRightDualCoend F j) (g h : Generator κ (NoCoupon κ))
    (m l r : List (TangleEnd κ)) {a : List Ev} {D : List Bool}
    (hV : Valid (evs ([⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩].map (Slice.whisker · l r)) ++ a)
      D) :
    Sim j α D (evs ([⟨[], g, m ++ h.src⟩, ⟨g.tgt ++ m, h, []⟩].map (Slice.whisker · l r)) ++ a)
      (evs ([⟨g.src ++ m, h, []⟩, ⟨[], g, m ++ h.tgt⟩].map (Slice.whisker · l r)) ++ a) := by
  cases g with
  | coupon box => exact nomatch box
  | crossing x y o =>
    have e : ∀ c d : TangleEnd κ, (l ++ c :: d :: m).length = l.length + 2 + m.length :=
      fun c d => by simp; omega
    cases h with
    | coupon box => exact nomatch box
    | crossing u v o' =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append] at hV ⊢
      exact sim_cross_cross (by omega) hV
    | cup u =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append] at hV ⊢
      exact sim_cross_cup hj (Or.inl ⟨by omega, rfl⟩) hV
    | cap u =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append] at hV ⊢
      exact sim_cross_cap (by omega) hV
  | cup x =>
    have e : ∀ c d : TangleEnd κ, (l ++ c :: d :: m).length = l.length + m.length + 2 :=
      fun c d => by simp; omega
    cases h with
    | coupon box => exact nomatch box
    | crossing u v o' =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append, List.length_append]
        at hV ⊢
      exact sim_cup_cross hj (Or.inr ⟨Nat.le_add_right _ _, rfl⟩) hV
    | cup u =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append, List.length_append]
        at hV ⊢
      exact sim_cup_cup hj m.length hV
    | cap u =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append, List.length_append]
        at hV ⊢
      exact sim_cup_cap hj (Or.inr ⟨Nat.le_add_right _ _, rfl, rfl⟩) hV
  | cap x =>
    have e : ∀ c d : TangleEnd κ, (l ++ c :: d :: m).length = l.length + m.length + 2 :=
      fun c d => by simp; omega
    cases h with
    | coupon box => exact nomatch box
    | crossing u v o' =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append, List.length_append]
        at hV ⊢
      have hi := hV.2.2.1
      rcases Nat.lt_or_ge (l.length + 1) (l.length + m.length + 2) with h' | h'
      · exact sim_cap_cross (Or.inr ⟨h', rfl⟩) hV
      · omega
    | cup u =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append, List.length_append]
        at hV ⊢
      exact sim_cap_cup hj (Or.inl ⟨by omega, rfl, rfl⟩) hV
    | cap u =>
      simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, Generator.src,
        Generator.tgt, e, List.append_nil, List.cons_append, List.nil_append, List.length_append]
        at hV ⊢
      exact sim_cap_cap (Nat.le_add_right _ _) hV

/-- A Turaev move gives similar words, read from whichever side closes up. -/
theorem sim_move (hj : IsRightDualCoend F j) {w w' : List (Slice κ (NoCoupon κ))}
    (h : Move w w') (l r : List (TangleEnd κ)) (a : List Ev) :
    (∀ D, Valid (evs (w.map (Slice.whisker · l r)) ++ a) D →
      Sim j α D (evs (w.map (Slice.whisker · l r)) ++ a)
        (evs (w'.map (Slice.whisker · l r)) ++ a)) ∨
    (∀ D, Valid (evs (w'.map (Slice.whisker · l r)) ++ a) D →
      Sim j α D (evs (w'.map (Slice.whisker · l r)) ++ a)
        (evs (w.map (Slice.whisker · l r)) ++ a)) := by
  cases h with
  | interchange g h m => exact Or.inl fun D hV => sim_interchange hj g h m l r hV
  | curl c o =>
    refine Or.inl fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append, List.length_append, List.length_singleton] at hV ⊢
    obtain ⟨hk, -, -, hd, ha⟩ := hV
    obtain ⟨p, x, q, rfl, hp⟩ := exists_split_at (Nat.lt_of_succ_le hk)
    rw [← hp, insert2_succ, swapAt_append] at hd ha
    rw [(getElem?_pair _ _ _ _ _).1, (getElem?_pair _ _ _ _ _).2] at hd
    rw [erase2_succ] at ha
    obtain rfl : x = c.2 := (by simpa using hd : c.2 = x).symm
    exact sim_curl o (by simp [← hp]) ha
  | crossingPair x y o =>
    refine Or.inl fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append] at hV ⊢
    obtain ⟨hk, -, ha⟩ := hV
    obtain ⟨p, u, v, q, rfl, hp⟩ := exists_split_two hk
    rw [← hp, swapAt_append, swapAt_append] at ha
    exact sim_crossingPair o hk ha
  | triangle x y z =>
    refine Or.inl fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append, List.length_append, List.length_singleton] at hV ⊢
    exact sim_triangle hV
  | zigzagLeft c =>
    refine Or.inl fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append, List.length_append, List.length_singleton] at hV ⊢
    obtain ⟨hk, -, hd, ha⟩ := hV
    obtain ⟨p, x, q, rfl, hp⟩ := exists_split_at (Nat.lt_of_succ_le hk)
    rw [← hp, insert2_succ] at hd ha
    rw [erase2_append] at ha
    rw [(getElem?_pair _ _ _ _ _).1] at hd
    obtain rfl : x = c.2 := (by simpa [TangleEnd.flip] using hd : c.2 = x).symm
    have hc : c.flip.2 = !c.2 := rfl
    rw [hc] at ha ⊢
    rw [Bool.not_not] at ha
    exact sim_zigzagLeft (by simp [← hp]) ha
  | zigzagRight c =>
    refine Or.inl fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append, List.length_append, List.length_singleton] at hV ⊢
    obtain ⟨hk₀, hk, hd, ha⟩ := hV
    rw [length_insert2 hk₀] at hk
    obtain ⟨p, x, q, rfl, hp⟩ := exists_split_at (D := D) (k := l.length) (by omega)
    rw [← hp, insert2_append] at hd ha
    rw [erase2_succ] at ha
    rw [(getElem?_pair _ _ _ _ _).1, (getElem?_pair _ _ _ _ _).2] at hd
    obtain rfl : x = c.2 := by simpa using hd
    exact sim_zigzagRight (by simp [← hp]) ha
  | slideCup x c o =>
    refine Or.inl fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append, List.length_append, List.length_singleton] at hV ⊢
    obtain ⟨hk, -, -, ha⟩ := hV
    obtain ⟨p, y, q, rfl, hp⟩ := exists_split_at (Nat.lt_of_succ_le hk)
    rw [← hp, insert2_succ, swapAt_append, swapAt_succ] at ha
    refine sim_slideCup hj o (by simp [← hp]) ⟨by simp [← hp], ?_⟩
    rwa [← hp, insert2_append]
  | slideCap x c o =>
    refine Or.inr fun D hV => ?_
    simp only [evs, evOf, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.cons_append, List.nil_append, List.length_append, List.length_singleton] at hV ⊢
    exact (sim_slideCap o hV).symm

/-- Equivalent diagrams have similar words. -/
theorem sim_of_equivalent (hj : IsRightDualCoend F j) {s : List (TangleEnd κ)}
    {d d' : SlicedTangle κ (NoCoupon κ) s []} (h : d.Equivalent d') :
    Sim j α (s.map Prod.snd) (evs d.slices) (evs d'.slices) := by
  induction h with
  | rel x y h =>
    obtain ⟨b, a, w, w', l, r, hm, hd, hd'⟩ := h
    rcases hm with hm | ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩
    · have hx := valid_evs x.isPath
      have hy := valid_evs y.isPath
      rw [hd, evs_append, evs_append] at hx ⊢
      rw [hd', evs_append, evs_append] at hy ⊢
      rcases sim_move (j := j) (α := α) hj hm l r (evs a) with hs | hs
      · exact Sim.append (evs b) hx fun D hD => hs D hD
      · exact (Sim.append (evs b) hy fun D hD => hs D hD).symm
    · exact nomatch box
    · exact nomatch box
  | refl x => exact Sim.refl (valid_evs x.isPath)
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Equivalent closed diagrams have one contraction. -/
theorem zv_evs_eq_of_equivalent (hj : IsRightDualCoend F j)
    {d d' : SlicedTangle κ (NoCoupon κ) [] []} (h : d.Equivalent d') :
    zv j α (evs d.slices) [] = zv j α (evs d'.slices) [] :=
  (sim_of_equivalent (α := α) hj h).zv_eq [] rfl fun _ hn => absurd hn (Nat.not_lt_zero _)

end Lyubashenko.Contraction
