import Canon.Lemmas.Tangle.Ribbon.EventRelations
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.MorseWord

/-!
# Crossings at cups and caps, for words of slabs

The relations of the presented ribbon category at a critical point of the height, as equalities
between the morphisms of words of slabs: a strand between the legs of a cap leaves through the
left leg or through the right leg, a strand enters between the legs of a cup through the left
leg or through the right leg, and a cap or a cup with crossed legs is the cap or the cup with
one curl on its left leg.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-! ### A strand passes a cap or a cup -/

/-- Two crossings of a strand `t` with the feet of a cap, followed by the cap with the strand on
its left, give the same morphism as the cap with the strand on its right. -/
private theorem ofWord_capLeft (s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩,
      ⟨[t], .cap s, []⟩] w)
    (h' : IsPath v [⟨[], .cap s, [t]⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨rfl, rfl⟩ := h'
  exact MonoidalQuotient.functor_map_eq (Rel.capLeft s t)

/-- Two crossings of a strand `t` with the feet of a cap, followed by the cap with the strand on
its right, give the same morphism as the cap with the strand on its left. -/
private theorem ofWord_capRight (s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .box (true, t, !s), [s]⟩, ⟨[!s], .box (true, t, s), []⟩,
      ⟨[], .cap s, [t]⟩] w)
    (h' : IsPath v [⟨[t], .cap s, []⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨rfl, rfl⟩ := h'
  exact MonoidalQuotient.functor_map_eq (Rel.capRight s t)

/-- A cup with a strand `t` on its left, followed by two crossings of the strand with the feet of
the cup, gives the same morphism as the cup with the strand on its right. -/
private theorem ofWord_cupRight (s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩,
      ⟨[s], .box (true, t, !s), []⟩] w)
    (h' : IsPath v [⟨[], .cup s, [t]⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨rfl, rfl⟩ := h'
  exact MonoidalQuotient.functor_map_eq (Rel.cupRight s t)

/-- A cup with a strand `t` on its right, followed by two crossings of the strand with the feet
of the cup, gives the same morphism as the cup with the strand on its left. -/
private theorem ofWord_cupLeft (s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩,
      ⟨[], .box (true, s, t), [!s]⟩] w)
    (h' : IsPath v [⟨[t], .cup s, []⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨rfl, rfl⟩ := h'
  exact MonoidalQuotient.functor_map_eq (Rel.cupLeft s t)

/-- A6 (a crossing passes the top of a cap). A strand of sign `t` between the legs of a cap
of sign `s` leaves through the left leg or through the right leg; `p` says that the cap is in
front. -/
theorem ofWord_cross_cap (p s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .box (p, !s, t), [s]⟩, ⟨[t], .cap s, []⟩] w)
    (h' : IsPath v [⟨[!s], .box (!p, t, s), []⟩, ⟨[], .cap s, [t]⟩] w) :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : v = [!s, t, s] := h.1
  obtain rfl : [t] = w := h.2.2
  cases p
  · have e₁ : IsPath (S := sig) [!s, t, s] [⟨[], .box (false, !s, t), [s]⟩,
        ⟨[], .box (true, t, !s), [s]⟩, ⟨[!s], .box (true, t, s), []⟩, ⟨[], .cap s, [t]⟩] [t] := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (ofWord_eq_of_window (wb := [⟨[], .box (false, !s, t), [s]⟩]) (L := []) (R := [])
      (wt := []) h e₁ (fun _ _ e e' => (ofWord_capRight s t e' e).symm)).trans
      (ofWord_eq_of_window (wb := []) (L := []) (R := [s])
        (wt := [⟨[!s], .box (true, t, s), []⟩, ⟨[], .cap s, [t]⟩]) e₁ h'
        (fun _ _ e e' => ofWord_cross_cross false (!s) t e e'))
  · have e₁ : IsPath (S := sig) [!s, t, s] [⟨[!s], .box (false, t, s), []⟩,
        ⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩, ⟨[t], .cap s, []⟩] [t] := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (ofWord_eq_of_window (wb := []) (L := [!s]) (R := [])
      (wt := [⟨[], .box (true, !s, t), [s]⟩, ⟨[t], .cap s, []⟩]) e₁ h
      (fun _ _ e e' => ofWord_cross_cross false t s e e')).symm.trans
      (ofWord_eq_of_window (wb := [⟨[!s], .box (false, t, s), []⟩]) (L := []) (R := [])
        (wt := []) e₁ h' (fun _ _ e e' => ofWord_capLeft s t e e'))

/-- A7 (a crossing passes the bottom of a cup). A strand of sign `t` enters between the legs
of a cup of sign `s` through the left leg or through the right leg; `p` says that the strand
is in front. -/
theorem ofWord_cup_cross (p s t : Bool) {v w : List Bool}
    (h : IsPath v [⟨[t], .cup s, []⟩, ⟨[], .box (p, t, s), [!s]⟩] w)
    (h' : IsPath v [⟨[], .cup s, [t]⟩, ⟨[s], .box (!p, !s, t), []⟩] w) :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : v = [t] := h.1
  obtain rfl : [s, t, !s] = w := h.2.2
  cases p
  · have e₁ : IsPath (S := sig) [t] [⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩,
        ⟨[], .box (true, s, t), [!s]⟩, ⟨[], .box (false, t, s), [!s]⟩] [s, t, !s] := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (ofWord_eq_of_window (wb := []) (L := []) (R := [])
      (wt := [⟨[], .box (false, t, s), [!s]⟩]) e₁ h
      (fun _ _ e e' => ofWord_cupLeft s t e e')).symm.trans
      (ofWord_eq_of_window (wb := [⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩]) (L := [])
        (R := [!s]) (wt := []) e₁ h' (fun _ _ e e' => ofWord_cross_cross true s t e e'))
  · have e₁ : IsPath (S := sig) [t] [⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩,
        ⟨[s], .box (true, t, !s), []⟩, ⟨[s], .box (false, !s, t), []⟩] [s, t, !s] := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (ofWord_eq_of_window (wb := [⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩])
      (L := [s]) (R := []) (wt := []) e₁ h
      (fun _ _ e e' => ofWord_cross_cross true t (!s) e e')).symm.trans
      (ofWord_eq_of_window (wb := []) (L := []) (R := [])
        (wt := [⟨[s], .box (false, !s, t), []⟩]) e₁ h'
        (fun _ _ e e' => ofWord_cupRight s t e e'))

/-! ### Caps and cups with crossed legs -/

/-- The negative curl to the left of a strand is the partial trace of the inverse braiding over
its left factor. -/
theorem curlL_false (s : Bool) :
    curlL false s = @Pivotal.leftPartialTrace _ _ _ (pt s) (pt (!s)) (pairing s) (pairing' s) _ _
      (β_ (pt s) (pt s)).inv := by
  rw [braiding_pt_pt]
  rfl

/-- The cup of sign `!s` is the cup of sign `s`, the inverse twist and the inverse crossing. -/
theorem cup'_eq_inv (s : Bool) :
    cup' s = cup s ≫ (twistPt s).inv ▷ pt (!s) ≫ (β_ (pt (!s)) (pt s)).inv := by
  let _ := pairing s
  let _ := pairing' s
  have h := Pivotal.coevaluation_comp_leftPartialTrace_braiding_inv (pt s) (pt (!s))
  rw [← curlL_false, curlL_neg] at h
  exact h.symm

/-- A cap of sign `s` after a crossing of its legs is the cap of sign `!s` after a curl of its
left leg, with the crossing of the other kind. -/
private theorem ofWord_cross_cap_curl (q s : Bool)
    (h : IsPath (S := sig) [s, !s] [⟨[], .box (!q, s, !s), []⟩, ⟨[], .cap s, []⟩] [])
    (h' : IsPath (S := sig) [s, !s] [⟨[s], .cup s, [!s]⟩, ⟨[], .box (q, s, s), [!s, !s]⟩,
      ⟨[s], .cap (!s), [!s]⟩, ⟨[], .cap (!s), []⟩] []) : ofWord _ h = ofWord _ h' := by
  cases q
  · change (β_ (pt s) (pt (!s))).hom ≫ cap s = (twistPt s).inv ▷ pt (!s) ≫ cap' s
    rw [cap'_eq s, inv_hom_whiskerRight_assoc]
  · change (X (!s) s).inv ≫ cap s = (twistPt s).hom ▷ pt (!s) ≫ cap' s
    rw [cap'_eq_inv s, hom_inv_whiskerRight_assoc, braiding_pt_pt]

/-- A8 (cusp at a maximum). A cap with crossed legs is the cap with one curl on its left leg:
a positive curl when the crossing is positive, that is, when `p` is false. -/
theorem ofWord_cross_cap_self (p s : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .box (p, !s, s), []⟩, ⟨[], .cap (!s), []⟩] w)
    (h' : IsPath v (twistSlabs (if p then -1 else 1) (!s) [] [s] ++ [⟨[], .cap s, []⟩]) w) :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : v = [!s, s] := h.1
  obtain rfl : [] = w := h.2.2
  cases p <;> cases s
  · exact ofWord_cross_cap_curl true true h h'
  · exact ofWord_cross_cap_curl true false h h'
  · exact ofWord_cross_cap_curl false true h h'
  · exact ofWord_cross_cap_curl false false h h'

/-- A cup of sign `!s` followed by a crossing of its legs is the cup of sign `s` followed by a
curl of its left leg, with the crossing of the other kind. -/
private theorem ofWord_cup_cross_curl (q s : Bool)
    (h : IsPath (S := sig) [] [⟨[], .cup (!s), []⟩, ⟨[], .box (!q, !s, s), []⟩] [s, !s])
    (h' : IsPath (S := sig) [] [⟨[], .cup s, []⟩, ⟨[s], .cup s, [!s]⟩,
      ⟨[], .box (q, s, s), [!s, !s]⟩, ⟨[s], .cap (!s), [!s]⟩] [s, !s]) :
    ofWord _ h = ofWord _ h' := by
  cases q
  · change cup' s ≫ (β_ (pt (!s)) (pt s)).hom = cup s ≫ (twistPt s).inv ▷ pt (!s)
    rw [cup'_eq_inv s]
    simp
  · change cup' s ≫ (X s (!s)).inv = cup s ≫ (twistPt s).hom ▷ pt (!s)
    rw [cup'_eq s, braiding_pt_pt]
    simp

/-- A9 (cusp at a minimum). A cup with crossed legs is the cup with one curl on its left
leg. -/
theorem ofWord_cup_cross_self (p s : Bool) {v w : List Bool}
    (h : IsPath v [⟨[], .cup (!s), []⟩, ⟨[], .box (p, !s, s), []⟩] w)
    (h' : IsPath v ([⟨[], .cup s, []⟩] ++ twistSlabs (if p then -1 else 1) s [] [!s]) w) :
    ofWord _ h = ofWord _ h' := by
  obtain rfl : v = [] := h.1
  obtain rfl : [s, !s] = w := h.2.2
  cases p <;> cases s
  · exact ofWord_cup_cross_curl true false h h'
  · exact ofWord_cup_cross_curl true true h h'
  · exact ofWord_cup_cross_curl false false h h'
  · exact ofWord_cup_cross_curl false true h h'

end RibbonCat

end TangleB
