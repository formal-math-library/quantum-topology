/-
Toggling the third side of a wedge lowers the number of crossings with the direction.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Winding
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Wedges and crossings

Fix a simple direction `xy`. Adding or removing the third side of its wedge does not change the
wedge. If a filling system `b` without the third side of its wedge is enlarged by one arc, and
the result has the third side of its own wedge, then removing that side gives `b` or a system that
crosses `xy` fewer times than `b`.

## Main results

* `StatementNotions.OpenModuli.IsFilling.exists_isWedge`: wedges exist.
* `StatementNotions.OpenModuli.IsWedge.union`, `StatementNotions.OpenModuli.IsWedge.diff`: the wedge
  does not change.
* `StatementNotions.OpenModuli.IsWedge.ncard_crosses_lt`: the number of crossings drops.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

variable (G) in
/-- The point `x` is fixed by an element other than the identity, as is the lift of a free circle,
or has a next and a previous point, as has the lift of a free interval. -/
def IsFreePart (x : C) : Prop :=
  (∃ g : G, g ≠ 1 ∧ g • x = x) ∨
    (∃ y, y ≠ x ∧ ∀ z, ¬ sbtw x z y) ∧ ∃ y, y ≠ x ∧ ∀ z, ¬ sbtw y z x

namespace IsFilling

variable [IsFareyAction G C] {b : Set (Sym2 C)} (hb : IsFilling G b) {x y : C}

include hb

omit [IsFareyAction G C] in
/-- Finitely many neighbours of a point lie between two other points. -/
theorem finite_neighbours {p q : C} (h : sbtw x p q) :
    {w | s(x, w) ∈ b ∧ sbtw p w q}.Finite := by
  refine Set.Finite.of_injOn (f := fun w => s(x, w)) (t := {s ∈ b | Crosses s s(p, q)})
    (fun w hw => ⟨hw.1, ?_⟩) (fun w _ w' _ e => Sym2.congr_right.1 e) (hb.finite_crosses p q)
  have hw := hw.2
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
  simp only [crosses_iff, hL] at *
  grind

/-- A point has neighbours on both sides of every direction. -/
theorem exists_neighbour (hx : IsFreePart G x) (hxy : x ≠ y) (h : s(x, y) ∉ b) :
    (∃ u, s(x, u) ∈ b ∧ sbtw x u y) ∧ ∃ v, s(x, v) ∈ b ∧ sbtw y v x := by
  rcases hx with ⟨g, hg, hgx⟩ | ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩
  · obtain ⟨w, hw⟩ := hb.exists_mem x
    have hgx' : g⁻¹ • x = x := by rw [inv_smul_eq_iff, hgx]
    -- the neighbours of `x` have no first and no last one
    have key : ∀ w, s(x, w) ∈ b → (∃ w', s(x, w') ∈ b ∧ sbtw x w' w) ∧
        ∃ w', s(x, w') ∈ b ∧ sbtw x w w' := by
      intro w hw
      have hxw := hb.ne _ _ hw
      have m1 := hb.smul_mem g _ _ hw
      have m2 := hb.smul_mem g⁻¹ _ _ hw
      rw [hgx] at m1
      rw [hgx'] at m2
      rcases sbtw_or_sbtw hxw (hb.ne _ _ m1) fun e => hg
        (IsFareyAction.eq_one_of_smul_eq g x w hxw hgx e.symm) with c | c
      · refine ⟨⟨g⁻¹ • w, m2, ?_⟩, g • w, m1, c⟩
        rwa [← sbtw_smul_iff g, smul_inv_smul, hgx]
      · refine ⟨⟨g • w, m1, c⟩, g⁻¹ • w, m2, ?_⟩
        rwa [← sbtw_smul_iff g, smul_inv_smul, hgx]
    have hxw := hb.ne _ _ hw
    have hyT : ∀ w, s(x, w) ∈ b → w ≠ y := by
      rintro w hw rfl
      exact h hw
    have hxT : ∀ w, s(x, w) ∈ b → w ≠ x := fun w hw => (hb.ne _ _ hw).symm
    have hwy := hyT w hw
    constructor
    · by_contra hno
      push Not at hno
      have c : sbtw x y w := (sbtw_or_sbtw hxy hxw hwy.symm).resolve_right (hno w hw)
      have hfin := hb.finite_neighbours c
      obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
      obtain ⟨m, hm, hm'⟩ := Set.exists_min_image ({w' | s(x, w') ∈ b ∧ sbtw y w' w} ∪ {w}) id
        (hfin.union (Set.finite_singleton w)) ⟨w, Or.inr rfl⟩
      have hmw : m ≤ w := hm' w (Or.inr rfl)
      have hmb : s(x, m) ∈ b := by
        rcases hm with hm | rfl
        exacts [hm.1, hw]
      obtain ⟨⟨p, hp, hpm⟩, -⟩ := key m hmb
      have h1 := hno p hp
      have h2 := hyT p hp
      have h3 : p < m := by
        have := h0 m
        have := h0 p
        clear hm hm' key hno hfin hyT hxT
        simp only [hL] at *
        grind
      refine (hm' p (Or.inl ⟨hp, ?_⟩)).not_gt h3
      have := h0 y
      have := h0 p
      clear hm hm' key hno hfin hyT
      replace hxT := hxT p hp
      simp only [hL] at *
      grind
    · by_contra hno
      push Not at hno
      have c : sbtw x w y := (sbtw_or_sbtw hxw hxy hwy).resolve_right fun hc =>
        hno w hw (sbtw_cyclic_left hc)
      have hfin := hb.finite_neighbours c
      obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
      obtain ⟨m, hm, hm'⟩ := Set.exists_max_image ({w' | s(x, w') ∈ b ∧ sbtw w w' y} ∪ {w}) id
        (hfin.union (Set.finite_singleton w)) ⟨w, Or.inr rfl⟩
      have hmw : w ≤ m := hm' w (Or.inr rfl)
      have hmb : s(x, m) ∈ b := by
        rcases hm with hm | rfl
        exacts [hm.1, hw]
      obtain ⟨-, p, hp, hpm⟩ := key m hmb
      have h1 := hno p hp
      have h2 := hyT p hp
      have h3 : m < p := by
        have := h0 m
        have := h0 p
        clear hm hm' key hno hfin hyT hxT
        simp only [hL] at *
        grind
      refine (hm' p (Or.inl ⟨hp, ?_⟩)).not_gt h3
      have := h0 y
      have := h0 p
      clear hm hm' key hno hfin hyT
      replace hxT := hxT p hp
      simp only [hL] at *
      grind
  · have mp := hb.side_mem x p hp.symm hp'
    have mq := hb.side_mem q x hq hq'
    rw [Sym2.eq_swap] at mq
    refine ⟨⟨p, mp, ?_⟩, q, mq, ?_⟩
    · refine (sbtw_or_sbtw hp.symm hxy ?_).resolve_right (hp' y)
      rintro rfl
      exact h mp
    · have := (sbtw_or_sbtw hq.symm hxy (by rintro rfl; exact h mq)).resolve_left
        fun hc => hq' y (sbtw_cyclic_left hc)
      exact sbtw_cyclic_left this

/-- Every direction that is not a chord lies in a wedge. -/
theorem exists_isWedge (hx : IsFreePart G x) (hxy : x ≠ y) (h : s(x, y) ∉ b) :
    ∃ u v, IsWedge b x y u v := by
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hb.exists_neighbour hx hxy h
  have c : sbtw x p q := by
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [hL] at *
    grind
  have hfin := hb.finite_neighbours c
  obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
  obtain ⟨u, hu, hu'⟩ := Set.exists_max_image ({w | s(x, w) ∈ b ∧ sbtw p w q ∧ w < y} ∪ {p}) id
    ((hfin.subset fun w hw => ⟨hw.1, hw.2.1⟩).union (Set.finite_singleton p)) ⟨p, Or.inr rfl⟩
  obtain ⟨v, hv, hv'⟩ := Set.exists_min_image ({w | s(x, w) ∈ b ∧ sbtw p w q ∧ y < w} ∪ {q}) id
    ((hfin.subset fun w hw => ⟨hw.1, hw.2.1⟩).union (Set.finite_singleton q)) ⟨q, Or.inr rfl⟩
  clear hfin
  have hpu : p ≤ u := hu' p (Or.inr rfl)
  have hvq : v ≤ q := hv' q (Or.inr rfl)
  have huy : s(x, u) ∈ b ∧ u < y := by
    rcases hu with hu | rfl
    · exact ⟨hu.1, hu.2.2⟩
    · refine ⟨hp, ?_⟩
      have := h0 y
      simp only [hL] at *
      grind
  have hvy : s(x, v) ∈ b ∧ y < v := by
    rcases hv with hv | rfl
    · exact ⟨hv.1, hv.2.2⟩
    · refine ⟨hq, ?_⟩
      have := h0 v
      simp only [hL] at *
      grind
  have h0p := h0 p
  have h0q := h0 q
  refine ⟨u, v, huy.1, hvy.1, ?_, ?_, fun w hw hc => ?_⟩
  · clear hu hv hu' hv'
    simp only [hL] at *
    grind
  · clear hu hv hu' hv'
    simp only [hL] at *
    grind
  · have hwy : w ≠ y := by
      rintro rfl
      exact h hw
    have hcw : u < w ∧ w < v := by
      clear hu hv hu' hv'
      simp only [hL] at *
      grind
    have hcw' : sbtw p w q := by
      clear hu hv hu' hv'
      simp only [hL] at *
      grind
    rcases lt_or_gt_of_ne hwy with hlt | hlt
    · exact (hu' w (Or.inl ⟨hw, hcw', hlt⟩)).not_gt hcw.1
    · exact (hv' w (Or.inl ⟨hw, hcw', hlt⟩)).not_gt hcw.2

end IsFilling

namespace IsWedge

variable [IsFareyAction G C] {b : Set (Sym2 C)} (hb : IsFilling G b) {x y u v : C}
  (h : IsWedge b x y u v)

include hb h

/-- Adding the third side of a wedge does not change the wedge. -/
theorem union : IsWedge (b ∪ translates G u v) x y u v where
  left_mem := Or.inl h.left_mem
  right_mem := Or.inl h.right_mem
  left := h.left
  right := h.right
  not_mem := by
    rintro w (hw | ⟨g, hg⟩) hc
    · exact h.not_mem w hw hc
    · refine h.not_crosses_smul hb g ?_
      rw [← hg]
      have c := h.cyclic
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
      simp only [crosses_iff, hL] at *
      grind

variable (hs : IsSimple G x y)

include hs

/-- Removing the third side of the wedge of a simple direction does not change the wedge. -/
theorem diff : IsWedge (b \ translates G u v) x y u v where
  left_mem := ⟨h.left_mem, h.left_notMem hb hs⟩
  right_mem := ⟨h.right_mem, h.right_notMem hb hs⟩
  left := h.left
  right := h.right
  not_mem w hw := h.not_mem w hw.1

omit hb

/-- A simple direction that a translate of a near side crosses is crossed by the translate of the
third side. -/
theorem crosses_smul (g : G) (hc : Crosses s(g • x, g • u) s(x, y) ∨
    Crosses s(g • x, g • v) s(x, y)) : Crosses s(g • u, g • v) s(x, y) := by
  have h1 := (sbtw_smul_iff g).2 h.left
  have h2 := (sbtw_smul_iff g).2 h.right
  have h3 := hs g
  obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw (g • x)
  have := h0 (g • u)
  have := h0 (g • v)
  have := h0 (g • y)
  have := h0 x
  have := h0 y
  clear h0
  simp only [crosses_iff, hL] at *
  clear hL
  grind (splits := 30)

include hb in
omit h hs in
/-- The number of crossings with a simple direction drops along a path of the gradient. -/
theorem ncard_crosses_lt (hs : IsSimple G x y) (h : IsWedge b x y u v) (huv : s(u, v) ∉ b)
    {p q u' v' : C} (hpq : s(p, q) ∉ b) (hb' : IsFilling G (b ∪ translates G p q))
    (h' : IsWedge (b ∪ translates G p q) x y u' v') (hm : s(u', v') ∈ b ∪ translates G p q)
    (hne : (b ∪ translates G p q) \ translates G u' v' ≠ b) :
    {s ∈ (b ∪ translates G p q) \ translates G u' v' | Crosses s s(x, y)}.ncard <
      {s ∈ b | Crosses s s(x, y)}.ncard := by
  have hdisj : ∀ s ∈ translates G p q, s ∉ b := by
    rintro _ ⟨g, rfl⟩ hg
    refine hpq ?_
    simpa using hb.smul_mem g⁻¹ _ _ hg
  have hm' : s(u', v') ∈ b := by
    refine hm.resolve_right fun hm' => hne ?_
    rw [translates_eq_of_mem hm']
    ext s
    exact ⟨fun hs => hs.1.resolve_right hs.2, fun hs => ⟨Or.inl hs, fun hs' => hdisj s hs' hs⟩⟩
  have hU : ∀ s ∈ translates G u' v', s ∈ b := by
    rintro _ ⟨g, rfl⟩
    exact hb.smul_mem g _ _ hm'
  have hw : ∃ w, (w = u' ∨ w = v') ∧ s(x, w) ∈ translates G p q := by
    by_contra hw
    push Not at hw
    have := h.unique (u' := u') (v' := v') ⟨h'.left_mem.resolve_right (hw _ (Or.inl rfl)),
      h'.right_mem.resolve_right (hw _ (Or.inr rfl)), h'.left, h'.right, fun w hw =>
        h'.not_mem w (Or.inl hw)⟩
    rw [this.1, this.2] at hm'
    exact huv hm'
  obtain ⟨w, hw, hwT⟩ := hw
  have hxw : x ≠ w := by
    rcases hw with rfl | rfl
    exacts [hb'.ne _ _ h'.left_mem, hb'.ne _ _ h'.right_mem]
  have huv' := hb'.ne _ _ hm
  rw [← translates_eq_of_mem hwT] at hdisj ⊢
  have hfin : {s ∈ translates G u' v' | Crosses s s(x, y)}.Finite :=
    (hb.finite_crosses x y).subset fun s hs => ⟨hU s hs.1, hs.2⟩
  have hlt : {s ∈ translates G x w | Crosses s s(x, y)}.ncard <
      {s ∈ translates G u' v' | Crosses s s(x, y)}.ncard := by
    have e : ∀ p q : C, {s ∈ translates G p q | Crosses s s(x, y)} =
        (fun g : G => s(g • p, g • q)) '' {g | Crosses s(g • p, g • q) s(x, y)} := by
      intro p q
      ext s
      constructor
      · rintro ⟨⟨g, rfl⟩, hg⟩
        exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨g, rfl⟩, hg⟩
    rw [e] at hfin
    rw [e, e, Set.ncard_image_of_injective _ fun g k => eq_of_pair_eq hxw,
      Set.ncard_image_of_injective _ fun g k => eq_of_pair_eq huv']
    refine Set.ncard_lt_ncard ⟨fun g hg => ?_, fun hsub => ?_⟩
      (Set.Finite.of_finite_image hfin fun g _ k _ => eq_of_pair_eq huv')
    · refine h'.crosses_smul hs g ?_
      rcases hw with rfl | rfl
      exacts [Or.inl hg, Or.inr hg]
    · have := hsub (a := 1) (by simpa using h'.crosses)
      simp only [Set.mem_ofPred_eq, one_smul] at this
      exact not_crosses_of_mem (a := x) (by simp) (by simp) this
  have h1 : {s ∈ (b ∪ translates G x w) \ translates G u' v' | Crosses s s(x, y)} ⊆
      {s ∈ b \ translates G u' v' | Crosses s s(x, y)} ∪
        {s ∈ translates G x w | Crosses s s(x, y)} := by
    rintro s ⟨⟨hs | hs, hs'⟩, hc⟩
    exacts [Or.inl ⟨⟨hs, hs'⟩, hc⟩, Or.inr ⟨hs, hc⟩]
  have h2 : {s ∈ b | Crosses s s(x, y)} = {s ∈ b \ translates G u' v' | Crosses s s(x, y)} ∪
      {s ∈ translates G u' v' | Crosses s s(x, y)} := by
    ext s
    constructor
    · rintro ⟨hs, hc⟩
      by_cases hs' : s ∈ translates G u' v'
      exacts [Or.inr ⟨hs', hc⟩, Or.inl ⟨⟨hs, hs'⟩, hc⟩]
    · rintro (⟨hs, hc⟩ | ⟨hs, hc⟩)
      exacts [⟨hs.1, hc⟩, ⟨hU s hs, hc⟩]
  have f1 : {s ∈ b \ translates G u' v' | Crosses s s(x, y)}.Finite :=
    (hb.finite_crosses x y).subset fun s hs => ⟨hs.1.1, hs.2⟩
  have f2 : {s ∈ translates G x w | Crosses s s(x, y)}.Finite :=
    (hb'.finite_crosses x y).subset fun s hs => ⟨Or.inr (by
      rw [← translates_eq_of_mem hwT]; exact hs.1), hs.2⟩
  calc _ ≤ _ := Set.ncard_le_ncard h1 (f1.union f2)
    _ ≤ _ := Set.ncard_union_le _ _
    _ < _ := Nat.add_lt_add_left hlt _
    _ = _ := by
      rw [h2, Set.ncard_union_eq _ f1 hfin]
      exact Set.disjoint_left.2 fun s hs hs' => hs.1.2 hs'.1

end IsWedge

end StatementNotions.OpenModuli
