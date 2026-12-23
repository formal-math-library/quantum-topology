/-
Two tangles with one code run through the crossings in one order.
-/
import Canon.Lemmas.Tangle.MarkingPoints

/-!
# The order of the darts along a component

The darts of a code at which a tangle leaves a crossing or starts are counted along each component
from a base dart: from the initial point on an arc, from any crossing on a closed component.  The
dart before a given one is determined by the code.  So two tangles with one code pass through their
darts in the same order.

## Main definitions and results

* `TangleB.RawPD.before`: the dart before a given dart.
* `TangleB.RawPD.IsBase`, `TangleB.RawPD.wayTo`: base darts, and the way from a base dart to another
  dart.
* `TangleB.RawPD.IsMarking.before_spec`: nothing lies between a dart and the dart before it.
* `TangleB.RawPD.IsMarking.comp_eq_comp`: two tangles with one code distribute the darts over their
  components in the same way.
* `TangleB.RawPD.IsMarking.wayTo_lt_wayTo`: they pass through the darts in the same order.
-/

open Set

noncomputable section

namespace TangleB.RawPD

variable {a b k l : ℕ} {P : RawPD a b} {o : P.Orientation} {T T' : TangleB k l}
  {comp comp' : P.Dart → Fin k ⊕ Fin l} {par par' : P.Dart → ℝ} {d e f : P.Dart}

/-- The dart at which the arc starts that arrives opposite to the dart `e`. -/
def before (P : RawPD a b) (e : P.Dart) : P.Dart := P.edge (Sum.map P.opp id e)

/-- A dart from which the darts of its component can be counted: it leaves, and on an arc it is the
initial point. -/
structure IsBase (o : P.Orientation) (comp : P.Dart → Fin k ⊕ Fin l) (d : P.Dart) : Prop where
  /-- The tangle leaves along the dart. -/
  out : o.out d = true
  /-- On an arc the dart is an end point. -/
  inr : ∀ i, comp d = Sum.inl i → ∃ p, d = Sum.inr p

/-- The way from the dart `d` to the dart `e` along their component, within one period. -/
def wayTo (par : P.Dart → ℝ) (d e : P.Dart) : ℝ := Int.fract (par e - par d)

namespace IsMarking

/-- An end point at which an arc starts. -/
theorem par_inr_eq_zero (hm : P.IsMarking o T comp par) {p : Fin a ⊕ Fin b}
    (h : o.out (Sum.inr p) = true) : (∃ i, comp (Sum.inr p) = Sum.inl i) ∧ par (Sum.inr p) = 0 := by
  obtain ⟨e, hc, hp, ho, -⟩ := hm.exists_endPoint p
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [hp, show e.2 = false by simpa [h] using ho.symm]
  rfl

/-- A dart at which the tangle leaves is not the final point of an arc. -/
theorem par_lt_one (hm : P.IsMarking o T comp par) (he : o.out e = true) {i : Fin k}
    (hc : comp e = Sum.inl i) : par e < 1 := by
  obtain ⟨δ, hδ, -, -, h, -⟩ := hm.exists_edge he
  linarith [h i hc]

/-- Leaving darts of one component are equal when their parameters differ by an integer. -/
theorem eq_of_sub_eq (hm : P.IsMarking o T comp par) (he : o.out e = true) (hf : o.out f = true)
    (hc : comp e = comp f) {n : ℤ} (hn : par e - par f = n) : e = f := by
  refine hm.eq_of_markPoint_eq ?_ (he.trans hf.symm)
  have hs : SameParam (comp f) (par e) (par f) := by
    rcases hx : comp f with i | j
    · have h1 := hm.par_lt_one he (hc.trans hx)
      have h2 := hm.par_lt_one hf hx
      have h3 : (n : ℝ) < 1 := by linarith [(hm.2.1 f).1]
      have h4 : (-1 : ℝ) < n := by linarith [(hm.2.1 e).1]
      have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast abs_lt.2 ⟨h4, h3⟩)
      rw [h5, Int.cast_zero] at hn
      exact sub_eq_zero.1 hn
    · exact ⟨n, hn⟩
  show T.curve (comp e) (par e) = T.curve (comp f) (par f)
  rw [hc]
  exact T.curve_eq_of_sameParam hs

/-- The way from a base dart tells the leaving darts apart. -/
theorem eq_of_wayTo_eq (hm : P.IsMarking o T comp par) (he : o.out e = true) (hf : o.out f = true)
    (hc : comp e = comp f) (h : wayTo par d e = wayTo par d f) : e = f := by
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h
  exact hm.eq_of_sub_eq he hf hc (n := n) (by linarith)

/-- Leaving a crossing, the dart before lies on the same component. -/
theorem comp_before (hm : P.IsMarking o T comp par) {x : P.Crossing × ZMod 4}
    (hx : o.out (Sum.inl x) = true) :
    o.out (P.before (Sum.inl x)) = true ∧ comp (P.before (Sum.inl x)) = comp (Sum.inl x) := by
  have ho : o.out (P.before (Sum.inl x)) = true := by
    show o.out (P.edge (Sum.inl (P.opp x))) = true
    rw [o.out_edge, o.out_opp, hx]
    rfl
  obtain ⟨δ, -, hc, -⟩ := hm.exists_edge ho
  refine ⟨ho, ?_⟩
  rw [← hc, before, P.edge_edge]
  exact (hm.1 x).1

/-- A leaving dart on the component of a base dart, other than the base dart, is at a crossing. -/
theorem exists_inl (hm : P.IsMarking o T comp par) (hd : IsBase o comp d) (he : o.out e = true)
    (hc : comp e = comp d) (hne : e ≠ d) : ∃ x, e = Sum.inl x := by
  rcases e with x | p
  · exact ⟨x, rfl⟩
  · obtain ⟨⟨i, hi⟩, h0⟩ := hm.par_inr_eq_zero he
    obtain ⟨q, rfl⟩ := hd.inr i (hc.symm.trans hi)
    exact absurd (hm.eq_of_sub_eq he hd.out hc (n := 0)
      (by rw [h0, (hm.par_inr_eq_zero hd.out).2]; simp)) hne

/-- **Nothing lies between a dart and the dart before it.** -/
theorem before_spec (hm : P.IsMarking o T comp par) (hd : IsBase o comp d) (he : o.out e = true)
    (hc : comp e = comp d) (hne : e ≠ d) :
    wayTo par d (P.before e) < wayTo par d e ∧ ∀ f, o.out f = true → comp f = comp d →
      wayTo par d f < wayTo par d e → wayTo par d f ≤ wayTo par d (P.before e) := by
  obtain ⟨x, rfl⟩ := hm.exists_inl hd he hc hne
  obtain ⟨ho, hcb⟩ := hm.comp_before he
  set g := P.before (Sum.inl x) with hg
  have hgc : comp g = comp d := hcb.trans hc
  have hge : P.edge g = Sum.inl (P.opp x) := P.edge_edge _
  obtain ⟨δ, hδ, -, hs, hfree⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.2.1 g ho
  rw [hge, (hm.1 x).2, hgc] at hs
  rw [hgc] at hfree
  -- the leaving darts are not met in between
  have hmeet : ∀ f, o.out f = true → comp f = comp d → ∀ θ ∈ Ioo 0 δ, ∀ n : ℤ,
      par f ≠ par g + θ + n := by
    intro f hf hcf θ hθ n hn
    have hsf : SameParam (comp d) (par f) (par g + θ) := by
      rcases hx : comp d with i | j
      · rw [hx] at hs
        have h1 : par (Sum.inl x) = par g + δ := hs
        have h2 := hm.par_lt_one he (hc.trans hx)
        have h3 : (n : ℝ) < 1 := by
          linarith [(hm.2.1 g).1, hθ.1, hm.par_lt_one hf (hcf.trans hx)]
        have h4 : (-1 : ℝ) < n := by linarith [(hm.2.1 f).1, hθ.2]
        have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast abs_lt.2 ⟨h4, h3⟩)
        rw [h5, Int.cast_zero, add_zero] at hn
        exact hn
      · exact ⟨n, by linarith⟩
    rcases f with y | p
    · refine hfree θ hθ ?_
      rw [← T.curve_eq_of_sameParam hsf, ← hcf]
      exact hm.proj_markPoint_mem_crossings y
    · obtain ⟨⟨i, hi⟩, h0⟩ := hm.par_inr_eq_zero hf
      rw [← hcf, hi] at hsf
      have h1 : par (Sum.inr p) = par g + θ := hsf
      linarith [(hm.2.1 g).1, hθ.1]
  -- the parameters
  obtain ⟨n, hn⟩ : ∃ n : ℤ, par (Sum.inl x) = par g + δ + n := by
    generalize comp d = y at hs
    rcases y with i | j
    · exact ⟨0, by rw [show par (Sum.inl x) = par g + δ from hs]; simp⟩
    · obtain ⟨n, hn⟩ := hs
      exact ⟨n, by linarith⟩
  have h0 := Int.fract_nonneg (par g - par d)
  have h1 := Int.fract_lt_one (par g - par d)
  have hg' := Int.fract_add_floor (par g - par d)
  have hlt : Int.fract (par g - par d) + δ < 1 := by
    by_contra hge1
    rcases (not_lt.1 hge1).eq_or_lt with h | h
    · refine hne (hm.eq_of_sub_eq he hd.out hc (n := n + ⌊par g - par d⌋ + 1) ?_)
      push_cast
      linarith
    · refine hmeet d hd.out rfl (1 - Int.fract (par g - par d)) ⟨by linarith, by linarith⟩
        (-⌊par g - par d⌋ - 1) ?_
      push_cast
      linarith
  have hway : wayTo par d (Sum.inl x) = wayTo par d g + δ := by
    refine Int.fract_eq_iff.2 ⟨add_nonneg h0 hδ.le, hlt, n + ⌊par g - par d⌋, ?_⟩
    simp only [wayTo]
    push_cast
    linarith
  refine ⟨by linarith, fun f hf hcf hlt' => not_lt.1 fun hgt => ?_⟩
  have hf' := Int.fract_add_floor (par f - par d)
  refine hmeet f hf hcf (wayTo par d f - wayTo par d g) ⟨by linarith, by linarith⟩
    (⌊par f - par d⌋ - ⌊par g - par d⌋) ?_
  simp only [wayTo]
  push_cast
  linarith

/-- Induction over the leaving darts of a component, from the base dart on. -/
theorem induction_on (hm : P.IsMarking o T comp par) (hd : IsBase o comp d) {A : P.Dart → Prop}
    (h0 : A d) (h : ∀ x, o.out (Sum.inl x) = true → comp (Sum.inl x) = comp d → Sum.inl x ≠ d →
      A (P.before (Sum.inl x)) → A (Sum.inl x)) (he : o.out e = true) (hc : comp e = comp d) :
        A e := by
  have hwf : WellFounded fun x y : P.Dart => wayTo par d x < wayTo par d y :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ => lt_trans⟩ ⟨fun _ => lt_irrefl _⟩
  induction e using hwf.induction with
  | _ e ih =>
    by_cases hne : e = d
    · exact hne ▸ h0
    · obtain ⟨x, rfl⟩ := hm.exists_inl hd he hc hne
      obtain ⟨ho, hcb⟩ := hm.comp_before he
      exact h x he hc hne (ih _ (hm.before_spec hd he hc hne).1 ho (hcb.trans hc))

/-- The leaving darts of a component of one tangle are on one component of every other tangle with
the same code. -/
theorem comp_eq_comp (hm : P.IsMarking o T comp par) (hm' : P.IsMarking o T' comp' par')
    (hd : IsBase o comp d) (he : o.out e = true) (hc : comp e = comp d) : comp' e = comp' d :=
  hm.induction_on hd (A := fun e => comp' e = comp' d) rfl
    (fun _ hx _ _ h => (hm'.comp_before hx).2.symm.trans h) he hc

/-- Every end point of the tangle is an end point of the code. -/
theorem exists_inr (hm : P.IsMarking o T comp par) (e : Fin k × Bool) :
    ∃ p, markPoint T comp par (Sum.inr p) = T.endPoint e ∧ comp (Sum.inr p) = Sum.inl e.1 ∧
      o.out (Sum.inr p) = !e.2 := by
  obtain ⟨p, hp⟩ : ∃ p, markPoint T comp par (Sum.inr p) = T.endPoint e := by
    rcases (T.endPoint_mem_endLines e).2.2.2 with hz | hz
    · obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.1 e hz
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 e hz
      exact ⟨Sum.inr i, hi⟩
  obtain ⟨e', hc, -, ho, he, -⟩ := hm.exists_endPoint p
  obtain rfl := T.endPoint_injective (hp.symm.trans he)
  exact ⟨p, hp, hc, ho⟩

/-- Every arc starts at a base dart. -/
theorem exists_isBase (hm : P.IsMarking o T comp par) (i : Fin k) :
    ∃ p, IsBase o comp (Sum.inr p) ∧ comp (Sum.inr p) = Sum.inl i := by
  obtain ⟨p, -, hc, ho⟩ := hm.exists_inr (i, false)
  exact ⟨p, ⟨ho, fun _ _ => ⟨p, rfl⟩⟩, hc⟩

/-- A base dart for one tangle is a base dart for every other tangle with the same code. -/
theorem isBase (hm : P.IsMarking o T comp par) (hm' : P.IsMarking o T' comp' par')
    (hd : IsBase o comp d) : IsBase o comp' d := by
  refine ⟨hd.out, fun i hi => ?_⟩
  obtain ⟨p, hp, hpi⟩ := hm'.exists_isBase i
  obtain ⟨⟨j, hj⟩, -⟩ := hm.par_inr_eq_zero hp.out
  exact hd.inr j ((hm'.comp_eq_comp hm hp hd.out (hi.trans hpi.symm)).trans hj)

/-- **Two tangles with one code pass through the darts in the same order.** -/
theorem wayTo_lt_wayTo (hm : P.IsMarking o T comp par) (hm' : P.IsMarking o T' comp' par')
    (hd : IsBase o comp d) (he : o.out e = true) (hc : comp e = comp d) (hf : o.out f = true)
    (hcf : comp f = comp d) (h : wayTo par d f < wayTo par d e) :
    wayTo par' d f < wayTo par' d e := by
  refine hm.induction_on hd (A := fun e => wayTo par d f < wayTo par d e →
    wayTo par' d f < wayTo par' d e) (fun h => ?_) (fun x hx hcx hne ih h => ?_) he hc h
  · rw [wayTo, wayTo, sub_self, Int.fract_zero] at h
    exact absurd h (not_lt.2 (Int.fract_nonneg _))
  · obtain ⟨ho, hcb⟩ := hm.comp_before hx
    have h' := (hm'.before_spec (hm.isBase hm' hd) hx (hm.comp_eq_comp hm' hd hx hcx) hne).1
    rcases ((hm.before_spec hd hx hcx hne).2 f hf hcf h).eq_or_lt with heq | hlt
    · rwa [hm.eq_of_wayTo_eq hf ho (hcf.trans (hcb.trans hcx).symm) heq]
    · exact (ih hlt).trans h'

end IsMarking

end TangleB.RawPD
