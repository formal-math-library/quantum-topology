/-
The closed-up code of a tangle diagram is a diagram of the cup closure of the tangle.
-/
import Canon.Lemmas.Tangle.CupClosureDiagram
import Canon.Lemmas.Tangle.ClosureCodeCups
import Canon.Lemmas.Tangle.LinkDiagram
import Canon.Lemmas.Diagram.Raw.Marking
import Canon.Diagram.Presents

/-!
# The code of a cup closure

Let `(P, o)` be the code of the plane diagram of a tangle `T` all of whose end points lie on the
bottom face, collared there (`TangleB.IsBottomCollared`) and sorted (`TangleB.IsSorted`): every arc
joins the places `2 j + 1` and `2 j + 2` for some `j`.  A cup closure `L` of `T`
(`TangleB.IsCupClosure`) closes every arc up below the box.  This file shows that the closed-up
code `P.closeCups`, as a link diagram code, is a diagram of `L`.

The plane diagram is the vertical projection of `L` (`TangleB.IsCupClosure.planeDiagram`).  The
darts at the crossings keep their points.  Where the tangle runs from a crossing to the end of an
arc, the closure passes below the box to the start of the same arc and on to its first crossing,
as the closed-up code does; an arc without crossings becomes a component without crossings.

## Main results

* `TangleB.RawPD.IsMarking.bottom_fst`: the bottom end point `p` of the code sits at the place
  `p + 1`.
* `TangleB.RawPD.IsMarking.cupPair_cases`: the bottom end points `2 j` and `2 j + 1` are the two end
  points of one arc of the tangle.
* `TangleB.RawPD.IsMarking.closeCups`: a marking of the code on the tangle gives a marking of the
  closed-up code on the plane diagram of a cup closure.
* `TangleB.RawPD.Presents.isDiagramOf_closeCups`: the closed-up code is a diagram of the cup
  closure.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {N l : ℕ}

/-- A strictly increasing sequence of `n` natural numbers below `n` is `0, 1, …, n - 1`. -/
theorem apply_eq_of_strictMono_of_lt {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (hlt : ∀ p, f p < n) (p : Fin n) : f p = p := by
  have hlow : ∀ (k : ℕ) (hk : k < n), k ≤ f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ := hf (by simp [Fin.lt_def])
      omega
  have hup : ∀ (m k : ℕ) (hk : k < n), k + m + 1 = n → f ⟨k, hk⟩ ≤ k := by
    intro m
    induction m with
    | zero =>
      intro k hk hkn
      have := hlt ⟨k, hk⟩
      omega
    | succ m ih =>
      intro k hk hkn
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 : f ⟨k, hk⟩ < f ⟨k + 1, by omega⟩ := hf (by simp [Fin.lt_def])
      omega
  have h1 := hlow p p.isLt
  have h2 := hup (n - p - 1) p p.isLt (by have := p.isLt; omega)
  exact le_antisymm h2 h1

section Marking

variable {a b k m : ℕ} {T : TangleB k m} {P : RawPD a b} {o : P.Orientation}
  {comp : P.Dart → Fin k ⊕ Fin m} {par : P.Dart → ℝ}

/-- The point of a dart at a crossing of a code lies over a crossing of the diagram of the
tangle. -/
theorem RawPD.IsMarking.proj_curve_mem_crossings (hM : P.IsMarking o T comp par)
    (d : P.Crossing × ZMod 4) :
    proj (T.curve (comp (Sum.inl d)) (par (Sum.inl d))) ∈ T.crossings := by
  obtain ⟨hopp, -, hdouble, -, -, hbij, -⟩ := hM
  obtain ⟨c, i⟩ := d
  have h0 : proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) ∈ T.crossings :=
    hbij.mapsTo (mem_univ c)
  have h1 : proj (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))) ∈ T.crossings := by
    rw [← (hdouble c).2]
    exact h0
  have e2 : P.opp (c, 0) = (c, 2) :=
    Prod.ext rfl (show (0 : ZMod 4) + 2 = 2 by decide)
  have e3 : P.opp (c, 1) = (c, 3) :=
    Prod.ext rfl (show (1 : ZMod 4) + 2 = 3 by decide)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · rw [← e2, (hopp (c, 0)).1, (hopp (c, 0)).2]
    exact h0
  · rw [← e3, (hopp (c, 1)).1, (hopp (c, 1)).2]
    exact h1

/-- Two bottom end points of a code that sit at the same point of the tangle are equal. -/
theorem RawPD.IsMarking.bottom_eq (hM : P.IsMarking o T comp par) {p p' : Fin a}
    (hc : comp (Sum.inr (Sum.inl p)) = comp (Sum.inr (Sum.inl p')))
    (hp : par (Sum.inr (Sum.inl p)) = par (Sum.inr (Sum.inl p'))) : p = p' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := hM
  apply hmono.injective
  show (T.curve (comp (Sum.inr (Sum.inl p))) (par (Sum.inr (Sum.inl p)))).1 =
    (T.curve (comp (Sum.inr (Sum.inl p'))) (par (Sum.inr (Sum.inl p')))).1
  rw [hc, hp]

end Marking

section Cups

variable {T : TangleB N l} {P : RawPD (2 * N) 0} {o : P.Orientation}
  {comp : P.Dart → Fin N ⊕ Fin l} {par : P.Dart → ℝ} {η ζ : ℝ}

/-- The bottom end point `p` of a code of a tangle collared at the bottom face sits at the place
`p + 1`. -/
theorem RawPD.IsMarking.bottom_fst (hM : P.IsMarking o T comp par) (hT : T.IsBottomCollared η ζ)
    (p : Fin (2 * N)) :
    (T.curve (comp (Sum.inr (Sum.inl p))) (par (Sum.inr (Sum.inl p)))).1 = (p : ℝ) + 1 := by
  obtain ⟨-, -, -, -, -, -, hbot, hmono, -⟩ := hM
  have hex : ∀ p : Fin (2 * N), ∃ f : ℕ, f < 2 * N ∧
      (T.curve (comp (Sum.inr (Sum.inl p))) (par (Sum.inr (Sum.inl p)))).1 = (f : ℝ) + 1 := by
    intro p
    obtain ⟨e, hc, hp, -, -⟩ := hbot p
    obtain ⟨p0, q0, hp0, hq0, h0, h1⟩ := hT.2.2.2.2.1 e.1
    rw [hc, hp]
    rcases Bool.eq_false_or_eq_true e.2 with hb | hb
    · exact ⟨q0, hq0, by rw [hb]; show (T.arc e.1 1).1 = _; rw [h1]⟩
    · exact ⟨p0, hp0, by rw [hb]; show (T.arc e.1 0).1 = _; rw [h0]⟩
  choose f hf hx using hex
  have hfm : StrictMono f := by
    intro p p' hpp
    have := hmono hpp
    simp only [hx] at this
    exact_mod_cast (by linarith : (f p : ℝ) < f p')
  rw [hx, apply_eq_of_strictMono_of_lt hfm hf p]

/-- The two bottom end points `2 j` and `2 j + 1` of a code of a sorted tangle collared at the
bottom face are the two end points of one arc: one of them, told by `b`, is its final point and
the other one its initial point. -/
theorem RawPD.IsMarking.exists_arc_of_cupPair (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hs : T.IsSorted) (j : Fin N) :
    ∃ (i : Fin N) (b : Bool), comp (RawPD.cupPair P.numCrossings j).1 = Sum.inl i ∧
      par (RawPD.cupPair P.numCrossings j).1 = (if b then 1 else 0) ∧
      o.out (RawPD.cupPair P.numCrossings j).1 = !b ∧
      comp (RawPD.cupPair P.numCrossings j).2 = Sum.inl i ∧
      par (RawPD.cupPair P.numCrossings j).2 = (if b then 0 else 1) ∧
      o.out (RawPD.cupPair P.numCrossings j).2 = b := by
  have hj := j.isLt
  have hx1 := hM.bottom_fst hT ⟨2 * (j : ℕ), by omega⟩
  have hx2 := hM.bottom_fst hT ⟨2 * (j : ℕ) + 1, by omega⟩
  obtain ⟨-, -, -, -, -, -, hbot, -⟩ := hM
  obtain ⟨e1, hc1, hp1, ho1, -⟩ := hbot ⟨2 * (j : ℕ), by omega⟩
  obtain ⟨e2, hc2, hp2, ho2, -⟩ := hbot ⟨2 * (j : ℕ) + 1, by omega⟩
  rw [hc1, hp1] at hx1
  rw [hc2, hp2] at hx2
  have hx1' : (T.arc e1.1 (if e1.2 then 1 else 0)).1 = 2 * (j : ℝ) + 1 := by
    rw [show (T.arc e1.1 (if e1.2 then 1 else 0)).1 = _ from hx1]
    push_cast
    ring
  have hx2' : (T.arc e2.1 (if e2.2 then 1 else 0)).1 = 2 * (j : ℝ) + 2 := by
    rw [show (T.arc e2.1 (if e2.2 then 1 else 0)).1 = _ from hx2]
    push_cast
    ring
  -- the other end of the arc of the first end point is at the place `2 j + 2`
  have hother : (T.arc e1.1 (if e1.2 then 0 else 1)).1 = 2 * (j : ℝ) + 2 := by
    obtain ⟨j', hj' | hj'⟩ := hs e1.1
    · rcases Bool.eq_false_or_eq_true e1.2 with hb | hb
      · rw [hb] at hx1' ⊢
        simp only [if_true] at hx1' ⊢
        exfalso
        have : (2 * j' + 2 : ℝ) = 2 * j + 1 := hj'.2.symm.trans hx1'
        have : 2 * j' + 2 = 2 * (j : ℕ) + 1 := by exact_mod_cast this
        omega
      · rw [hb] at hx1' ⊢
        simp only [Bool.false_eq_true, if_false] at hx1' ⊢
        have : (2 * j' + 1 : ℝ) = 2 * j + 1 := hj'.1.symm.trans hx1'
        rw [hj'.2]
        linarith
    · rcases Bool.eq_false_or_eq_true e1.2 with hb | hb
      · rw [hb] at hx1' ⊢
        simp only [if_true] at hx1' ⊢
        have : (2 * j' + 1 : ℝ) = 2 * j + 1 := hj'.2.symm.trans hx1'
        rw [hj'.1]
        linarith
      · rw [hb] at hx1' ⊢
        simp only [Bool.false_eq_true, if_false] at hx1' ⊢
        exfalso
        have : (2 * j' + 2 : ℝ) = 2 * j + 1 := hj'.1.symm.trans hx1'
        have : 2 * j' + 2 = 2 * (j : ℕ) + 1 := by exact_mod_cast this
        omega
  -- hence it is the second end point
  have hbottom : ∀ (i : Fin N) (c : Bool), (T.arc i (if c then 1 else 0)).2 = (0, 0) := by
    intro i c
    rcases Bool.eq_false_or_eq_true c with hc | hc
    · rw [hc]
      exact Prod.ext (hT.arc_one i).1 (hT.arc_one i).2
    · rw [hc]
      exact Prod.ext (hT.arc_zero i).1 (hT.arc_zero i).2
  have hmem : ∀ c : Bool, (if c then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro c
    rcases Bool.eq_false_or_eq_true c with hc | hc <;> rw [hc] <;> simp
  have hflip : (if e1.2 then (0 : ℝ) else 1) = if !e1.2 then 1 else 0 := by
    rcases Bool.eq_false_or_eq_true e1.2 with hb | hb <;> rw [hb] <;> simp
  rw [hflip] at hother
  have hpt : T.arc e1.1 (if !e1.2 then 1 else 0) = T.arc e2.1 (if e2.2 then 1 else 0) :=
    Prod.ext (hother.trans hx2'.symm) ((hbottom _ _).trans (hbottom _ _).symm)
  obtain ⟨hi, hb⟩ := T.arc_injective _ _ _ (hmem _) _ (hmem _) hpt
  have hb' : e2.2 = !e1.2 := by
    rcases Bool.eq_false_or_eq_true e1.2 with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true e2.2 with h2 | h2 <;> rw [h1, h2] at hb <;> simp at hb <;>
      simp [h1, h2]
  refine ⟨e1.1, e1.2, hc1, hp1, ho1, ?_, ?_, ?_⟩
  · rw [show (RawPD.cupPair P.numCrossings j).2 = Sum.inr (Sum.inl ⟨2 * (j : ℕ) + 1, by omega⟩)
      from rfl, hc2, hi]
  · rw [show (RawPD.cupPair P.numCrossings j).2 = Sum.inr (Sum.inl ⟨2 * (j : ℕ) + 1, by omega⟩)
      from rfl, hp2, hb']
    rcases Bool.eq_false_or_eq_true e1.2 with h1 | h1 <;> rw [h1] <;> simp
  · rw [show (RawPD.cupPair P.numCrossings j).2 = Sum.inr (Sum.inl ⟨2 * (j : ℕ) + 1, by omega⟩)
      from rfl, ho2, hb', Bool.not_not]

/-- The arc of a code that starts at the bottom end point `q`, the initial point of the arc `i`
of the tangle: it ends at the bottom end point `e` that is the final point of this arc, and the
arc of the tangle passes through no crossing; or it ends at an end at a crossing, the first
crossing on the arc of the tangle. -/
theorem RawPD.IsMarking.edge_bottom_start (hM : P.IsMarking o T comp par) {q e : Fin (2 * N)}
    {i : Fin N} (hq : comp (Sum.inr (Sum.inl q)) = Sum.inl i)
    (hq0 : par (Sum.inr (Sum.inl q)) = 0) (hqo : o.out (Sum.inr (Sum.inl q)) = true)
    (he : comp (Sum.inr (Sum.inl e)) = Sum.inl i) (he1 : par (Sum.inr (Sum.inl e)) = 1) :
    (P.edge (Sum.inr (Sum.inl q)) = Sum.inr (Sum.inl e) ∧
        ∀ θ ∈ Ioo (0 : ℝ) 1, proj (T.arc i θ) ∉ T.crossings) ∨
      ∃ d : P.Crossing × ZMod 4, P.edge (Sum.inr (Sum.inl q)) = Sum.inl d ∧
        comp (Sum.inl d) = Sum.inl i ∧ 0 < par (Sum.inl d) ∧
        ∀ θ ∈ Ioo (0 : ℝ) (par (Sum.inl d)), proj (T.arc i θ) ∉ T.crossings := by
  have hM' := hM
  obtain ⟨-, -, -, -, -, -, hbot, -, -, -, -, -, hnext, -⟩ := hM
  obtain ⟨δ, hδ, hc, hsame, hno⟩ := hnext _ hqo
  rw [hq] at hc hsame hno
  rw [hq0, zero_add] at hsame
  have hsame' : par (P.edge (Sum.inr (Sum.inl q))) = δ := hsame
  have hno' : ∀ θ ∈ Ioo (0 : ℝ) δ, proj (T.arc i θ) ∉ T.crossings := by
    intro θ hθ
    have := hno θ hθ
    rw [hq0, zero_add] at this
    exact this
  rcases hedge : P.edge (Sum.inr (Sum.inl q)) with d | p'' | f
  · rw [hedge] at hc hsame'
    exact Or.inr ⟨d, rfl, hc, hsame' ▸ hδ, hsame' ▸ hno'⟩
  · rw [hedge] at hc hsame'
    obtain ⟨e', hc', hp', -, -⟩ := hbot p''
    have hb : e'.2 = true := by
      by_contra hb
      rw [Bool.not_eq_true] at hb
      rw [hp', hb] at hsame'
      simp only [Bool.false_eq_true, if_false] at hsame'
      exact hδ.ne hsame'
    have hp1 : par (Sum.inr (Sum.inl p'')) = 1 := by rw [hp', hb]; rfl
    have hpe : p'' = e := hM'.bottom_eq (hc.trans he.symm) (hp1.trans he1.symm)
    have hδ1 : δ = 1 := hsame'.symm.trans hp1
    exact Or.inl ⟨by rw [hpe], hδ1 ▸ hno'⟩
  · exact f.elim0

/-- The arc of a code that ends at the bottom end point `e`, the final point of an arc of the
tangle, starts at the bottom end point that is the initial point of this arc or at an end at a
crossing. -/
theorem RawPD.IsMarking.edge_bottom_end (hM : P.IsMarking o T comp par) {q e : Fin (2 * N)}
    {i : Fin N} (hq : comp (Sum.inr (Sum.inl q)) = Sum.inl i)
    (hq0 : par (Sum.inr (Sum.inl q)) = 0) (he : comp (Sum.inr (Sum.inl e)) = Sum.inl i)
    (heo : o.out (Sum.inr (Sum.inl e)) = false) :
    P.edge (Sum.inr (Sum.inl e)) = Sum.inr (Sum.inl q) ∨
      ∃ y : P.Crossing × ZMod 4, P.edge (Sum.inr (Sum.inl e)) = Sum.inl y := by
  have hM' := hM
  obtain ⟨-, -, -, -, -, -, hbot, -, -, -, -, -, hnext, -⟩ := hM
  have hout : o.out (P.edge (Sum.inr (Sum.inl e))) = true := by
    rw [o.out_edge, heo]
    rfl
  obtain ⟨δ, -, hc, -, -⟩ := hnext _ hout
  rw [P.edge_edge, he] at hc
  rcases hedge : P.edge (Sum.inr (Sum.inl e)) with y | p'' | f
  · exact Or.inr ⟨y, rfl⟩
  · rw [hedge] at hc hout
    obtain ⟨e', hc', hp', ho', -⟩ := hbot p''
    have hb : e'.2 = false := by
      rw [ho'] at hout
      simpa using hout
    have hp0 : par (Sum.inr (Sum.inl p'')) = 0 := by rw [hp', hb]; rfl
    have hpq : p'' = q := hM'.bottom_eq (hc.symm.trans hq.symm) (hp0.trans hq0.symm)
    exact Or.inl (by rw [hpq])
  · exact f.elim0

/-- The two bottom end points `2 j` and `2 j + 1` of a code of a sorted tangle collared at the
bottom face are the end points of one arc `i` of the tangle.  Either an arc of the code joins
them, and the arc of the tangle passes through no crossing; or the arcs of the code that start
at them end at ends at crossings, and the arc of the tangle passes through a crossing. -/
theorem RawPD.IsMarking.cupPair_cases (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hs : T.IsSorted) (j : Fin N) :
    ∃ i : Fin N, comp (RawPD.cupPair P.numCrossings j).1 = Sum.inl i ∧
      comp (RawPD.cupPair P.numCrossings j).2 = Sum.inl i ∧
      ((P.edge (RawPD.cupPair P.numCrossings j).1 = (RawPD.cupPair P.numCrossings j).2 ∧
          ∀ θ ∈ Ioo (0 : ℝ) 1, proj (T.arc i θ) ∉ T.crossings) ∨
        ((∃ x : P.Crossing × ZMod 4, P.edge (RawPD.cupPair P.numCrossings j).1 = Sum.inl x) ∧
          (∃ y : P.Crossing × ZMod 4, P.edge (RawPD.cupPair P.numCrossings j).2 = Sum.inl y) ∧
          ∃ t ∈ Icc (0 : ℝ) 1, proj (T.arc i t) ∈ T.crossings)) := by
  obtain ⟨i, b, hc1, hp1, ho1, hc2, hp2, ho2⟩ := hM.exists_arc_of_cupPair hT hs j
  refine ⟨i, hc1, hc2, ?_⟩
  have hcross : ∀ d : P.Crossing × ZMod 4, comp (Sum.inl d) = Sum.inl i →
      ∃ t ∈ Icc (0 : ℝ) 1, proj (T.arc i t) ∈ T.crossings := by
    intro d hd
    have := hM.proj_curve_mem_crossings d
    rw [hd] at this
    exact ⟨_, hM.2.1 (Sum.inl d), this⟩
  rcases Bool.eq_false_or_eq_true b with hb | hb
  · -- the first end point is the final point of the arc
    rw [hb] at hp1 ho1 hp2 ho2
    simp only [if_true, Bool.not_true] at hp1 ho1 hp2
    rcases hM.edge_bottom_start hc2 hp2 ho2 hc1 hp1 with ⟨h1, h2⟩ | ⟨d, h1, h2, -, -⟩
    · refine Or.inl ⟨?_, h2⟩
      have := P.edge_edge (RawPD.cupPair P.numCrossings j).2
      rw [show P.edge (RawPD.cupPair P.numCrossings j).2 = (RawPD.cupPair P.numCrossings j).1
        from h1]
        at this
      exact this
    · rcases hM.edge_bottom_end hc2 hp2 hc1 ho1 with h3 | ⟨y, h3⟩
      · exfalso
        have := P.edge_edge (RawPD.cupPair P.numCrossings j).1
        rw [show P.edge (RawPD.cupPair P.numCrossings j).1 = (RawPD.cupPair P.numCrossings j).2
          from h3, show P.edge (RawPD.cupPair P.numCrossings j).2 = Sum.inl d from h1] at this
        cases this
      · exact Or.inr ⟨⟨y, h3⟩, ⟨d, h1⟩, hcross d h2⟩
  · -- the first end point is the initial point of the arc
    rw [hb] at hp1 ho1 hp2 ho2
    simp only [Bool.false_eq_true, if_false, Bool.not_false] at hp1 ho1 hp2
    rcases hM.edge_bottom_start hc1 hp1 ho1 hc2 hp2 with ⟨h1, h2⟩ | ⟨d, h1, h2, -, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · rcases hM.edge_bottom_end hc1 hp1 hc2 ho2 with h3 | ⟨y, h3⟩
      · exfalso
        have := P.edge_edge (RawPD.cupPair P.numCrossings j).2
        rw [show P.edge (RawPD.cupPair P.numCrossings j).2 = (RawPD.cupPair P.numCrossings j).1
          from h3, show P.edge (RawPD.cupPair P.numCrossings j).1 = Sum.inl d from h1] at this
        cases this
      · exact Or.inr ⟨⟨d, h1⟩, ⟨y, h3⟩, hcross d h2⟩

/-- An arc of a code of a sorted tangle collared at the bottom face that runs from an end at a
crossing to the bottom end point `p`, the final point of the arc `i` of the tangle: in the
closed-up code it goes on to the first crossing on the arc `i`. -/
theorem RawPD.IsMarking.closeCups_edge_of_edge_bottom (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hs : T.IsSorted) {d : P.Crossing × ZMod 4}
    {p : Fin (2 * N)} {i : Fin N} (hd : P.edge (Sum.inl d) = Sum.inr (Sum.inl p))
    (hp : comp (Sum.inr (Sum.inl p)) = Sum.inl i) (hp1 : par (Sum.inr (Sum.inl p)) = 1) :
    ∃ d' : P.Crossing × ZMod 4, (P.closeCups.edge (Sum.inl d) : P.closeCups.Dart) = Sum.inl d' ∧
      comp (Sum.inl d') = Sum.inl i ∧ 0 < par (Sum.inl d') ∧
      ∀ θ ∈ Ioo (0 : ℝ) (par (Sum.inl d')), proj (T.arc i θ) ∉ T.crossings := by
  have hpN := p.isLt
  obtain ⟨i0, b, hc1, hq1, ho1, hc2, hq2, ho2⟩ :=
    hM.exists_arc_of_cupPair hT hs ⟨(p : ℕ) / 2, by omega⟩
  have hd' : P.edge (Sum.inr (Sum.inl p)) = Sum.inl d := by rw [← hd, P.edge_edge]
  rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with hpar | hpar
  · -- `p` is the first end point of its pair
    have e1 : (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).1 =
        Sum.inr (Sum.inl p) :=
      congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by show 2 * ((p : ℕ) / 2) = p; omega)))
    rw [e1] at hc1 hq1 ho1
    have hi : i0 = i := Sum.inl_injective (hc1.symm.trans hp)
    subst hi
    have hb : b = true := by
      by_contra hb
      rw [Bool.not_eq_true] at hb
      rw [hq1, hb] at hp1
      simp at hp1
    rw [hb] at hq2 ho2
    simp only [if_true] at hq2
    rcases hM.edge_bottom_start hc2 hq2 ho2 hp hp1 with ⟨h1, -⟩ | ⟨d', h1, h2, h3, h4⟩
    · exfalso
      have := P.edge_edge (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).2
      rw [show P.edge (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).2 =
        Sum.inr (Sum.inl p) from h1, hd'] at this
      cases this
    · exact ⟨d', (RawPD.closeCups_edge_of_cup P ⟨(p : ℕ) / 2, by omega⟩ (e1 ▸ hd) h1).1, h2, h3, h4⟩
  · -- `p` is the second end point of its pair
    have e2 : (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).2 =
        Sum.inr (Sum.inl p) :=
      congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by show 2 * ((p : ℕ) / 2) + 1 = p; omega)))
    rw [e2] at hc2 hq2 ho2
    have hi : i0 = i := Sum.inl_injective (hc2.symm.trans hp)
    subst hi
    have hb : b = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      rw [hq2, hb] at hp1
      simp at hp1
    rw [hb] at hq1 ho1
    simp only [Bool.false_eq_true, if_false, Bool.not_false] at hq1 ho1
    rcases hM.edge_bottom_start hc1 hq1 ho1 hp hp1 with ⟨h1, -⟩ | ⟨d', h1, h2, h3, h4⟩
    · exfalso
      have := P.edge_edge (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).1
      rw [show P.edge (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).1 =
        Sum.inr (Sum.inl p) from h1, hd'] at this
      cases this
    · have h1' : P.edge (Sum.inl d') =
          (RawPD.cupPair P.numCrossings (⟨(p : ℕ) / 2, by omega⟩ : Fin N)).1 := by
        rw [← h1, P.edge_edge]
        rfl
      exact ⟨d', (RawPD.closeCups_edge_of_cup P ⟨(p : ℕ) / 2, by omega⟩ h1' (e2 ▸ hd')).2, h2, h3,
        h4⟩

/-- The two end points of the arc of the tangle that ends at the bottom end points `2 j` and
`2 j + 1` of a code are at the places `2 j + 1` and `2 j + 2`. -/
theorem RawPD.IsMarking.arc_fst_add (hM : P.IsMarking o T comp par) (hT : T.IsBottomCollared η ζ)
    (hs : T.IsSorted) (j : Fin N) {i : Fin N}
    (hi : comp (RawPD.cupPair P.numCrossings j).1 = Sum.inl i) :
    (T.arc i 0).1 + (T.arc i 1).1 = 4 * (j : ℝ) + 3 := by
  have hj := j.isLt
  obtain ⟨i0, b, hc1, hp1, -, hc2, hp2, -⟩ := hM.exists_arc_of_cupPair hT hs j
  obtain rfl : i0 = i := Sum.inl_injective (hc1.symm.trans hi)
  have hx1 := hM.bottom_fst hT ⟨2 * (j : ℕ), by omega⟩
  have hx2 := hM.bottom_fst hT ⟨2 * (j : ℕ) + 1, by omega⟩
  rw [show (Sum.inr (Sum.inl ⟨2 * (j : ℕ), by omega⟩) : P.Dart) =
    (RawPD.cupPair P.numCrossings j).1 from rfl, hc1, hp1] at hx1
  rw [show (Sum.inr (Sum.inl ⟨2 * (j : ℕ) + 1, by omega⟩) : P.Dart) =
    (RawPD.cupPair P.numCrossings j).2 from rfl, hc2, hp2] at hx2
  push_cast at hx1 hx2
  rcases Bool.eq_false_or_eq_true b with hb | hb
  · rw [hb] at hx1 hx2
    simp only [if_true] at hx1 hx2
    have h1 : (T.arc i0 1).1 = 2 * (j : ℝ) + 1 := hx1
    have h2 : (T.arc i0 0).1 = 2 * (j : ℝ) + 1 + 1 := hx2
    rw [h1, h2]
    ring
  · rw [hb] at hx1 hx2
    simp only [Bool.false_eq_true, if_false] at hx1 hx2
    have h1 : (T.arc i0 0).1 = 2 * (j : ℝ) + 1 := hx1
    have h2 : (T.arc i0 1).1 = 2 * (j : ℝ) + 1 + 1 := hx2
    rw [h1, h2]
    ring

/-- An arc of a code without end points between two ends at crossings, in the raw code. -/
theorem RawPD.rawLinkCode_edge_eq {D : RawPD 0 0} {d d' : D.Crossing × ZMod 4}
    (h : D.edge (Sum.inl d) = Sum.inl d') : D.rawLinkCode.edge d = d' := by
  have := D.inl_rawLinkCode_edge d
  rw [h] at this
  exact Sum.inl_injective this

end Cups

section Closure

variable {T : TangleB N l} {P : RawPD (2 * N) 0} {o : P.Orientation}
  {comp : P.Dart → Fin N ⊕ Fin l} {par : P.Dart → ℝ} {η ζ : ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + l)}

/-- The point of a dart at a crossing lies above the collar. -/
theorem RawPD.IsMarking.le_curve (hM : P.IsMarking o T comp par) (hT : T.IsBottomCollared η ζ)
    (d : P.Crossing × ZMod 4) : ζ ≤ (T.curve (comp (Sum.inl d)) (par (Sum.inl d))).2.2 := by
  have h := hT.le_of_mem_crossings (hM.proj_curve_mem_crossings d)
  exact h

/-- The point of a dart at a crossing, on a cup closure. -/
theorem RawPD.IsMarking.apply_cupPar (hM : P.IsMarking o T comp par) (hT : T.IsBottomCollared η ζ)
    (hL : T.IsCupClosure ζ L) (d : P.Crossing × ZMod 4) :
    L (finSumFinEquiv (comp (Sum.inl d))) (cupPar (comp (Sum.inl d)) (par (Sum.inl d))) =
      toDiagramSpace (T.curve (comp (Sum.inl d)) (par (Sum.inl d))) := by
  have h := hL.apply_cupPar (comp (Sum.inl d)) 0 (fun _ _ => hM.2.1 (Sum.inl d))
    (by linarith [hM.le_curve hT d, hT.pos])
  simpa using h

/-- The velocity of a cup closure at the point of a dart at a crossing is a positive multiple of
the velocity of the tangle. -/
theorem RawPD.IsMarking.exists_deriv_eq (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hL : T.IsCupClosure ζ L) (d : P.Crossing × ZMod 4) :
    ∃ c : ℝ, 0 < c ∧
      deriv (L (finSumFinEquiv (comp (Sum.inl d))))
        (cupPar (comp (Sum.inl d)) (par (Sum.inl d))) =
      c • toDiagramSpace (deriv (T.curve (comp (Sum.inl d))) (par (Sum.inl d))) := by
  have hζ := hT.pos
  have hle := hM.le_curve hT d
  have hmem := hM.2.1 (Sum.inl d)
  have h := hL.exists_deriv_eq (comp (Sum.inl d)) (t := par (Sum.inl d)) 0 (fun i hi => by
    rw [hi] at hle
    refine ⟨lt_of_le_of_ne hmem.1 fun e => ?_, lt_of_le_of_ne hmem.2 fun e => ?_⟩
    · rw [← e] at hle
      have : (T.arc i 0).2.2 = 0 := (hT.arc_zero i).2
      have hle' : ζ ≤ (T.arc i 0).2.2 := hle
      linarith
    · rw [e] at hle
      have : (T.arc i 1).2.2 = 0 := (hT.arc_one i).2
      have hle' : ζ ≤ (T.arc i 1).2.2 := hle
      linarith) (by linarith)
  simpa using h

/-- The velocity of the plane diagram of a cup closure at the point of a dart at a crossing is a
positive multiple of the projected velocity of the tangle. -/
theorem RawPD.IsMarking.exists_deriv_planeDiagram_eq (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) (hL : T.IsCupClosure ζ L)
    (d : P.Crossing × ZMod 4) :
    ∃ c : ℝ, 0 < c ∧
      deriv (hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl d))))
        (cupPar (comp (Sum.inl d)) (par (Sum.inl d))) =
      planeEquiv (c • proj (deriv (T.curve (comp (Sum.inl d))) (par (Sum.inl d)))) := by
  obtain ⟨c, hc, hd⟩ := hM.exists_deriv_eq hT hL d
  refine ⟨c, hc, ?_⟩
  have h1 : deriv (hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl d))))
      (cupPar (comp (Sum.inl d)) (par (Sum.inl d))) =
      Diagram.vertProj (deriv (L (finSumFinEquiv (comp (Sum.inl d))))
        (cupPar (comp (Sum.inl d)) (par (Sum.inl d)))) :=
    Diagram.deriv_vertProj_comp ((L.contDiff _).differentiable (by simp) _)
  rw [h1, hd, vertProj_smul_toDiagramSpace, map_smul]

/-- The point of the plane diagram of a cup closure at a dart at a crossing. -/
theorem RawPD.IsMarking.planeDiagram_apply (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) (hL : T.IsCupClosure ζ L)
    (d : P.Crossing × ZMod 4) :
    hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl d)))
        (cupPar (comp (Sum.inl d)) (par (Sum.inl d))) =
      planeEquiv (proj (T.curve (comp (Sum.inl d)) (par (Sum.inl d)))) := by
  rw [hL.planeDiagram_apply, hM.apply_cupPar hT hL, vertProj_toDiagramSpace]

/-- Along the cup closure, the first crossing after a dart at a crossing along which the tangle
runs out of the crossing is met at the dart to which the closed-up code joins it: either the
tangle reaches that dart directly, or it runs to the end of its arc, and the closure then
passes below the box to the start of the same arc and on to the first crossing of the arc. -/
theorem RawPD.IsMarking.closeCups_next (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) (hs : T.IsSorted)
    (hL : T.IsCupClosure ζ L) (d : P.Crossing × ZMod 4) (hout : o.out (Sum.inl d) = true) :
    ∃ d' : P.Crossing × ZMod 4, P.closeCups.rawLinkCode.edge d = d' ∧ ∃ δ > 0,
      Diagram.SameParam (finSumFinEquiv (comp (Sum.inl d'))) (finSumFinEquiv (comp (Sum.inl d)))
        (cupPar (comp (Sum.inl d')) (par (Sum.inl d')))
        (cupPar (comp (Sum.inl d)) (par (Sum.inl d)) + δ) ∧
      ∀ θ ∈ Ioo 0 δ, hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl d)))
        (cupPar (comp (Sum.inl d)) (par (Sum.inl d)) + θ) ∉
          (hL.planeDiagram hT hg).crossings := by
  have hζ := hT.pos
  have hpi := Real.pi_pos
  have hM' := hM
  obtain ⟨-, hpar, -, -, -, -, hbot, -, -, -, -, -, hnext, -⟩ := hM
  obtain ⟨δ, hδ, hc, hsame, hno⟩ := hnext _ hout
  have hd01 := hpar (Sum.inl d)
  rcases hedge : P.edge (Sum.inl d) with d' | p | f
  · -- the arc of the code ends at a crossing
    rw [hedge] at hc hsame
    have hd'01 := hpar (Sum.inl d')
    refine ⟨d', RawPD.rawLinkCode_edge_eq (RawPD.closeCups_edge_of_edge_inl P hedge), ?_⟩
    rcases hx : comp (Sum.inl d) with i | j
    · rw [hx] at hc hsame hno
      have hsame' : par (Sum.inl d') = par (Sum.inl d) + δ := hsame
      refine ⟨Real.pi * δ, by positivity, ⟨by rw [hc], 0, ?_⟩, ?_⟩
      · rw [hc]
        show Real.pi * par (Sum.inl d') - (Real.pi * par (Sum.inl d) + Real.pi * δ) = _
        rw [hsame']
        push_cast
        ring
      · intro θ hθ hmem
        obtain ⟨x, t, k, hxk, hsk, ht, hcr⟩ := hL.exists_of_mem_crossings hT hg hmem
        obtain rfl : x = Sum.inl i := finSumFinEquiv.injective hxk
        have ht' := ht i rfl
        have hsk' : Real.pi * par (Sum.inl d) + θ = Real.pi * t + k * (2 * Real.pi) := hsk
        have h1 : Real.pi * par (Sum.inl d) + θ < Real.pi := by
          have : Real.pi * (par (Sum.inl d) + δ) ≤ Real.pi := by
            rw [← hsame']
            nlinarith [hd'01.2]
          nlinarith [hθ.2]
        have h2 : 0 < Real.pi * par (Sum.inl d) + θ := by nlinarith [hθ.1, hd01.1]
        have h3 : 0 < Real.pi * t := by nlinarith [ht'.1]
        have h4 : Real.pi * t < Real.pi := by nlinarith [ht'.2]
        have hk : k = 0 := by
          by_contra hk
          rcases lt_or_gt_of_ne hk with hk | hk
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
            nlinarith
          · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
            nlinarith
        rw [hk] at hsk'
        have ht2 : t = par (Sum.inl d) + θ / Real.pi := by
          field_simp
          push_cast at hsk'
          linarith
        refine hno (θ / Real.pi) ⟨div_pos hθ.1 hpi, ?_⟩ (ht2 ▸ hcr)
        rw [div_lt_iff₀ hpi]
        linarith [hθ.2]
    · rw [hx] at hc hsame hno
      obtain ⟨z, hz⟩ := hsame
      refine ⟨2 * Real.pi * δ, by positivity, ⟨by rw [hc], z, ?_⟩, ?_⟩
      · rw [hc]
        show 2 * Real.pi * par (Sum.inl d') - (2 * Real.pi * par (Sum.inl d) + 2 * Real.pi * δ) =
          _
        linear_combination (2 * Real.pi) * hz
      · intro θ hθ hmem
        have hiff := hL.mem_crossings_iff hT hg (Sum.inr j)
          (t := par (Sum.inl d) + θ / (2 * Real.pi)) 0 (fun i hi => absurd hi Sum.inr_ne_inl)
        have e : cupPar (Sum.inr j : Fin N ⊕ Fin l) (par (Sum.inl d) + θ / (2 * Real.pi)) +
            ((0 : ℤ) : ℝ) * (2 * Real.pi) =
            cupPar (Sum.inr j : Fin N ⊕ Fin l) (par (Sum.inl d)) + θ := by
          show 2 * Real.pi * (par (Sum.inl d) + θ / (2 * Real.pi)) + ((0 : ℤ) : ℝ) * (2 * Real.pi) =
            2 * Real.pi * par (Sum.inl d) + θ
          push_cast
          field_simp
          ring
        rw [e] at hiff
        refine hno (θ / (2 * Real.pi)) ⟨div_pos hθ.1 (by positivity), ?_⟩ (hiff.1 hmem)
        rw [div_lt_iff₀ (by positivity)]
        linarith [hθ.2]
  · -- the arc of the code ends at a bottom end point
    rw [hedge] at hc hsame
    obtain ⟨e, hce, hpe, hoe, -⟩ := hbot p
    have hout' : o.out (Sum.inr (Sum.inl p)) = false := by
      rw [← hedge, o.out_edge, hout]
      rfl
    have hb : e.2 = true := by
      rw [hoe] at hout'
      simpa using hout'
    have hp1 : par (Sum.inr (Sum.inl p)) = 1 := by rw [hpe, hb]; rfl
    have hx : comp (Sum.inl d) = Sum.inl e.1 := hc.symm.trans hce
    rw [hx] at hsame hno
    have hsame' : par (Sum.inr (Sum.inl p)) = par (Sum.inl d) + δ := hsame
    obtain ⟨d', hedge', hc', hpos', hno'⟩ :=
      hM'.closeCups_edge_of_edge_bottom hT hs hedge hce hp1
    have hd'01 := hpar (Sum.inl d')
    refine ⟨d', RawPD.rawLinkCode_edge_eq hedge',
      2 * Real.pi - Real.pi * par (Sum.inl d) + Real.pi * par (Sum.inl d'),
      by nlinarith [hd01.2], ⟨by rw [hc', hx], -1, ?_⟩, ?_⟩
    · rw [hc', hx]
      show Real.pi * par (Sum.inl d') - (Real.pi * par (Sum.inl d) +
        (2 * Real.pi - Real.pi * par (Sum.inl d) + Real.pi * par (Sum.inl d'))) = _
      push_cast
      ring
    · intro θ hθ hmem
      rw [hx] at hmem
      obtain ⟨x, t, k, hxk, hsk, ht, hcr⟩ := hL.exists_of_mem_crossings hT hg hmem
      obtain rfl : x = Sum.inl e.1 := finSumFinEquiv.injective hxk
      have ht' := ht e.1 rfl
      have hsk' : Real.pi * par (Sum.inl d) + θ = Real.pi * t + k * (2 * Real.pi) := hsk
      have h1 : Real.pi * par (Sum.inl d) + θ < 3 * Real.pi := by nlinarith [hθ.2, hd'01.2]
      have h2 : 0 < Real.pi * par (Sum.inl d) + θ := by nlinarith [hθ.1, hd01.1]
      have h3 : 0 < Real.pi * t := by nlinarith [ht'.1]
      have h4 : Real.pi * t < Real.pi := by nlinarith [ht'.2]
      have hk0 : -1 < k := by
        by_contra hh
        have : (k : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hh
        nlinarith
      have hk1 : k < 2 := by
        by_contra hh
        have : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hh
        nlinarith
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · -- before the end of the arc
        have ht2 : t = par (Sum.inl d) + θ / Real.pi := by
          field_simp
          push_cast at hsk'
          linarith
        refine hno (θ / Real.pi) ⟨div_pos hθ.1 hpi, ?_⟩ (ht2 ▸ hcr)
        have : par (Sum.inl d) + θ / Real.pi < 1 := ht2 ▸ ht'.2
        linarith
      · -- after the passage below the box
        have ht2 : t < par (Sum.inl d') := by
          push_cast at hsk'
          nlinarith [hθ.2]
        exact hno' t ⟨ht'.1, ht2⟩ hcr
  · exact f.elim0

/-- The closed-up code of a sorted tangle collared at the bottom face has as many closed
components without crossings as the plane diagram of a cup closure has components that pass
through no crossing: the closed components of the tangle of this kind, and its arcs of this
kind. -/
theorem RawPD.IsMarking.closeCups_loops_eq (hM : P.IsMarking o T comp par)
    (hT : T.IsBottomCollared η ζ) (hg : T.HasGenericProjection) (hs : T.IsSorted)
    (hL : T.IsCupClosure ζ L) :
    P.closeCups.loops = Nat.card {κ : Fin (N + l) //
      ∀ t, hL.planeDiagram hT hg κ t ∉ (hL.planeDiagram hT hg).crossings} := by
  have hM' := hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hloops⟩ := hM
  choose g hg1 hg2 hg3 using fun j => hM'.cupPair_cases hT hs j
  have hginj : Function.Injective g := by
    intro j j' hjj
    have h1 := hM'.arc_fst_add hT hs j (hg1 j)
    have h2 := hM'.arc_fst_add hT hs j' (hg1 j')
    rw [hjj] at h1
    have h3 : (j : ℝ) = j' := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.1 hginj
  rw [RawPD.closeCups_loops P fun j => by
    rcases hg3 j with ⟨h1, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩]
  have e1 : {κ : Fin (N + l) //
      ∀ t, hL.planeDiagram hT hg κ t ∉ (hL.planeDiagram hT hg).crossings} ≃
      {i : Fin N // ∀ t, hL.planeDiagram hT hg (finSumFinEquiv (Sum.inl i)) t ∉
        (hL.planeDiagram hT hg).crossings} ⊕
      {j : Fin l // ∀ t, hL.planeDiagram hT hg (finSumFinEquiv (Sum.inr j)) t ∉
        (hL.planeDiagram hT hg).crossings} :=
    ((finSumFinEquiv.subtypeEquiv (p := fun x : Fin N ⊕ Fin l =>
      ∀ t, hL.planeDiagram hT hg (finSumFinEquiv x) t ∉ (hL.planeDiagram hT hg).crossings)
      fun x => Iff.rfl).symm).trans Equiv.subtypeSum
  rw [Nat.card_congr e1, Nat.card_sum, add_comm]
  congr 1
  · -- the arcs of the tangle that pass through no crossing
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.ofBijective g hgbij).subtypeEquiv fun j => ⟨fun hedge => ?_,
      fun hQ => ?_⟩)
    · show ∀ t, hL.planeDiagram hT hg (finSumFinEquiv (Sum.inl (g j))) t ∉
        (hL.planeDiagram hT hg).crossings
      rcases hg3 j with ⟨-, hnoc⟩ | ⟨⟨x, hx⟩, -, -⟩
      · intro s hmem
        obtain ⟨x, t, k, hxk, -, ht, hcr⟩ := hL.exists_of_mem_crossings hT hg hmem
        obtain rfl : x = Sum.inl (g j) := finSumFinEquiv.injective hxk
        exact hnoc t (ht _ rfl) hcr
      · rw [hedge] at hx
        exact absurd hx Sum.inr_ne_inl
    · have hQ' : ∀ t, hL.planeDiagram hT hg (finSumFinEquiv (Sum.inl (g j))) t ∉
          (hL.planeDiagram hT hg).crossings := hQ
      rcases hg3 j with ⟨h1, -⟩ | ⟨-, -, t, ht, hcr⟩
      · exact h1
      · exact absurd ((hL.mem_crossings_iff hT hg (Sum.inl (g j)) (t := t) 0
          fun _ _ => ht).2 hcr) (hQ' _)
  · -- the closed components of the tangle that pass through no crossing
    rw [hloops]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ⟨fun hall s hmem => ?_,
      fun hall t hc => ?_⟩)
    · obtain ⟨x, t, k, hxk, -, -, hcr⟩ := hL.exists_of_mem_crossings hT hg hmem
      obtain rfl : x = Sum.inr j := finSumFinEquiv.injective hxk
      exact hall t hcr
    · exact hall _ ((hL.mem_crossings_iff hT hg (Sum.inr j) (t := t) 0
        fun i hi => absurd hi Sum.inr_ne_inl).2 hc)

/-- **The closed-up code is marked on the plane diagram of the cup closure.**  A marking of the
code of a sorted tangle, collared at the bottom face, on the tangle gives a marking of the raw
code of the closed-up code on the plane diagram of a cup closure: the darts at the crossings keep
their points. -/
theorem RawPD.IsMarking.closeCups (hM : P.IsMarking o T comp par) (hT : T.IsBottomCollared η ζ)
    (hg : T.HasGenericProjection) (hs : T.IsSorted) (hL : T.IsCupClosure ζ L)
    (h : ∀ j : Fin N, o.out (RawPD.cupPair P.numCrossings j).2 =
      !o.out (RawPD.cupPair P.numCrossings j).1) :
    P.closeCups.rawLinkCode.IsMarking (o.closeCups h).rawLinkCode (hL.planeDiagram hT hg)
      (fun d => finSumFinEquiv (comp (Sum.inl d)))
      (fun d => cupPar (comp (Sum.inl d)) (par (Sum.inl d))) := by
  have hζ := hT.pos
  have hpi := Real.pi_pos
  have hM' := hM
  obtain ⟨hopp, hpar, hdouble, hover, hdet, hbij, hbot, -, -, -, -, -, hnext, hloops⟩ := hM
  have hne : ∀ c : P.Crossing, ¬ Diagram.SameParam (finSumFinEquiv (comp (Sum.inl (c, 0))))
      (finSumFinEquiv (comp (Sum.inl (c, 1))))
      (cupPar (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))
      (cupPar (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))) := by
    intro c hsame
    have := Diagram.PlaneDiagram.link_apply_eq_of_sameParam L hsame
    rw [hM'.apply_cupPar hT hL, hM'.apply_cupPar hT hL] at this
    exact (hdouble c).1 (toDiagramSpace_injective this)
  have heq : ∀ c : P.Crossing, hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl (c, 0))))
      (cupPar (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) =
      hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl (c, 1))))
        (cupPar (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))) := by
    intro c
    rw [hM'.planeDiagram_apply hT hg hL, hM'.planeDiagram_apply hT hg hL, (hdouble c).2]
  -- the branch that passes over
  have c3 : ∀ c : P.Crossing, P.oddOver c = true ↔
      (hL.planeDiagram hT hg).IsOver (finSumFinEquiv (comp (Sum.inl (c, 1))))
        (cupPar (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))) := by
    intro c
    rw [hover c, (hL.isProjectionOf_planeDiagram hT hg).2 _ _ _ _ (heq c).symm
      fun hsame => hne c hsame.symm, hM'.apply_cupPar hT hL, hM'.apply_cupPar hT hL,
      toDiagramSpace_apply_two, toDiagramSpace_apply_two, neg_lt_neg_iff]
    exact ⟨fun hf => hf.2, fun hlt => ⟨(hdouble c).2.symm, hlt⟩⟩
  have hodd : ∀ c : P.Crossing, (P.closeCups.rawLinkCode.oddOver c = true) =
      (P.oddOver c = true) := by
    intro c
    have : ∀ t : Bool, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == t) = t := by decide
    exact congrArg (· = true) (this (P.oddOver c))
  -- the counterclockwise order of the darts
  have c4 : ∀ c : P.Crossing, o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) ↔
      0 < Diagram.planeDet
        (deriv (hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl (c, 0)))))
          (cupPar (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))))
        (deriv (hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl (c, 1)))))
          (cupPar (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))) := by
    intro c
    obtain ⟨c0, hc0, hd0⟩ := hM'.exists_deriv_planeDiagram_eq hT hg hL (c, 0)
    obtain ⟨c1, hc1, hd1⟩ := hM'.exists_deriv_planeDiagram_eq hT hg hL (c, 1)
    rw [hdet c, hd0, hd1, planeDet_planeEquiv]
    have e : det2 (c0 • proj (deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
        (c1 • proj (deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1))))) =
        c0 * c1 * det2 (proj (deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
          (proj (deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1))))) := by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    exact (mul_pos_iff_of_pos_left (mul_pos hc0 hc1)).symm
  -- the crossings
  have c5 : BijOn (fun c : P.Crossing =>
      hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl (c, 0))))
        (cupPar (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) univ
      (hL.planeDiagram hT hg).crossings := by
    rw [hL.crossings_planeDiagram hT hg]
    have hfun : (fun c : P.Crossing =>
        hL.planeDiagram hT hg (finSumFinEquiv (comp (Sum.inl (c, 0))))
          (cupPar (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) =
        planeEquiv ∘ fun c : P.Crossing =>
          proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) := by
      funext c
      exact hM'.planeDiagram_apply hT hg hL (c, 0)
    rw [hfun]
    exact (planeEquiv.injective.injOn.bijOn_image).comp hbij
  refine ⟨?_, fun c => ⟨heq c, hne c⟩, fun c => (hodd c).to_iff.trans (c3 c), fun c => c4 c, c5,
    ?_, ?_⟩
  · -- the two darts of a strand through a crossing
    intro d
    have := hopp d
    exact ⟨congrArg finSumFinEquiv this.1, by
      show cupPar (comp (Sum.inl (P.opp d))) (par (Sum.inl (P.opp d))) = _
      rw [this.1, this.2]⟩
  · -- the next crossing
    intro d hout
    obtain ⟨d', hd', δ, hδ, hsame, hno⟩ := hM'.closeCups_next hT hg hs hL d hout
    subst hd'
    exact ⟨δ, hδ, hsame, hno⟩
  · -- the closed components without crossings
    exact hM'.closeCups_loops_eq hT hg hs hL

/-- **The closed-up code is a diagram of the cup closure.**  Let `(P, o)` be the code of the
plane diagram of a tangle all of whose end points lie on the bottom face, collared there, every
arc joining the places `2 j + 1` and `2 j + 2` for some `j`.  Then the orientation `o` is
compatible with the joins of the bottom end points `2 j` and `2 j + 1`, the closed-up code is
planar, and its link diagram code, with the orientation carried along, is a diagram of every cup
closure of the tangle. -/
theorem RawPD.Presents.isDiagramOf_closeCups {T : TangleB N l} {P : RawPD (2 * N) 0}
    {o : P.Orientation} (hP : P.Presents o T) {η ζ : ℝ} (hT : T.IsBottomCollared η ζ)
    (hs : T.IsSorted)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (N + l)}
    (hL : T.IsCupClosure ζ L) :
    ∃ (h : ∀ j : Fin N, o.out (RawPD.cupPair P.numCrossings j).2 =
        !o.out (RawPD.cupPair P.numCrossings j).1) (hp : P.closeCups.IsPlanar),
      (P.closeCups.toLinkCode hp).IsDiagramOf ((o.closeCups h).toLinkCode hp) L := by
  obtain ⟨hg, comp, par, hM⟩ := hP
  have h : ∀ j : Fin N, o.out (RawPD.cupPair P.numCrossings j).2 =
      !o.out (RawPD.cupPair P.numCrossings j).1 := by
    intro j
    obtain ⟨i, b, -, -, ho1, -, -, ho2⟩ := hM.exists_arc_of_cupPair hT hs j
    rw [ho1, ho2, Bool.not_not]
  have hraw := hM.closeCups hT hg hs hL h
  have hp : P.closeCups.IsPlanar := (RawPD.isPlanar_rawLinkCode_iff _).1 hraw.isPlanar
  have hmark : (P.closeCups.toLinkCode hp).IsMarking ((o.closeCups h).toLinkCode hp)
      (hL.planeDiagram hT hg) (fun d => finSumFinEquiv (comp (Sum.inl d)))
      (fun d => cupPar (comp (Sum.inl d)) (par (Sum.inl d))) := hraw
  exact ⟨h, hp, hL.planeDiagram hT hg, ⟨_, _, hmark⟩, hL.isDiagramOf_planeDiagram hT hg⟩

end Closure

end TangleB
