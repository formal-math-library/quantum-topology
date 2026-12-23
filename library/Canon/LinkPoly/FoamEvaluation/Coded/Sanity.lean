/-
Tests for the codes of drawn diagrams.
-/
import Canon.LinkPoly.FoamEvaluation.Coded
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodedRealisation
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeUnique
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.TwoCurls
import Canon.Lemmas.Homfly.Examples
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Tests for codes of drawn diagrams

The drawn curl of each sign is coded by the code of the kink of that sign and not by the other, and
the sign of its crossing is the one of the code; a drawn circle is coded by one loop and not by two,
and two overlapping circles by two stacked ones and by no unknot with two crossings of their signs.
A closed curve with two curls on its right is coded by its code with the direction in which it is
drawn and not with the other one.  Every oriented code is the code of a drawn diagram, and the codes
of one drawn diagram differ by relabellings only.
-/

namespace GlFoam

namespace CodedSanity

open Witness DrawnDiagram LinkPoly

theorem curl_positive (b : Bool) (k : ℕ) (hk : 0 < k) (c : Fin 1) :
    (Witness.curl b k hk).IsPositive c ↔ b = true := by
  cases b <;> simp [DrawnDiagram.IsPositive, det2]

theorem curl_left (b : Bool) (k : ℕ) (hk : 0 < k) (c : Fin 1) :
    (Witness.curl b k hk).leftStrand c = 0 ∧ (Witness.curl b k hk).rightStrand c = 3 := by
  have h := curl_positive b k hk c
  cases b <;> simp [leftStrand, rightStrand, h]

theorem curl_plain (b : Bool) (k : ℕ) (hk : 0 < k) (e : Fin 6) :
    (Witness.curl b k hk).IsPlain e ↔ e ≠ 0 ∧ e ≠ 3 := by
  cases b <;> simp [IsPlain, ne_comm, and_comm]

/-- An arc leads to one segment at a crossing only. -/
theorem arcTo_unique {D : DrawnDiagram} {e e' e'' : Fin D.numEdges} (h : D.ArcTo e e')
    (h' : D.ArcTo e e'') : e' = e'' := by
  have next_eq : ∀ {x y z}, D.Follows x y → D.Follows x z → y = z := fun {x y z} h1 h2 =>
    (D.existsUnique_next x).unique h1 h2
  have fin : ∀ {x y}, ¬ D.IsPlain x →
      Relation.ReflTransGen (fun x y => D.IsPlain x ∧ D.Follows x y) x y → x = y := by
    intro x y hx hr
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨z, ⟨hp, -⟩, -⟩
    · exact h
    · exact absurd hp hx
  obtain ⟨hp, e₁, h1, hr⟩ := h
  obtain ⟨hp', e₂, h2, hr'⟩ := h'
  obtain rfl := next_eq h1 h2
  rcases Relation.ReflTransGen.total_of_right_unique
    (fun _ _ _ u v => next_eq u.2 v.2) hr hr' with h | h
  · exact fin hp h
  · exact (fin hp' h).symm

/-- Out of the crossing the curl comes back to it along its two arcs. -/
theorem curl_arcTo (b : Bool) (k : ℕ) (hk : 0 < k) (e' : Fin 6) :
    ((Witness.curl b k hk).ArcTo 0 e' ↔ e' = 3) ∧
      ((Witness.curl b k hk).ArcTo 3 e' ↔ e' = 0) := by
  have st : ∀ x y : Fin 6, x ≠ 0 → x ≠ 3 → y = x + 1 →
      (Witness.curl b k hk).IsPlain x ∧ (Witness.curl b k hk).Follows x y := by
    rintro x y h0 h3 rfl
    refine ⟨(curl_plain b k hk x).2 ⟨h0, h3⟩, ?_⟩
    fin_cases x <;> simp [Follows] at h0 h3 ⊢
  have a0 : (Witness.curl b k hk).ArcTo (0 : Fin 6) (3 : Fin 6) :=
    ⟨by rw [curl_plain]; simp, (1 : Fin 6), by simp [Follows],
      .tail (.single (st 1 2 (by decide) (by decide) rfl)) (st 2 3 (by decide) (by decide) rfl)⟩
  have a3 : (Witness.curl b k hk).ArcTo (3 : Fin 6) (0 : Fin 6) :=
    ⟨by rw [curl_plain]; simp, (4 : Fin 6), by simp [Follows],
      .tail (.single (st 4 5 (by decide) (by decide) rfl)) (st 5 0 (by decide) (by decide) rfl)⟩
  exact ⟨⟨fun h => arcTo_unique h a0, fun h => h ▸ a0⟩,
    ⟨fun h => arcTo_unique h a3, fun h => h ▸ a3⟩⟩

theorem curl_no_plain_component (b : Bool) (k : ℕ) (hk : 0 < k) :
    (Witness.curl b k hk).plainComponents = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro S ⟨e, rfl, h⟩
  have nx : ∀ x : Fin 6, (Witness.curl b k hk).Follows x (x + 1) := by
    intro x
    fin_cases x <;> simp [Follows]
  have h0 : Relation.ReflTransGen (Witness.curl b k hk).Follows e 0 ∨
      Relation.ReflTransGen (Witness.curl b k hk).Follows e 3 := by
    fin_cases e
    · exact .inl .refl
    · exact .inr (.tail (.single (nx 1)) (nx 2))
    · exact .inr (.single (nx 2))
    · exact .inr .refl
    · exact .inl (.tail (.single (nx 4)) (show (Witness.curl b k hk).Follows (4 + 1) 0 from by simp [Follows]))
    · exact .inl (.single (show (Witness.curl b k hk).Follows 5 0 from by simp [Follows]))
  rcases h0 with h0 | h0 <;> simpa [curl_plain] using h _ h0

/-- The curl of either sign is coded by the code of the kink of that sign. -/
theorem curl_coded :
    (Witness.curl true 1 one_pos).IsCodedBy HomflyExample.kinkPos HomflyExample.kinkPosO ∧
      (Witness.curl false 1 one_pos).IsCodedBy HomflyExample.kinkNeg
        HomflyExample.kinkNegO := by
  constructor <;>
    refine ⟨Equiv.refl _, fun _ => 1, by decide, fun c => ?_, fun c c' l l' h => ?_, ?_⟩
  all_goals
    first
      | (obtain rfl : c' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c' 0
         obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
         cases l <;> cases l' <;> simp only [cond_true, cond_false] at h ⊢ <;>
           first
             | decide
             | (erw [(curl_left _ 1 one_pos 0).1, (curl_arcTo _ 1 one_pos _).1] at h; simp at h)
             | (erw [(curl_left _ 1 one_pos 0).2, (curl_arcTo _ 1 one_pos _).2] at h; simp at h))
      | (obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
         show _ ↔ (Witness.curl _ 1 one_pos).IsPositive 0
         rw [curl_positive]
         decide)
      | (rw [curl_no_plain_component, Set.ncard_empty]; rfl)

/-- The kink of the other sign is no code of the curl. -/
theorem curl_not_coded :
    ¬ (Witness.curl true 1 one_pos).IsCodedBy HomflyExample.kinkNeg HomflyExample.kinkNegO := by
  rintro ⟨σ, j, hin, hover, -, -⟩
  have h1 := hin (0 : Fin 1)
  have h2 := (hover (0 : Fin 1)).2 ((curl_positive true 1 one_pos _).2 rfl)
  generalize j (0 : Fin 1) = t at h1 h2
  revert h1 h2
  revert t
  decide

/-- Nor does one loop code the curl. -/
theorem curl_not_circle :
    ¬ (Witness.curl true 1 one_pos).IsCodedBy (HomflyExample.loops 1)
      (HomflyExample.loopsO 1) := by
  rintro ⟨σ, -⟩
  exact (σ.symm (0 : Fin 1)).elim0

theorem circle_plainComponents (k : ℕ) (hk : 0 < k) :
    (circleDiagram k hk).plainComponents = {Set.univ} := by
  have nx : ∀ x : Fin 3, (circleDiagram k hk).Follows x (x + 1) := by
    intro x
    fin_cases x <;> simp [Follows]
  have all : ∀ e x : Fin 3, Relation.ReflTransGen (circleDiagram k hk).Follows e x := by
    intro e x
    have hx : x = e ∨ x = e + 1 ∨ x = e + 1 + 1 := by revert e x; decide
    rcases hx with rfl | rfl | rfl
    · exact .refl
    · exact .single (nx e)
    · exact (Relation.ReflTransGen.single (nx e)).tail (nx _)
  ext S
  constructor
  · rintro ⟨e, rfl, -⟩
    exact Set.eq_univ_of_forall fun x => all e x
  · rintro rfl
    exact ⟨(0 : Fin 3), (Set.eq_univ_of_forall fun x => all 0 x).symm, fun _ _ c => c.elim0⟩

/-- A drawn circle is coded by one loop. -/
theorem circle_coded (k : ℕ) (hk : 0 < k) :
    (circleDiagram k hk).IsCodedBy (HomflyExample.loops 1)
      (HomflyExample.loopsO 1) :=
  ⟨Equiv.refl _, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0,
    by rw [circle_plainComponents, Set.ncard_singleton]; rfl⟩

/-- A drawn circle is not coded by two loops. -/
theorem circle_not_two_loops (k : ℕ) (hk : 0 < k) :
    ¬ (circleDiagram k hk).IsCodedBy (HomflyExample.loops 2)
      (HomflyExample.loopsO 2) := by
  rintro ⟨-, -, -, -, -, h⟩
  rw [circle_plainComponents, Set.ncard_singleton] at h
  exact absurd h (by decide)

/-- The strands of the two crossings of the overlapping circles, and the four arcs between
them. -/
theorem overlap_arcs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((overlap a b ha hb).IsPositive (0 : Fin 2) ∧ ¬ (overlap a b ha hb).IsPositive (1 : Fin 2)) ∧
      ∀ x : Fin 2, (overlap a b ha hb).ArcTo ((overlap a b ha hb).leftStrand x)
          ((overlap a b ha hb).rightStrand (1 - x : Fin 2)) ∧
        (overlap a b ha hb).ArcTo ((overlap a b ha hb).rightStrand x)
          ((overlap a b ha hb).leftStrand (1 - x : Fin 2)) := by
  let D := overlap a b ha hb
  have pos : D.IsPositive (0 : Fin 2) := by
    simp [D, DrawnDiagram.IsPositive, det2, intPoint, overlapTail, overlapHead]
  have neg : ¬ D.IsPositive (1 : Fin 2) := by
    simp [D, DrawnDiagram.IsPositive, det2, intPoint, overlapTail, overlapHead]
    norm_num
  have l0 : D.leftStrand (0 : Fin 2) = (0 : Fin 10) ∧ D.rightStrand (0 : Fin 2) = (5 : Fin 10) := by
    simp [D, leftStrand, rightStrand, pos]
  have l1 : D.leftStrand (1 : Fin 2) = (8 : Fin 10) ∧ D.rightStrand (1 : Fin 2) = (2 : Fin 10) := by
    simp [D, leftStrand, rightStrand, neg]
  have plain : ∀ x : Fin 10, x ∈ [1, 3, 4, 6, 7, 9] → D.IsPlain x := by
    intro x hx c
    fin_cases c <;> fin_cases x <;> simp [D] at hx ⊢
  have fol : ∀ x y : Fin 10, overlapTail y = overlapHead x → D.Follows x y := fun x y h => by
    show intPoint _ = intPoint _
    rw [h]
  have st : ∀ x y : Fin 10, x ∈ [1, 3, 4, 6, 7, 9] → overlapTail y = overlapHead x →
      D.IsPlain x ∧ D.Follows x y := fun x y h h' => ⟨plain x h, fol x y h'⟩
  have np : ∀ e : Fin 10, e ∈ [0, 2, 5, 8] → ¬ D.IsPlain e := by
    intro e he h
    have h0 := h (0 : Fin 2)
    have h1 := h (1 : Fin 2)
    fin_cases e <;> simp [D] at h0 h1 he
  refine ⟨⟨pos, neg⟩, Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · show D.ArcTo (D.leftStrand (0 : Fin 2)) (D.rightStrand (1 : Fin 2))
    rw [l0.1, l1.2]
    exact ⟨np _ (by decide), (1 : Fin 10), fol 0 1 (by decide),
      .single (st 1 2 (by decide) (by decide))⟩
  · show D.ArcTo (D.rightStrand (0 : Fin 2)) (D.leftStrand (1 : Fin 2))
    rw [l0.2, l1.1]
    exact ⟨np _ (by decide), (6 : Fin 10), fol 5 6 (by decide),
      .tail (.single (st 6 7 (by decide) (by decide))) (st 7 8 (by decide) (by decide))⟩
  · show D.ArcTo (D.leftStrand (1 : Fin 2)) (D.rightStrand (0 : Fin 2))
    rw [l1.1, l0.2]
    exact ⟨np _ (by decide), (9 : Fin 10), fol 8 9 (by decide),
      .single (st 9 5 (by decide) (by decide))⟩
  · show D.ArcTo (D.rightStrand (1 : Fin 2)) (D.leftStrand (0 : Fin 2))
    rw [l1.2, l0.1]
    exact ⟨np _ (by decide), (3 : Fin 10), fol 2 3 (by decide),
      .tail (.single (st 3 4 (by decide) (by decide))) (st 4 0 (by decide) (by decide))⟩

/-- An unknot with two crossings of opposite signs is wired differently and is no code of the
two overlapping circles. -/
theorem overlap_not_coded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ¬ (overlap a b ha hb).IsCodedBy HomflyExample.twoCrossingUnknot
      HomflyExample.twoCrossingUnknotO := by
  rintro ⟨σ, k, hin, -, harc, -⟩
  obtain ⟨-, arc⟩ := overlap_arcs a b ha hb
  have two : ∀ u v : Fin 2, u ≠ v → v = 1 - u := by decide
  have other : ∀ c : Fin 2, (σ ((1 : Fin 2) - c) : Fin 2) = 1 - (σ c : Fin 2) := fun c =>
    two _ _ fun h => absurd (σ.injective h) ((by decide : ∀ c : Fin 2, c ≠ 1 - c) c)
  have edges : ∀ c : Fin 2,
      Diagram.Example.twoCrossingUnknotEdge (c, k c + 2) = (1 - c, k (1 - c : Fin 2) + 1) ∧
        Diagram.Example.twoCrossingUnknotEdge (c, k c + 3) = (1 - c, k (1 - c : Fin 2)) := by
    intro c
    obtain ⟨h1, h2⟩ := arc (σ c)
    rw [← other c] at h1 h2
    have e1 := harc c (1 - c : Fin 2) true false h1
    have e2 := harc c (1 - c : Fin 2) false true h2
    refine ⟨e1, e2.trans (Prod.ext rfl ?_)⟩
    exact add_zero _
  have key : ∀ k : Fin 2 → ZMod 4, ¬ ((∀ c : Fin 2,
      HomflyExample.twoCrossingUnknotO.out (c, k c) = false ∧
        HomflyExample.twoCrossingUnknotO.out (c, k c + 1) = false) ∧
      ∀ c : Fin 2,
        Diagram.Example.twoCrossingUnknotEdge (c, k c + 2) = (1 - c, k (1 - c) + 1) ∧
          Diagram.Example.twoCrossingUnknotEdge (c, k c + 3) = (1 - c, k (1 - c))) := by
    decide
  exact key k ⟨hin, edges⟩

/-- The two overlapping circles are coded by the code of two stacked circles: their first
crossing, a positive one, is the second of the code. -/
theorem overlap_coded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (overlap a b ha hb).IsCodedBy HomflyExample.stacked HomflyExample.stackedO := by
  obtain ⟨⟨pos, neg⟩, arc⟩ := overlap_arcs a b ha hb
  let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have key : ∀ (c c' : Fin 2) (l l' : Bool), τ c' = 1 - τ c → l' = !l →
      Diagram.Example.hopfEdge (c, (2 : ZMod 4) + bif l then 2 else 3) =
        (c', (2 : ZMod 4) + bif l' then 0 else 1) := by
    decide
  have sep : ∀ (x y : Fin 2) (m m' : Bool),
      (bif m then (overlap a b ha hb).leftStrand x else (overlap a b ha hb).rightStrand x) =
        (bif m' then (overlap a b ha hb).leftStrand y else (overlap a b ha hb).rightStrand y) →
      x = y ∧ m = m' := by
    intro x y m m'
    fin_cases x <;> fin_cases y <;> cases m <;> cases m' <;>
      simp [leftStrand, rightStrand, pos, neg]
  refine ⟨τ, fun _ => 2, by decide, Fin.forall_fin_two.2
    ⟨iff_of_false (by decide) neg, iff_of_true (by decide) pos⟩, fun c c' l l' h => ?_, ?_⟩
  · cases l
    · obtain ⟨e1, e2⟩ := sep _ (1 - τ c) l' true (arcTo_unique h (arc (τ c)).2)
      exact key c c' false l' e1 e2
    · obtain ⟨e1, e2⟩ := sep _ (1 - τ c) l' false (arcTo_unique h (arc (τ c)).1)
      exact key c c' true l' e1 e2
  · refine ((Set.ncard_eq_zero).2 ?_).symm
    rw [Set.eq_empty_iff_forall_notMem]
    rintro S ⟨e, rfl, h⟩
    have fol : ∀ x y : Fin 10, overlapTail y = overlapHead x →
        (overlap a b ha hb).Follows x y := fun x y h => by
      show intPoint _ = intPoint _
      rw [h]
    have np : ∀ e : Fin 10, e ∈ [0, 2, 5, 8] → ¬ (overlap a b ha hb).IsPlain e := by
      intro e he hp
      have h0 := hp (0 : Fin 2)
      have h1 := hp (1 : Fin 2)
      fin_cases e <;> simp at h0 h1 he
    have two : ∀ x : Fin 10, x ∈ [0, 2, 5, 8] ∨ ∃ y, overlapTail y = overlapHead x ∧
        (y ∈ [0, 2, 5, 8] ∨ ∃ z, overlapTail z = overlapHead y ∧ z ∈ [0, 2, 5, 8]) := by
      decide
    rcases two e with hy | ⟨y, hy, hy' | ⟨z, hz, hz'⟩⟩
    · exact np e hy (h e .refl)
    · exact np y hy' (h y (.single (fol _ _ hy)))
    · exact np z hz' (h z ((Relation.ReflTransGen.single (fol _ _ hy)).tail (fol _ _ hz)))

open FurtherNotions in
/-- A closed curve with two curls on its right is coded by the code of these curls, with the
direction in which the curve is drawn and no other. -/
theorem twoCurls_coded (o : TwoCurls.code.Orientation) :
    TwoCurls.diagram.IsCodedBy TwoCurls.code o ↔ o.out = TwoCurls.orientation.out := by
  constructor
  · rintro ⟨σ, k, hin, -, harc, -⟩
    have arc : ∀ x : Fin 2, TwoCurls.diagram.ArcTo (TwoCurls.diagram.leftStrand x)
        (TwoCurls.diagram.rightStrand x) := fun x => by
      refine (TwoCurls.arc_iff _ _).2 ?_
      rw [TwoCurls.leftStrand_eq, TwoCurls.rightStrand_eq]
      revert x
      decide
    have first : ∀ (c : Fin 2) (t : ZMod 4), TwoCurls.edge (c, t + 2) = (c, t + 1) → t = 0 := by
      decide
    funext ⟨c, i⟩
    have hk := first c (k c) (harc c c true false (arc (σ c)))
    obtain ⟨h0, h1⟩ := hin c
    rw [hk] at h0 h1
    have h2 := o.out_opp (c, 0)
    have h3 := o.out_opp (c, 0 + 1)
    rw [h0] at h2
    rw [h1] at h3
    fin_cases i
    exacts [h0, h1, h2, h3]
  · intro h
    obtain ⟨σ, k, hin, hrest⟩ := TwoCurls.exists_reading
    exact ⟨σ, k, h ▸ hin, hrest⟩

set_option synthInstance.maxSize 256 in
-- the decision runs through all sixteen functions on the darts at a crossing
/-- The sign of a crossing in the code is the sign in the drawing. -/
theorem sign_of_coded (D : DrawnDiagram) (P : Diagram.PD) (o : P.Orientation)
    (h : D.IsCodedBy P o) :
    ∃ σ : P.Crossing ≃ Fin D.numCrossings, ∀ c, P.sign o c = 1 ↔ D.IsPositive (σ c) := by
  obtain ⟨σ, j, hin, hover, -, -⟩ := h
  refine ⟨σ, fun c => ?_⟩
  rw [← hover c]
  obtain ⟨h1, h2⟩ := hin c
  have o1 := o.out_opp (c, j c)
  have o2 := o.out_opp (c, j c + 1)
  simp only [Diagram.PD.opp] at o1 o2
  rw [h1] at o1
  rw [h2] at o2
  rw [P.isOver_eq c (j c)]
  unfold Diagram.PD.sign
  generalize P.oddOver c = v
  have key : ∀ (f : ZMod 4 → Bool) (t : ZMod 4) (v : Bool), f t = false → f (t + 1) = false →
      f (t + 2) = true → f (t + 1 + 2) = true →
      ((if (f 0 == f 1) != v then (1 : ℤ) else -1) = 1 ↔
        (decide (t = 1 ∨ t = 3) == v) = true) := by decide
  exact key (fun i => o.out (c, i)) (j c) v h1 h2 o1 o2

/-- The codes of a drawn diagram are the oriented codes that differ from one of them by a
relabelling, which keeps the number of loops. -/
theorem coded_iff_isoCarrying (D : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation)
    (o' : P'.Orientation) (h : D.IsCodedBy P o) :
    D.IsCodedBy P' o' ↔ Diagram.PD.IsoCarrying P P' o.out o'.out :=
  ⟨h.isoCarrying, h.of_isoCarrying⟩

/-- Every oriented code is the code of a drawn diagram. -/
theorem exists_coded (P : Diagram.PD) (o : P.Orientation) :
    ∃ D : DrawnDiagram, D.IsCodedBy P o :=
  (exists_drawnDiagram_isCodedBy P o).imp fun _ h => h.2

end CodedSanity

end GlFoam
