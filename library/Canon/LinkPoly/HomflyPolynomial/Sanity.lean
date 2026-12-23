import Canon.LinkPoly.HomflyPolynomial
import Canon.LinkPoly.Jones
import Canon.LinkPoly.Homfly
import Canon.Diagram.Skein
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Homfly.LaurentList
import Canon.Lemmas.LinkPoly.HomflyTemplateLaws
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels
import Mathlib.Tactic

/-!
# Tests for the HOMFLY-PT polynomial of a diagram

* The decision tree of the skein-template algorithm: Burton's worked example of the figure-eight
  knot with his numbering of the arcs (the four leaves of his table), diagrams without crossings,
  kinks, the Hopf link, the trefoils, the knot `8_19`; a bound for the number of leaves.
* Values of the polynomial: the unknot and the unlinks, diagrams of the unknot with crossings, the
  Hopf link with both linkings, the trefoils, the figure-eight knot and the knot `8_19` as in the
  table of Chmutov, Duzhin and Mostovoy; the trefoil is told from the unknot and from its mirror
  image.
* The skein relation `a * P(L₊) - a⁻¹ * P(L₋) = z * P(L₀)` on three skein triples.
* The bound of the walk: no arc is forgotten, a larger bound gives the same decision tree, and
  every decision tree has a leaf.
* Components without crossings: a circle added to a diagram multiplies its polynomial by
  `δ = (a - a⁻¹) * z⁻¹`.
* The numbering of the arcs: all numberings of the Hopf diagram and of the trefoil diagram give the
  same sum, and so do Burton's numbering and the lexicographic one on his diagram.
* The HOMFLY-PT relations, for all link diagrams: the sum of the terms of the leaves does not
  depend on the numbering of the arcs; the polynomial `homflyPT` is invariant under relabellings
  and Reidemeister moves, is `1` on the round circle and satisfies the skein relation on every
  skein triple (`LinkPoly.IsHomflyPT`); and every function on diagrams with these relations takes
  the value `homflyPT` on every link diagram with at least one component.
* The substitution `a = t⁻¹`, `z = t ^ (1 / 2) - t ^ (-1 / 2)` gives the Jones polynomial: for all
  link diagrams with a component, in every commutative ring in which `t ^ (1 / 2)` and
  `t ^ (1 / 2) - t ^ (-1 / 2)` are units, and computed at `t ^ (1 / 2) = 2` in `ZMod 101`.
-/

namespace LinkPoly

namespace HomflyPolynomialSanity

open Diagram LaurentPolynomial HomflyExample LaurentList

/-! ### The decision tree -/

/-- A diagram without crossings has one leaf: nothing is spliced and the circles are counted. -/
theorem skeinTemplateLeaves_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (ord : List D.Dart) :
    skeinTemplateLeaves D o ord = [(0, 0, 0, D.loops)] := by
  have hnone : firstFreeDart D o (ord ++ D.dartList) [] = none := by
    unfold firstFreeDart
    rw [List.find?_eq_none]
    intro d
    exact (Fin.cast h d.1).elim0
  unfold skeinTemplateLeaves
  rw [hnone]

theorem skeinTemplateLeaves_loops (k : ℕ) (ord : List (loops k).Dart) :
    skeinTemplateLeaves (loops k) (loopsO k) ord = [(0, 0, 0, k)] :=
  skeinTemplateLeaves_of_numCrossings_eq_zero _ _ rfl ord

/-- A walk that meets its only crossing first on the over strand does not fork. -/
theorem skeinTemplateLeaves_kinkPos :
    skeinTemplateLeaves kinkPos kinkPosO [] = [(0, 0, 0, 1)] := by
  decide

/-- A walk that meets a positive crossing first on the under strand forks: switching lowers the
writhe by `2`, splicing lowers it by `1` and cuts off a second component. -/
theorem skeinTemplateLeaves_kinkPos_rev :
    skeinTemplateLeaves kinkPos kinkPosRevO [] = [(0, 0, -2, 1), (1, 0, -1, 2)] := by
  decide

/-- At a negative crossing the writhe goes up, and the splice is counted in `t₋`. -/
theorem skeinTemplateLeaves_kinkNeg :
    skeinTemplateLeaves kinkNeg kinkNegO [] = [(0, 0, 2, 1), (1, 1, 1, 2)] := by
  decide

theorem skeinTemplateLeaves_hopf_neg :
    skeinTemplateLeaves hopf hopfNegO [] = [(0, 0, 2, 2), (1, 1, 1, 1)] := by
  decide

theorem skeinTemplateLeaves_hopf_pos :
    skeinTemplateLeaves hopf hopfPosO [] = [(0, 0, -2, 2), (1, 0, -1, 1)] := by
  decide

theorem skeinTemplateLeaves_stacked :
    skeinTemplateLeaves stacked stackedO [] =
      [(0, 0, 0, 2), (1, 1, -1, 1), (1, 0, -1, 1)] := by
  decide

theorem skeinTemplateLeaves_twoCrossingUnknot :
    skeinTemplateLeaves twoCrossingUnknot twoCrossingUnknotO [] =
      [(0, 0, 2, 1), (1, 1, 1, 2)] := by
  decide

theorem skeinTemplateLeaves_trefoilLeft :
    skeinTemplateLeaves trefoilLeft trefoilLeftO [] =
      [(0, 0, 2, 1), (1, 1, 3, 2), (2, 2, 2, 1)] := by
  decide

theorem skeinTemplateLeaves_trefoilRight :
    skeinTemplateLeaves trefoilRight trefoilRightO [] =
      [(0, 0, -4, 1), (1, 0, -3, 2), (1, 0, -3, 2), (2, 0, -4, 1), (3, 0, -3, 2)] := by
  decide

theorem skeinTemplateLeaves_trefoilRight_crossingChange :
    skeinTemplateLeaves (trefoilRight.crossingChange (0 : Fin 3)) trefoilRightChangedO [] =
      [(0, 0, -2, 1), (1, 0, -1, 2), (2, 1, -2, 1), (2, 0, -2, 1)] := by
  decide

theorem skeinTemplateLeaves_figureEight :
    skeinTemplateLeaves figureEight figureEightO [] =
      [(0, 0, 0, 1), (1, 0, 1, 2), (1, 1, -1, 2), (2, 1, 0, 1)] := by
  decide

theorem skeinTemplateLeaves_knot819 :
    skeinTemplateLeaves knot819 knot819O [] =
      [(0, 0, -6, 1), (1, 0, -7, 2), (2, 0, -6, 1), (1, 0, -7, 2), (2, 0, -6, 1), (2, 0, -6, 1),
        (3, 0, -7, 2), (4, 0, -6, 1), (1, 0, -7, 2), (2, 0, -8, 3), (3, 0, -7, 2), (2, 0, -6, 1),
        (3, 0, -7, 2), (4, 0, -6, 1), (2, 0, -6, 1), (3, 0, -7, 2), (4, 0, -6, 1), (3, 0, -7, 2),
        (4, 0, -6, 1), (4, 0, -6, 1), (5, 0, -7, 2), (6, 0, -6, 1)] := by
  decide

/-- The number of crossings that a walk has not met yet drops when a new crossing is met. -/
theorem card_filter_notMem_cons (D : PD) (x : D.Crossing) (vis : List D.Crossing) (hx : x ∉ vis) :
    (Finset.univ.filter fun c : D.Crossing => c ∉ x :: vis).card + 1 =
      (Finset.univ.filter fun c : D.Crossing => c ∉ vis).card := by
  have e : (Finset.univ.filter fun c : D.Crossing => c ∉ vis) =
      insert x (Finset.univ.filter fun c : D.Crossing => c ∉ x :: vis) := by
    ext c
    by_cases hc : c = x
    · simp [hc, hx]
    · simp [hc]
  rw [e, Finset.card_insert_of_notMem (by simp)]

theorem card_filter_notMem_cons_le (D : PD) (x : D.Crossing) (vis : List D.Crossing) :
    (Finset.univ.filter fun c : D.Crossing => c ∉ x :: vis).card ≤
      (Finset.univ.filter fun c : D.Crossing => c ∉ vis).card := by
  apply Finset.card_le_card
  intro c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
  exact fun h => h.2

/-- Below a partial walk the tree has at most `2 ^ k` leaves, `k` the number of crossings not yet
met: only these can fork. -/
theorem length_skeinTemplateLeavesAux_le (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart) (l : ℕ × ℕ × ℤ × ℕ),
      (skeinTemplateLeavesAux D o ord fuel sp vis tr d l).length ≤
        2 ^ (Finset.univ.filter fun c : D.Crossing => c ∉ vis).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l
    simp [skeinTemplateLeavesAux]
  | succ fuel ih =>
    intro sp vis tr d l
    obtain ⟨t, tm, w, c⟩ := l
    have hgo : ∀ (sp' : List D.Crossing) (d' : D.Dart) (l' : ℕ × ℕ × ℤ × ℕ),
        (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)
          | none => [(l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)]
        else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d' l').length ≤
          2 ^ (Finset.univ.filter fun c : D.Crossing => c ∉ (D.edge d).1 :: vis).card := by
      intro sp' d' l'
      split_ifs
      · split
        · exact ih _ _ _ _ _
        · exact Nat.one_le_two_pow
      · exact ih _ _ _ _ _
    have hmono := Nat.pow_le_pow_right (n := 2) (by norm_num)
      (card_filter_notMem_cons_le D (D.edge d).1 vis)
    rw [skeinTemplateLeavesAux]
    dsimp only
    by_cases h1 : (D.edge d).1 ∈ sp
    · rw [if_pos h1]
      exact (hgo _ _ _).trans hmono
    · rw [if_neg h1]
      by_cases h2 : (D.edge d).1 ∈ vis ∨ D.isOver (D.edge d) = true
      · rw [if_pos h2]
        exact (hgo _ _ _).trans hmono
      · have hx : (D.edge d).1 ∉ vis := fun h => h2 (Or.inl h)
        rw [if_neg h2, List.length_append, ← card_filter_notMem_cons D _ vis hx, pow_succ, mul_two]
        exact add_le_add (hgo _ _ _) (hgo _ _ _)

/-- The decision tree of a diagram with `n` crossings has at most `2 ^ n` leaves. -/
theorem length_skeinTemplateLeaves_le (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    (skeinTemplateLeaves D o ord).length ≤ 2 ^ D.numCrossings := by
  have h0 : (Finset.univ.filter fun c : D.Crossing => c ∉ ([] : List D.Crossing)).card =
      D.numCrossings := by simp
  unfold skeinTemplateLeaves
  split
  · exact (length_skeinTemplateLeavesAux_le D o _ _ _ _ _ _ _).trans (by rw [h0])
  · exact Nat.one_le_two_pow

/-! ### The bound of the walk -/

/-- Every dart is in the lexicographic list. -/
theorem mem_dartList (D : PD) (d : D.Dart) : d ∈ D.dartList := by
  obtain ⟨c, i⟩ := d
  unfold PD.dartList
  rw [List.mem_flatMap]
  refine ⟨c, List.mem_finRange c, ?_⟩
  have : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases this i with rfl | rfl | rfl | rfl <;> simp

/-- The walk starts again as long as an arc is left: whatever the list `ord`, no arc is
forgotten. -/
theorem firstFreeDart_eq_none_iff (D : PD) (o : D.Orientation) (ord tr : List D.Dart) :
    firstFreeDart D o (ord ++ D.dartList) tr = none ↔ ∀ d, o.out d = true → d ∈ tr := by
  unfold firstFreeDart
  rw [List.find?_eq_none]
  constructor
  · intro h d hd
    have := h d (List.mem_append_right _ (mem_dartList D d))
    simpa [hd] using this
  · intro h d _
    by_cases hd : o.out d = true
    · simp [hd, h d hd]
    · simp [hd]

theorem firstFreeDart_eq_some (D : PD) (o : D.Orientation) (ord tr : List D.Dart) (d : D.Dart)
    (h : firstFreeDart D o ord tr = some d) : o.out d = true ∧ d ∉ tr := by
  unfold firstFreeDart at h
  have := List.find?_some h
  simpa using this

/-- The strand that leaves a spliced crossing is directed away from it. -/
theorem out_spliceExit (D : PD) (o : D.Orientation) (e : D.Dart) :
    o.out (spliceExit D o e) = true := by
  unfold spliceExit
  split_ifs with h
  · exact h
  · have h2 := o.out_opp (e.1, e.2 + 1)
    have e3 : D.opp (e.1, e.2 + 1) = (e.1, e.2 - 1) := by
      unfold PD.opp
      congr 1
      ring_nf
      have : ∀ i : ZMod 4, 3 + i = -1 + i := by decide
      exact this _
    rw [e3] at h2
    rw [h2]
    simpa using h

theorem out_opp_edge (D : PD) (o : D.Orientation) (d : D.Dart) (h : o.out d = true) :
    o.out (D.opp (D.edge d)) = true := by
  rw [o.out_opp, o.out_edge, h]
  rfl

/-- Half of the darts are directed away from their crossings: a diagram with `n` crossings has
`2 * n` arcs. -/
theorem card_filter_out (D : PD) (o : D.Orientation) :
    (Finset.univ.filter fun d : D.Dart => o.out d = true).card = 2 * D.numCrossings := by
  have h1 : (Finset.univ.filter fun d : D.Dart => o.out d = true).card =
      (Finset.univ.filter fun d : D.Dart => ¬ o.out d = true).card := by
    refine Finset.card_bij (fun d _ => D.opp d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [o.out_opp, hd]
      simp
    · intro d _ d' _ h
      have : D.opp (D.opp d) = D.opp (D.opp d') := by rw [h]
      simpa [PD.opp, add_assoc, show (2 : ZMod 4) + 2 = 0 from by decide] using this
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨D.opp d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [o.out_opp]
        simpa using hd
      · simp [PD.opp, add_assoc, show (2 : ZMod 4) + 2 = 0 from by decide]
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Dart))
    (fun d : D.Dart => o.out d = true)
  have h3 : (Finset.univ : Finset D.Dart).card = 4 * D.numCrossings := by
    simp [Finset.card_univ, ZMod.card, mul_comm]
  omega

theorem length_le_of_out (D : PD) (o : D.Orientation) (tr : List D.Dart) (h1 : tr.Nodup)
    (h2 : ∀ e ∈ tr, o.out e = true) : tr.length ≤ 2 * D.numCrossings := by
  rw [← card_filter_out D o, ← List.toFinset_card_of_nodup h1]
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h2 e (List.mem_toFinset.mp he)

/-- The bound on the length of the walk is never reached: a walk that has not yet used an arc
twice gives the same leaves with any larger bound. -/
theorem skeinTemplateLeavesAux_add_fuel (D : PD) (o : D.Orientation) (ord : List D.Dart) (k : ℕ) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart) (l : ℕ × ℕ × ℤ × ℕ),
      o.out d = true → d ∉ tr → tr.Nodup → (∀ e ∈ tr, o.out e = true) →
      2 * D.numCrossings ≤ tr.length + fuel →
      skeinTemplateLeavesAux D o ord (fuel + k) sp vis tr d l =
        skeinTemplateLeavesAux D o ord fuel sp vis tr d l := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l hd hdt hn ht hf
    have := length_le_of_out D o (d :: tr) (List.nodup_cons.mpr ⟨hdt, hn⟩) (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ht e he)
    simp only [List.length_cons] at this
    omega
  | succ fuel ih =>
    intro sp vis tr d l hd hdt hn ht hf
    obtain ⟨t, tm, w, c⟩ := l
    have hn' : (d :: tr).Nodup := List.nodup_cons.mpr ⟨hdt, hn⟩
    have ht' : ∀ e ∈ d :: tr, o.out e = true := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ht e he
    have hf' : 2 * D.numCrossings ≤ (d :: tr).length + fuel := by
      simp only [List.length_cons]; omega
    have hgo : ∀ (sp' : List D.Crossing) (d' : D.Dart) (l' : ℕ × ℕ × ℤ × ℕ), o.out d' = true →
        (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord (fuel + k) sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)
          | none => [(l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)]
        else skeinTemplateLeavesAux D o ord (fuel + k) sp' ((D.edge d).1 :: vis) (d :: tr) d' l') =
        (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)
          | none => [(l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)]
        else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d' l') := by
      intro sp' d' l' hd'
      split_ifs with hmem
      · cases hfree : firstFreeDart D o ord (d :: tr) with
        | none => rfl
        | some d'' =>
          obtain ⟨h1, h2⟩ := firstFreeDart_eq_some D o ord (d :: tr) d'' hfree
          exact ih _ _ _ _ _ h1 h2 hn' ht' hf'
      · exact ih _ _ _ _ _ hd' hmem hn' ht' hf'
    have e1 : fuel + 1 + k = (fuel + k) + 1 := by omega
    rw [e1, skeinTemplateLeavesAux, skeinTemplateLeavesAux]
    dsimp only
    by_cases h1 : (D.edge d).1 ∈ sp
    · rw [if_pos h1, if_pos h1]
      exact hgo sp _ (t, tm, w, c) (out_spliceExit D o _)
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (D.edge d).1 ∈ vis ∨ D.isOver (D.edge d) = true
      · rw [if_pos h2, if_pos h2]
        exact hgo sp _ (t, tm, w, c) (out_opp_edge D o d hd)
      · rw [if_neg h2, if_neg h2]
        exact congrArg₂ (· ++ ·)
          (hgo sp _ (t, tm, w - 2 * D.sign o (D.edge d).1, c) (out_opp_edge D o d hd))
          (hgo ((D.edge d).1 :: sp) _
            (t + 1, tm + (if D.sign o (D.edge d).1 = -1 then 1 else 0),
              w - D.sign o (D.edge d).1, c) (out_spliceExit D o _))

/-- The bound `2 * n` on the length of the walk through a diagram with `n` crossings loses no
leaf: any larger bound gives the same decision tree. -/
theorem skeinTemplateLeaves_eq_of_fuel (D : PD) (o : D.Orientation) (ord : List D.Dart) (k : ℕ) :
    skeinTemplateLeaves D o ord =
      match firstFreeDart D o (ord ++ D.dartList) [] with
      | some d =>
        skeinTemplateLeavesAux D o (ord ++ D.dartList) (D.numCrossings + D.numCrossings + k)
          [] [] [] d (0, 0, 0, D.loops)
      | none => [(0, 0, 0, D.loops)] := by
  unfold skeinTemplateLeaves
  cases hfree : firstFreeDart D o (ord ++ D.dartList) [] with
  | none => rfl
  | some d =>
    obtain ⟨h1, h2⟩ := firstFreeDart_eq_some D o _ [] d hfree
    exact (skeinTemplateLeavesAux_add_fuel D o _ k _ _ _ _ _ _ h1 h2 List.nodup_nil
      (by simp) (by simp; omega)).symm

/-- Below a walk that has not yet used an arc twice there is at least one leaf. -/
theorem skeinTemplateLeavesAux_ne_nil (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart) (l : ℕ × ℕ × ℤ × ℕ),
      o.out d = true → d ∉ tr → tr.Nodup → (∀ e ∈ tr, o.out e = true) →
      2 * D.numCrossings ≤ tr.length + fuel →
      skeinTemplateLeavesAux D o ord fuel sp vis tr d l ≠ [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l hd hdt hn ht hf
    have := length_le_of_out D o (d :: tr) (List.nodup_cons.mpr ⟨hdt, hn⟩) (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ht e he)
    simp only [List.length_cons] at this
    omega
  | succ fuel ih =>
    intro sp vis tr d l hd hdt hn ht hf
    obtain ⟨t, tm, w, c⟩ := l
    have hn' : (d :: tr).Nodup := List.nodup_cons.mpr ⟨hdt, hn⟩
    have ht' : ∀ e ∈ d :: tr, o.out e = true := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ht e he
    have hf' : 2 * D.numCrossings ≤ (d :: tr).length + fuel := by
      simp only [List.length_cons]; omega
    have hgo : ∀ (sp' : List D.Crossing) (d' : D.Dart) (l' : ℕ × ℕ × ℤ × ℕ), o.out d' = true →
        (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)
          | none => [(l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)]
        else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d' l') ≠
          [] := by
      intro sp' d' l' hd'
      split_ifs with hmem
      · cases hfree : firstFreeDart D o ord (d :: tr) with
        | none => simp
        | some d'' =>
          obtain ⟨h1, h2⟩ := firstFreeDart_eq_some D o ord (d :: tr) d'' hfree
          exact ih _ _ _ _ _ h1 h2 hn' ht' hf'
      · exact ih _ _ _ _ _ hd' hmem hn' ht' hf'
    rw [skeinTemplateLeavesAux]
    dsimp only
    by_cases h1 : (D.edge d).1 ∈ sp
    · rw [if_pos h1]
      exact hgo sp _ (t, tm, w, c) (out_spliceExit D o _)
    · rw [if_neg h1]
      by_cases h2 : (D.edge d).1 ∈ vis ∨ D.isOver (D.edge d) = true
      · rw [if_pos h2]
        exact hgo sp _ (t, tm, w, c) (out_opp_edge D o d hd)
      · rw [if_neg h2]
        exact fun h => hgo sp _ (t, tm, w - 2 * D.sign o (D.edge d).1, c)
          (out_opp_edge D o d hd) (List.append_eq_nil_iff.mp h).1

/-- The decision tree of every diagram has a leaf. -/
theorem skeinTemplateLeaves_ne_nil (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    skeinTemplateLeaves D o ord ≠ [] := by
  unfold skeinTemplateLeaves
  cases hfree : firstFreeDart D o (ord ++ D.dartList) [] with
  | none => simp
  | some d =>
    obtain ⟨h1, h2⟩ := firstFreeDart_eq_some D o _ [] d hfree
    exact skeinTemplateLeavesAux_ne_nil D o _ _ _ _ _ _ _ h1 h2 List.nodup_nil (by simp)
      (by simp; omega)

/-! ### Values -/

/-- On a diagram without crossings the polynomial is a power of `δ = (a - a⁻¹) * z⁻¹`: one factor
for every circle but one. -/
theorem homflyPT_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0) :
    homflyPT D o = (C (T 1 - T (-1)) * T (-1)) ^ (D.loops - 1) := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_of_numCrossings_eq_zero D o h]
  simp

/-- The unknot has the polynomial `1`. -/
theorem homflyPT_loops_one : homflyPT (loops 1) (loopsO 1) = 1 := by
  rw [homflyPT_of_numCrossings_eq_zero _ _ rfl]
  rfl

/-- The unlink with two components has the polynomial `δ = (a - a⁻¹) * z⁻¹`. -/
theorem homflyPT_loops_two : homflyPT (loops 2) (loopsO 2) = C (T 1 - T (-1)) * T (-1) := by
  rw [homflyPT_of_numCrossings_eq_zero _ _ rfl]
  exact pow_one _

theorem homflyPT_loops (k : ℕ) :
    homflyPT (loops k) (loopsO k) = (C (T 1 - T (-1)) * T (-1)) ^ (k - 1) :=
  homflyPT_of_numCrossings_eq_zero _ _ rfl

/-- The stated value of the diagram without components. -/
theorem homflyPT_loops_zero : homflyPT (loops 0) (loopsO 0) = 1 := by
  rw [homflyPT_loops]
  rfl

theorem homflyPT_kinkPos : homflyPT kinkPos kinkPosO = 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_kinkPos]
  exact sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (by decide)
    (by simp [interp, mono_eq])

/-- The two leaves of the reversed positive kink cancel to `1`: `a⁻² + z * a⁻¹ * δ = 1`. -/
theorem homflyPT_kinkPos_rev : homflyPT kinkPos kinkPosRevO = 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_kinkPos_rev]
  exact sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (by decide)
    (by simp [interp, mono_eq])

/-- The two leaves of the negative kink cancel to `1`: `a² - z * a * δ = 1`. -/
theorem homflyPT_kinkNeg : homflyPT kinkNeg kinkNegO = 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_kinkNeg]
  exact sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (by decide)
    (by simp [interp, mono_eq])

theorem homflyPT_twoCrossingUnknot : homflyPT twoCrossingUnknot twoCrossingUnknotO = 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_twoCrossingUnknot]
  exact sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (by decide)
    (by simp [interp, mono_eq])

/-- Two circles, one on top of the other, have the polynomial `δ` of the unlink. -/
theorem homflyPT_stacked : homflyPT stacked stackedO = C (T 1 - T (-1)) * T (-1) := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_stacked]
  exact sum_terms_eq (m := [(1, -1, 1), (-1, -1, -1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp)
    (by decide) (by simp [interp, mono_eq]; ring)

/-- The Hopf link with linking number `1`: `(a⁻¹ - a⁻³) * z⁻¹ + a⁻¹ * z`. -/
theorem homflyPT_hopf_pos :
    homflyPT hopf hopfPosO = (C (T (-1)) - C (T (-3))) * T (-1) + C (T (-1)) * T 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_hopf_pos]
  exact sum_terms_eq (m := [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)]) (-1) 1 (-1) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [interp, mono_eq]; ring)

/-- The Hopf link with linking number `-1`: `(a³ - a) * z⁻¹ - a * z`. -/
theorem homflyPT_hopf_neg :
    homflyPT hopf hopfNegO = (C (T 3) - C (T 1)) * T (-1) - C (T 1) * T 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_hopf_neg]
  exact sum_terms_eq (m := [(3, -1, 1), (1, -1, -1), (1, 1, -1)]) (-1) 1 (-1) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [interp, mono_eq]; ring)

/-- The right-handed trefoil: `(2 * a⁻² - a⁻⁴) + a⁻² * z²`. -/
theorem homflyPT_trefoilRight :
    homflyPT trefoilRight trefoilRightO = 2 * C (T (-2)) - C (T (-4)) + C (T (-2)) * T 2 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_trefoilRight]
  exact sum_terms_eq (m := [(-2, 0, 2), (-4, 0, -1), (-2, 2, 1)]) (-1) 1 (-1) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [interp, mono_eq]; ring)

/-- Changing one crossing of the trefoil diagram gives a diagram of the unknot. -/
theorem homflyPT_trefoilRight_crossingChange :
    homflyPT (trefoilRight.crossingChange (0 : Fin 3)) trefoilRightChangedO = 1 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_trefoilRight_crossingChange]
  exact sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (by decide)
    (by simp [interp, mono_eq])

/-- The polynomial of a link depends on the orientation: reversing one component of the Hopf link
changes it. -/
theorem homflyPT_hopf_pos_ne_hopf_neg : homflyPT hopf hopfPosO ≠ homflyPT hopf hopfNegO := by
  rw [homflyPT_hopf_pos, homflyPT_hopf_neg]
  exact ne_of_coeffL_ne (m := [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)])
    (m' := [(3, -1, 1), (1, -1, -1), (1, 1, -1)]) 3 (-1)
    (by simp [interp, mono_eq]; ring) (by simp [interp, mono_eq]; ring) (by decide)

/-- The polynomial tells the Hopf link from the unlink on the same arcs. -/
theorem homflyPT_hopf_pos_ne_stacked : homflyPT hopf hopfPosO ≠ homflyPT stacked stackedO := by
  rw [homflyPT_hopf_pos, homflyPT_stacked]
  exact ne_of_coeffL_ne (m := [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)])
    (m' := [(1, -1, 1), (-1, -1, -1)]) (-1) 1
    (by simp [interp, mono_eq]; ring) (by simp [interp, mono_eq]; ring) (by decide)

/-! ### Components without crossings -/

/-- Every leaf below a partial walk has counted at least one component more than the walk. -/
theorem lt_of_mem_skeinTemplateLeavesAux (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart) (l : ℕ × ℕ × ℤ × ℕ),
      ∀ x ∈ skeinTemplateLeavesAux D o ord fuel sp vis tr d l, l.2.2.2 < x.2.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l x hx
    simp [skeinTemplateLeavesAux] at hx
  | succ fuel ih =>
    intro sp vis tr d l x hx
    obtain ⟨t, tm, w, c⟩ := l
    have hgo : ∀ (sp' : List D.Crossing) (d' : D.Dart) (l' : ℕ × ℕ × ℤ × ℕ),
        x ∈ (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)
          | none => [(l'.1, l'.2.1, l'.2.2.1, l'.2.2.2 + 1)]
        else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d' l') →
          l'.2.2.2 < x.2.2.2 := by
      intro sp' d' l' hx
      split_ifs at hx
      · cases hfree : firstFreeDart D o ord (d :: tr) with
        | none =>
          rw [hfree] at hx
          rw [List.mem_singleton.mp hx]
          exact Nat.lt_succ_self _
        | some d'' =>
          rw [hfree] at hx
          exact lt_trans (Nat.lt_succ_self _) (ih _ _ _ _ _ x hx)
      · exact ih _ _ _ _ _ x hx
    rw [skeinTemplateLeavesAux] at hx
    dsimp only at hx
    by_cases h1 : (D.edge d).1 ∈ sp
    · rw [if_pos h1] at hx
      exact hgo sp _ (t, tm, w, c) hx
    · rw [if_neg h1] at hx
      by_cases h2 : (D.edge d).1 ∈ vis ∨ D.isOver (D.edge d) = true
      · rw [if_pos h2] at hx
        exact hgo sp _ (t, tm, w, c) hx
      · rw [if_neg h2] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hgo sp _ (t, tm, w - 2 * D.sign o (D.edge d).1, c) hx
        · exact hgo ((D.edge d).1 :: sp) _
            (t + 1, tm + (if D.sign o (D.edge d).1 = -1 then 1 else 0),
              w - D.sign o (D.edge d).1, c) hx

/-- Every leaf of a diagram that has a crossing or a circle counts at least one component. -/
theorem pos_of_mem_skeinTemplateLeaves (D : PD) (o : D.Orientation) (ord : List D.Dart)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    ∀ x ∈ skeinTemplateLeaves D o ord, 0 < x.2.2.2 := by
  intro x hx
  unfold skeinTemplateLeaves at hx
  cases hfree : firstFreeDart D o (ord ++ D.dartList) [] with
  | some d =>
    rw [hfree] at hx
    exact Nat.zero_lt_of_lt (lt_of_mem_skeinTemplateLeavesAux D o _ _ _ _ _ _ _ x hx)
  | none =>
    rw [hfree] at hx
    rw [List.mem_singleton.mp hx]
    rcases h with h | h
    · exfalso
      have hall := (firstFreeDart_eq_none_iff D o ord []).mp hfree
      have h3 := o.out_opp (⟨0, h⟩, 0)
      cases h0 : o.out (⟨0, h⟩, 0) with
      | true => simpa using hall _ h0
      | false =>
        rw [h0] at h3
        simpa using hall _ h3
    · exact h

/-- A circle added to the diagram is counted by every leaf below a partial walk. -/
theorem skeinTemplateLeavesAux_succ (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart) (t tm : ℕ) (w : ℤ)
      (c : ℕ),
      skeinTemplateLeavesAux D o ord fuel sp vis tr d (t, tm, w, c + 1) =
        (skeinTemplateLeavesAux D o ord fuel sp vis tr d (t, tm, w, c)).map
          fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d t tm w c
    simp [skeinTemplateLeavesAux]
  | succ fuel ih =>
    intro sp vis tr d t tm w c
    have hgo : ∀ (sp' : List D.Crossing) (d' : D.Dart) (t tm : ℕ) (w : ℤ) (c : ℕ),
        (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (t, tm, w, c + 1 + 1)
          | none => [(t, tm, w, c + 1 + 1)]
        else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d'
          (t, tm, w, c + 1)) =
        (if d' ∈ d :: tr then
          match firstFreeDart D o ord (d :: tr) with
          | some d'' =>
            skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d''
              (t, tm, w, c + 1)
          | none => [(t, tm, w, c + 1)]
        else skeinTemplateLeavesAux D o ord fuel sp' ((D.edge d).1 :: vis) (d :: tr) d'
          (t, tm, w, c)).map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 + 1) := by
      intro sp' d' t tm w c
      split_ifs
      · cases firstFreeDart D o ord (d :: tr) with
        | none => rfl
        | some d'' => exact ih _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _
    rw [skeinTemplateLeavesAux, skeinTemplateLeavesAux]
    dsimp only
    by_cases h1 : (D.edge d).1 ∈ sp
    · rw [if_pos h1, if_pos h1]
      exact hgo sp _ t tm w c
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : (D.edge d).1 ∈ vis ∨ D.isOver (D.edge d) = true
      · rw [if_pos h2, if_pos h2]
        exact hgo sp _ t tm w c
      · rw [if_neg h2, if_neg h2, List.map_append]
        exact congrArg₂ (· ++ ·) (hgo sp _ t tm _ c) (hgo ((D.edge d).1 :: sp) _ _ _ _ c)

/-- The leaves below a partial walk do not depend on the number of circles without crossings. -/
theorem skeinTemplateLeavesAux_mk_loops (n : ℕ) (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (hee : ∀ d, edge (edge d) = d) (hen : ∀ d, edge d ≠ d) (isOver : Fin n × ZMod 4 → Bool)
    (hrot : ∀ c i, isOver (c, i + 1) = !isOver (c, i)) [Fact (IsPlanarPairing edge)] (k₁ k₂ : ℕ)
    (o₁ : PD.Orientation ⟨n, edge, hee, hen, isOver, hrot, k₁⟩)
    (o₂ : PD.Orientation ⟨n, edge, hee, hen, isOver, hrot, k₂⟩) (ho : o₁.out = o₂.out)
    (ord : List (Fin n × ZMod 4)) :
    ∀ (fuel : ℕ) (sp vis : List (Fin n)) (tr : List (Fin n × ZMod 4)) (d : Fin n × ZMod 4)
      (l : ℕ × ℕ × ℤ × ℕ),
      skeinTemplateLeavesAux ⟨n, edge, hee, hen, isOver, hrot, k₁⟩ o₁ ord fuel sp vis tr d l =
        skeinTemplateLeavesAux ⟨n, edge, hee, hen, isOver, hrot, k₂⟩ o₂ ord fuel sp vis tr d l := by
  obtain ⟨out, h1, h2, ld⟩ := o₂
  subst ho
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro sp vis tr d l
    obtain ⟨t, tm, w, c⟩ := l
    have e2 : firstFreeDart ⟨n, edge, hee, hen, isOver, hrot, k₁⟩ o₁ ord (d :: tr) =
        firstFreeDart ⟨n, edge, hee, hen, isOver, hrot, k₂⟩ ⟨o₁.out, h1, h2, ld⟩ ord (d :: tr) :=
      rfl
    rw [skeinTemplateLeavesAux, skeinTemplateLeavesAux]
    simp only [ih, e2]
    cases firstFreeDart ⟨n, edge, hee, hen, isOver, hrot, k₂⟩ ⟨o₁.out, h1, h2, ld⟩ ord (d :: tr) <;>
      rfl

/-- A circle added to a diagram is counted by every leaf of its decision tree. -/
theorem skeinTemplateLeaves_addLoop (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation)
    (ho : o'.out = o.out) (ord : List D.Dart) :
    skeinTemplateLeaves D.addLoop o' ord =
      (skeinTemplateLeaves D o ord).map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 + 1) := by
  obtain ⟨n, edge, hee, hen, isOver, hrot, k⟩ := D
  revert o'
  change ∀ o' : PD.Orientation ⟨n, edge, hee, hen, isOver, hrot, k + 1⟩, o'.out = o.out →
    skeinTemplateLeaves ⟨n, edge, hee, hen, isOver, hrot, k + 1⟩ o' ord = _
  intro o' ho
  have hf : firstFreeDart ⟨n, edge, hee, hen, isOver, hrot, k + 1⟩ o'
      (ord ++ PD.dartList ⟨n, edge, hee, hen, isOver, hrot, k + 1⟩) [] =
      firstFreeDart ⟨n, edge, hee, hen, isOver, hrot, k⟩ o
        (ord ++ PD.dartList ⟨n, edge, hee, hen, isOver, hrot, k⟩) [] := by
    obtain ⟨out, h1, h2, ld⟩ := o
    subst ho
    rfl
  unfold skeinTemplateLeaves
  rw [hf]
  cases firstFreeDart ⟨n, edge, hee, hen, isOver, hrot, k⟩ o
      (ord ++ PD.dartList ⟨n, edge, hee, hen, isOver, hrot, k⟩) [] with
  | none => rfl
  | some d =>
    exact (skeinTemplateLeavesAux_mk_loops n edge hee hen isOver hrot (k + 1) k o' o ho _ _ _ _ _ _
      _).trans (skeinTemplateLeavesAux_succ _ o _ _ _ _ _ _ _ _ _ _)

/-- A circle without crossings, added to a diagram that has a crossing or a circle, multiplies
the polynomial by `δ = (a - a⁻¹) * z⁻¹`. -/
theorem homflyPT_addLoop (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation)
    (ho : o'.out = o.out) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    homflyPT D.addLoop o' = C (T 1 - T (-1)) * T (-1) * homflyPT D o := by
  have hpos := pos_of_mem_skeinTemplateLeaves D o [] h
  have e1 : skeinTemplateLeaves D.addLoop o' [] = _ := skeinTemplateLeaves_addLoop D o o' ho []
  unfold homflyPT skeinTemplateSum
  rw [e1, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨t, tm, w, c⟩ := x
  have hc : 0 < c := hpos _ hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [pow_succ]
  ring

/-! ### The skein relation -/

/-- The decision tree reads an orientation only through the directions of the arcs. -/
theorem skeinTemplateLeavesAux_congr_out (D : PD) (o o₂ : D.Orientation) (h : o.out = o₂.out)
    (ord : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List D.Dart) (d : D.Dart) (l : ℕ × ℕ × ℤ × ℕ),
      skeinTemplateLeavesAux D o ord fuel sp vis tr d l =
        skeinTemplateLeavesAux D o₂ ord fuel sp vis tr d l := by
  have hs : ∀ c, D.sign o c = D.sign o₂ c := fun c => by unfold PD.sign; rw [h]
  have hf : ∀ tr, firstFreeDart D o ord tr = firstFreeDart D o₂ ord tr := fun tr => by
    unfold firstFreeDart; rw [h]
  have he : ∀ e, spliceExit D o e = spliceExit D o₂ e := fun e => by unfold spliceExit; rw [h]
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro sp vis tr d l
    obtain ⟨t, tm, w, c⟩ := l
    rw [skeinTemplateLeavesAux, skeinTemplateLeavesAux]
    simp only [hs, hf, he, ih]

theorem skeinTemplateLeaves_congr_out (D : PD) (o o₂ : D.Orientation) (h : o.out = o₂.out)
    (ord : List D.Dart) : skeinTemplateLeaves D o ord = skeinTemplateLeaves D o₂ ord := by
  have hf : ∀ tr, firstFreeDart D o (ord ++ D.dartList) tr =
      firstFreeDart D o₂ (ord ++ D.dartList) tr := fun tr => by
    unfold firstFreeDart; rw [h]
  unfold skeinTemplateLeaves
  rw [hf]
  simp only [skeinTemplateLeavesAux_congr_out D o o₂ h]

/-- The polynomial does not depend on the directions given to the circles without crossings. -/
theorem homflyPT_congr_out (D : PD) (o o₂ : D.Orientation) (h : o.out = o₂.out) :
    homflyPT D o = homflyPT D o₂ := by
  rw [homflyPT, homflyPT, skeinTemplateSum, skeinTemplateSum,
    skeinTemplateLeaves_congr_out D o o₂ h]

/-- The skein relation on every skein triple whose first diagram is the positive kink: the second
is the negative kink and the third consists of two circles, so the relation reads
`a - a⁻¹ = z * δ`. -/
theorem skein_kinkPos (M Z : Σ D : PD, D.Orientation)
    (h : PD.IsSkeinTriple ⟨kinkPos, kinkPosO⟩ M Z) :
    C (T 1) * homflyPT kinkPos kinkPosO - C (T (-1)) * homflyPT M.1 M.2 =
      T 1 * homflyPT Z.1 Z.2 := by
  obtain ⟨c, -, rfl, o', -, rfl⟩ := h
  have hM : ∀ c : Fin 1, normL ((skeinTemplateLeaves (kinkPos.crossingChange c)
      (kinkPosO.crossingChange c) []).flatMap fun l =>
        mulL [(l.2.2.1, (l.1 : ℤ), (-1) ^ l.2.1)]
          (powL [(1, -1, 1), (-1, -1, -1)] (l.2.2.2 - 1))) = normL [(0, 0, 1)] := by decide
  have hZ0 : ∀ c : Fin 1, (kinkPos.resolve c (kinkPos.orientedState kinkPosO c)).numCrossings = 0 ∧
      (kinkPos.resolve c (kinkPos.orientedState kinkPosO c)).loops = 2 := by decide
  have e2 : homflyPT (kinkPos.crossingChange c) (kinkPosO.crossingChange c) = 1 :=
    sum_terms_eq (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (hM c) (by simp [interp, mono_eq])
  have e3 : homflyPT (kinkPos.resolve c (kinkPos.orientedState kinkPosO c)) o' =
      C (T 1 - T (-1)) * T (-1) := by
    rw [homflyPT_of_numCrossings_eq_zero _ o' (hZ0 c).1, (hZ0 c).2]
    exact pow_one _
  refine skein_of_interp (m := [(0, 0, 1)]) (m' := [(0, 0, 1)]) (m'' := [(1, -1, 1), (-1, -1, -1)])
    ?_ ?_ ?_ (by decide)
  · rw [homflyPT_kinkPos]; simp [interp, mono_eq]
  · rw [e2]; simp [interp, mono_eq]
  · rw [e3]; simp [interp, mono_eq]; ring

/-- The orientation that the positive Hopf diagram induces on its smoothing at the crossing `c`. -/
def hopfResolveO (c : Fin 2) : (hopf.resolve c (hopf.orientedState hopfPosO c)).Orientation :=
  ⟨fun x => hopfPosO.out (hopf.resolveDart c (hopf.orientedState hopfPosO c) x), by
    revert c; decide, by revert c; decide, fun _ => true⟩

/-- The skein relation on every skein triple whose first diagram is the positive Hopf diagram:
changing a crossing gives two unlinked circles, smoothing it gives an unknot. -/
theorem skein_hopf_pos (M Z : Σ D : PD, D.Orientation)
    (h : PD.IsSkeinTriple ⟨hopf, hopfPosO⟩ M Z) :
    C (T 1) * homflyPT hopf hopfPosO - C (T (-1)) * homflyPT M.1 M.2 =
      T 1 * homflyPT Z.1 Z.2 := by
  obtain ⟨c, -, rfl, o', ho', rfl⟩ := h
  have hM : ∀ c : Fin 2, normL ((skeinTemplateLeaves (hopf.crossingChange c)
      (hopfPosO.crossingChange c) []).flatMap fun l =>
        mulL [(l.2.2.1, (l.1 : ℤ), (-1) ^ l.2.1)]
          (powL [(1, -1, 1), (-1, -1, -1)] (l.2.2.2 - 1))) =
      normL [(1, -1, 1), (-1, -1, -1)] := by decide
  have hZ : ∀ c : Fin 2, normL ((skeinTemplateLeaves _ (hopfResolveO c) []).flatMap
      fun l => mulL [(l.2.2.1, (l.1 : ℤ), (-1) ^ l.2.1)]
        (powL [(1, -1, 1), (-1, -1, -1)] (l.2.2.2 - 1))) = normL [(0, 0, 1)] := by decide
  have e2 : homflyPT (hopf.crossingChange c) (hopfPosO.crossingChange c) =
      C (T 1 - T (-1)) * T (-1) :=
    sum_terms_eq (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (hM c)
      (by simp [interp, mono_eq]; ring)
  have e3 : homflyPT (hopf.resolve c (hopf.orientedState hopfPosO c)) o' = 1 := by
    rw [homflyPT_congr_out _ o' (hopfResolveO c) (funext ho'.1)]
    exact sum_terms_eq (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (hZ c)
      (by simp [interp, mono_eq])
  refine skein_of_interp (m := [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)])
    (m' := [(1, -1, 1), (-1, -1, -1)]) (m'' := [(0, 0, 1)]) ?_ ?_ ?_ (by decide)
  · rw [homflyPT_hopf_pos]; simp [interp, mono_eq]; ring
  · rw [e2]; simp [interp, mono_eq]; ring
  · rw [e3]; simp [interp, mono_eq]

/-- The orientation that the right-handed trefoil diagram induces on its smoothing at the crossing
`c`. -/
def trefoilResolveO (c : Fin 3) :
    (trefoilRight.resolve c (trefoilRight.orientedState trefoilRightO c)).Orientation :=
  ⟨fun x => trefoilRightO.out
    (trefoilRight.resolveDart c (trefoilRight.orientedState trefoilRightO c) x), by
    revert c; decide, by revert c; decide, fun _ => true⟩

/-- The skein relation on every skein triple whose first diagram is the right-handed trefoil
diagram: changing a crossing gives an unknot, smoothing it gives the positive Hopf link. -/
theorem skein_trefoilRight (M Z : Σ D : PD, D.Orientation)
    (h : PD.IsSkeinTriple ⟨trefoilRight, trefoilRightO⟩ M Z) :
    C (T 1) * homflyPT trefoilRight trefoilRightO - C (T (-1)) * homflyPT M.1 M.2 =
      T 1 * homflyPT Z.1 Z.2 := by
  obtain ⟨c, -, rfl, o', ho', rfl⟩ := h
  have hM : ∀ c : Fin 3, normL ((skeinTemplateLeaves (trefoilRight.crossingChange c)
      (trefoilRightO.crossingChange c) []).flatMap fun l =>
        mulL [(l.2.2.1, (l.1 : ℤ), (-1) ^ l.2.1)]
          (powL [(1, -1, 1), (-1, -1, -1)] (l.2.2.2 - 1))) = normL [(0, 0, 1)] := by decide
  have hZ : ∀ c : Fin 3, normL ((skeinTemplateLeaves _ (trefoilResolveO c) []).flatMap
      fun l => mulL [(l.2.2.1, (l.1 : ℤ), (-1) ^ l.2.1)]
        (powL [(1, -1, 1), (-1, -1, -1)] (l.2.2.2 - 1))) =
      normL [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)] := by decide
  have e2 : homflyPT (trefoilRight.crossingChange c) (trefoilRightO.crossingChange c) = 1 :=
    sum_terms_eq (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (hM c) (by simp [interp, mono_eq])
  have e3 : homflyPT (trefoilRight.resolve c (trefoilRight.orientedState trefoilRightO c)) o' =
      (C (T (-1)) - C (T (-3))) * T (-1) + C (T (-1)) * T 1 := by
    rw [homflyPT_congr_out _ o' (trefoilResolveO c) (funext ho'.1)]
    exact sum_terms_eq (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (hZ c)
      (by simp [interp, mono_eq]; ring)
  refine skein_of_interp (m := [(-2, 0, 2), (-4, 0, -1), (-2, 2, 1)]) (m' := [(0, 0, 1)])
    (m'' := [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)]) ?_ ?_ ?_ (by decide)
  · rw [homflyPT_trefoilRight]; simp [interp, mono_eq]; ring
  · rw [e2]; simp [interp, mono_eq]
  · rw [e3]; simp [interp, mono_eq]; ring

/-! ### The numbering of the arcs -/

/-- The Hopf diagram is planar, and every numbering of its four arcs gives the same sum. -/
theorem skeinTemplateSum_hopf_of_numbering :
    hopf.IsPlanar ∧
      ∀ ord ∈ ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × ZMod 4)).permutations',
        skeinTemplateSum hopf hopfNegO ord = homflyPT hopf hopfNegO := by
  refine ⟨by decide, ?_⟩
  have key : ∀ ord ∈ ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × ZMod 4)).permutations',
      normL ((skeinTemplateLeaves hopf hopfNegO ord).flatMap fun l =>
        mulL [(l.2.2.1, (l.1 : ℤ), (-1) ^ l.2.1)]
          (powL [(1, -1, 1), (-1, -1, -1)] (l.2.2.2 - 1))) =
        normL [(3, -1, 1), (1, -1, -1), (1, 1, -1)] := by decide
  intro ord h
  rw [homflyPT_hopf_neg]
  exact sum_terms_eq (-1) 1 (-1) (-1) (fun c => c - 1) (by simp) (key ord h)
    (by simp [interp, mono_eq]; ring)

/-! ### The HOMFLY-PT relations -/

section Relations

open Template

/-- One step of the walk of the definition is one step of the walk on the system of arcs of the
diagram, which records the arcs walked as arcs and not as darts. -/
theorem skeinTemplateLeavesAux_eq_walk (D : PD) (o : D.Orientation) (L : List D.Dart) :
    ∀ (fuel : ℕ) (sp vis : List D.Crossing) (tr : List (Arc D o)) (d : Arc D o)
      (l : ℕ × ℕ × ℤ × ℕ),
      skeinTemplateLeavesAux D o L fuel sp vis (tr.map Subtype.val) d.1 l =
        walk (netOf D o) (arcList D o L) fuel sp vis tr d l := by
  intro fuel
  induction fuel with
  | zero =>
    intro sp vis tr d l
    rfl
  | succ fuel ih =>
    intro sp vis tr d l
    have go : ∀ (sp' : List D.Crossing) (d' : Arc D o) (l : ℕ × ℕ × ℤ × ℕ), _ =
        contWith (arcList D o L)
          (walk (netOf D o) (arcList D o L) fuel sp' ((D.edge d.1).1 :: vis)) (d :: tr) d' l :=
      fun sp' d' l => contWith_arcList D o L (d :: tr) _
        (skeinTemplateLeavesAux D o L fuel sp' ((D.edge d.1).1 :: vis) (d.1 :: tr.map Subtype.val))
        d' l fun a l' _ => ih sp' _ (d :: tr) a l'
    rw [walk_succ]
    unfold stepWith
    rw [skeinTemplateLeavesAux]
    exact (congrArg₂ (fun a b => if (D.edge d.1).1 ∈ sp then a else b)
      (go sp ((netOf D o).turn d) _)
      (congrArg₂ (fun a b => if (D.edge d.1).1 ∈ vis ∨ D.isOver (D.edge d.1) = true then a else b)
        (go sp ((netOf D o).str d) _)
        (congrArg₂ (· ++ ·) (go sp ((netOf D o).str d) _) (go _ ((netOf D o).turn d) _))))

/-- The decision tree of the definition is the decision tree of the skein-template walk on the
system of arcs of the diagram, about which the general theorems are proved. -/
theorem skeinTemplateLeaves_eq_leaves (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    skeinTemplateLeaves D o ord = Template.leaves D o ord := by
  unfold skeinTemplateLeaves Template.leaves Start
  refine startWith_arcList D o _ [] _ _ _ fun a _ => ?_
  exact (skeinTemplateLeavesAux_eq_walk D o _ _ [] [] [] a _).trans
    (walk_eq_Walk _ _ _ _ _ _ _ _ List.not_mem_nil (by simpa using card_arc_le D o))

/-- The unit `a` of the ring `ℤ[a, a⁻¹][z, z⁻¹]`. -/
noncomputable def aUnit : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
  ⟨C (T 1), C (T (-1)), by rw [← map_mul, ← T_add]; simp, by rw [← map_mul, ← T_add]; simp⟩

/-- **Kauffman's algorithm computes an invariant.**  On a link diagram, for every numbering of
the arcs, the sum of the terms of the leaves of the decision tree is the value that is computed
from the descending diagrams, `Descent.homflyValue`, which satisfies the HOMFLY-PT relations. -/
theorem skeinTemplateSum_eq_homflyValue (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (ord : List D.Dart) :
    skeinTemplateSum D o ord =
      Descent.homflyValue aUnit (T 1) (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ⟨D, o⟩ := by
  rw [skeinTemplateSum, skeinTemplateLeaves_eq_leaves]
  exact sum_leaves_eq_homflyValue rfl D o hD ord

/-- On a link diagram the sum of the terms of the leaves does not depend on the numbering of the
arcs: every numbering gives the polynomial `homflyPT`. -/
theorem skeinTemplateSum_eq_homflyPT (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (ord : List D.Dart) : skeinTemplateSum D o ord = homflyPT D o := by
  rw [homflyPT, skeinTemplateSum_eq_homflyValue D o hD, skeinTemplateSum_eq_homflyValue D o hD]

/-- **The polynomial `homflyPT` satisfies the relations of the HOMFLY-PT polynomial**: it takes
the same value on two link diagrams that differ by a relabelling or by a Reidemeister move, with
any directions of the strands; it is `1` on the round circle; and
`a * P(L₊) - a⁻¹ * P(L₋) = z * P(L₀)` for every skein triple of link diagrams. -/
theorem isHomflyPT_homflyPT : IsHomflyPT aUnit (T 1) fun X => homflyPT X.1 X.2 :=
  isHomflyPT_of_eq_sum_leaves rfl fun X _ => ⟨[], by
    rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_eq_leaves]⟩

/-- **The relations determine the polynomial.**  A function on diagrams that satisfies the
relations of the HOMFLY-PT polynomial with the parameters `a` and `z` takes the value `homflyPT`
on every link diagram with at least one component. -/
theorem eq_homflyPT_of_isHomflyPT
    {P : (Σ D : PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : IsHomflyPT aUnit (T 1) P) (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hne : 0 < D.numCrossings + D.loops) : P ⟨D, o⟩ = homflyPT D o :=
  IsHomflyPT.eq_of_isPlanar (isUnit_T 1).isRegular.left h isHomflyPT_homflyPT D o hD hne

end Relations

/-! ### Evaluation, and the Jones polynomial -/

/-- **The Jones polynomial is a specialisation of the polynomial `homflyPT`.**  Let `x` be a unit
of a commutative ring, standing for `t ^ (1 / 2)`, such that `x - x⁻¹` is a unit `z`.  On every
link diagram with at least one component, the substitution `a = x⁻² = t⁻¹`,
`z = t ^ (1 / 2) - t ^ (-1 / 2)` turns the polynomial `homflyPT` into the Jones polynomial at
`t ^ (1 / 2) = x`. -/
theorem eval₂_homflyPT_eq_eval₂_jones {K : Type*} [CommRing K] (x z : Kˣ)
    (hz : (z : K) = x - ((x⁻¹ : Kˣ) : K)) (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hne : 0 < D.numCrossings + D.loops) :
    eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z (homflyPT D o) =
      eval₂ (Int.castRingHom K) x (jones D o) := by
  have h1 := isHomflyPT_homflyPT.map (eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z)
  have ea : Units.map ((eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z :
      LaurentPolynomial (LaurentPolynomial ℤ) →+* K) :
        LaurentPolynomial (LaurentPolynomial ℤ) →* K) aUnit = (x ^ 2)⁻¹ := by
    ext
    simp [aUnit]
  have ez : eval₂ (eval₂ (Int.castRingHom K) (x ^ 2)⁻¹) z
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) = x - ((x⁻¹ : Kˣ) : K) := by
    rw [← hz]
    simp
  rw [ea, ez] at h1
  have hreg : IsLeftRegular ((x : K) - ((x⁻¹ : Kˣ) : K)) := by
    rw [← hz]
    exact z.isUnit.isRegular.left
  have ej : eval₂ (Int.castRingHom K) x (jones D o) = jonesAt x D o := by
    rw [jones, map_jonesAt]
    congr 1
    ext
    simp
  rw [ej]
  exact IsHomflyPT.eq_of_isPlanar hreg h1 (isHomflyPT_jonesAt x) D o hD hne

/-- The value of the polynomial of the positive Hopf link at `a = 2`, `z = 3`:
`(1 / 2 - 1 / 8) / 3 + 3 / 2 = 13 / 8`. -/
theorem eval₂_homflyPT_hopf_pos :
    eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) (Units.mk0 3 three_ne_zero)
      (homflyPT hopf hopfPosO) = 13 / 8 := by
  rw [homflyPT_hopf_pos]
  simp only [map_add, map_sub, map_mul, eval₂_C, eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]
  norm_num

/-- The unit `2` of `ZMod 101`, standing for `t ^ (1 / 2)`. -/
def sqrtT : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The unit `t ^ (1 / 2) - t ^ (-1 / 2)` of `ZMod 101` for `t ^ (1 / 2) = 2`. -/
def zT : (ZMod 101)ˣ := ⟨sqrtT - (sqrtT⁻¹ : (ZMod 101)ˣ), 68, by decide, by decide⟩

set_option maxRecDepth 100000 in
/-- The same for the positive Hopf link, whose polynomial has a term in `z⁻¹`. -/
theorem eval₂_homflyPT_hopf_pos_eq_jonesAt :
    eval₂ (eval₂ (Int.castRingHom (ZMod 101)) (sqrtT ^ 2)⁻¹) zT (homflyPT hopf hopfPosO) =
      jonesAt sqrtT hopf hopfPosO := by
  rw [homflyPT_hopf_pos]
  simp only [map_add, map_sub, map_mul, eval₂_C, eval₂_T]
  decide

end HomflyPolynomialSanity

end LinkPoly
