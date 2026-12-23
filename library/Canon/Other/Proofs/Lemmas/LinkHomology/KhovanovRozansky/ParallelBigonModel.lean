import Canon.Other.Proofs.Lemmas.Knot.Tangle.ParallelBigon
import Canon.Other.Proofs.Lemmas.LinkHomology.HomotopyTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ModelPresentation
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.InverseLetterModel

/-!
# The complex of a parallel bigon as a stabilised Rouquier complex

The marks of a stack of two crossings of opposite sign are the variables of a two-letter word on
two strands. Its resolutions present the bimodules of the states of the word and the maps at the
crossings are the stabilisations of the entries of the Rouquier complex, up to signs.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.ParallelBigon

open Canon.Lemmas.LinkHomology VirtualTangleDiagram

/-- The marking of a stack with a mark on each middle edge. -/
abbrev marking (p r : Bool) : Marking (stackedBigon p r) :=
  Marking.onInnerEdges (stackedBigon p r)

/-- The variables of a word of two letters on two strands. -/
abbrev Var : Type := Option (Option (Option (Option (Fin 2))))

/-- The variables above the word. -/
abbrev top : Fin 2 → Var := newTop (newTop id (0 : Fin (2 - 1))) (0 : Fin (2 - 1))

/-- The variables below the word. -/
abbrev bottom : Fin 2 → Var := fun q => some (some (some (some q)))

/-- The side and strand of each end. -/
def side (r : Bool) (i : Fin 4) : Fin 2 ⊕ Fin 2 :=
  ![Sum.inl 1, Sum.inl 0, Sum.inr 0, Sum.inr 1] ((halfTurnEnds r).symm i)

/-- The sources of the middle edges, left and right. -/
def middleSlot (p : Bool) (k : Fin 2) : Fin 2 × Fin 4 :=
  (1, if p then ![3, 2] k else ![2, 1] k)

lemma middle_spec (p r : Bool) (k : Fin 2) :
    isSource (stackedBigon p r) (Sum.inl (middleSlot p k)) = true ∧
      ((stackedBigon p r).edge (Sum.inl (middleSlot p k))).isLeft = true := by
  revert p r k; decide +kernel

/-- The middle edges, left and right. -/
def middleMark (p r : Bool) (k : Fin 2) : (marking p r).InternalMark :=
  Sum.inl ⟨⟨Sum.inl (middleSlot p k), (middle_spec p r k).1⟩,
    ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos
      (if_pos (Bool.and_eq_true _ _ ▸ ⟨rfl, (middle_spec p r k).2⟩)).symm⟩⟩

/-- The mark or end of a variable of the word. -/
def place (p r : Bool) : Var → (marking p r).InternalMark ⊕ Fin 4
  | none => Sum.inr (halfTurnEnds r 0)
  | some none => Sum.inr (halfTurnEnds r 1)
  | some (some none) => Sum.inl (middleMark p r 1)
  | some (some (some none)) => Sum.inl (middleMark p r 0)
  | some (some (some (some q))) => Sum.inr (halfTurnEnds r (![2, 3] q))

lemma place_bijective (p r : Bool) : Function.Bijective (place p r) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  revert p r
  set_option synthInstance.maxHeartbeats 400000 in set_option synthInstance.maxSize 1024 in
    decide +kernel

/-- The variables of the word as the marks and ends of the stack. -/
def markEquiv (p r : Bool) : Var ≃ (marking p r).InternalMark ⊕ Fin 4 :=
  Equiv.ofBijective _ (place_bijective p r)

lemma variables_side (p r : Bool) (i : Fin 4) :
    (markEquiv p r).symm (Sum.inr i) = Sum.elim top bottom (side r i) := by
  rw [Equiv.symm_apply_eq]
  show Sum.inr i = place p r _
  revert p r i
  set_option synthInstance.maxHeartbeats 400000 in set_option synthInstance.maxSize 1024 in
    decide +kernel

/-- The corners of the two crossings. -/
def corner : Fin 2 → Fin 4 → Var :=
  ![newCorners (newTop id (0 : Fin (2 - 1))) (0 : Fin (2 - 1)),
    fun k => some (some (newCorners id (0 : Fin (2 - 1)) k))]

lemma cornerVariable_eq (p r : Bool) (c : Fin 2) (k : Fin 4) :
    (marking p r).cornerVariable c k = splitVariables (markEquiv p r) (X (corner c k)) := by
  rw [splitVariables_X]
  show _ = Sum.elim _ _ (place p r (corner c k))
  cases p <;> cases r <;> fin_cases c <;> fin_cases k <;> rfl

lemma arcs_marking (p r : Bool) : (marking p r).arcs = [] :=
  Marking.arcs_onInnerEdges (by revert p r; decide +kernel) (by cases p <;> rfl)

lemma numRows_marking (p r : Bool) : (marking p r).numRows = 4 := by
  show 2 * 2 + (marking p r).arcs.length = 4
  rw [arcs_marking]
  rfl

/-- The relations of a state. -/
abbrev column (a b : Bool) : Fin 4 → MvPolynomial Var ℚ :=
  stepColumn a (newTop id (0 : Fin (2 - 1))) (stepColumn b id Fin.elim0 (0 : Fin (2 - 1)))
    (0 : Fin (2 - 1))

lemma column_row (a b : Bool) (c t : Fin 2) {j : Fin 4} (hj : (j : ℕ) = t + 2 * c) :
    column a b j = localColumn (![a, b] c) (fun k => X (corner c k)) t := by
  have hold : ∀ t, column a b (Fin.succ (Fin.succ t)) =
      localColumn b (fun k => X (corner 1 k)) t := by
    intro t
    rw [column, stepColumn, Fin.cons_succ, Fin.cons_succ]
    refine ((congrArg oldPolys ?_).trans (map_localColumn oldPolys b _ t)).trans
      (congrArg (localColumn b · t) (funext fun k => rename_X _ _))
    fin_cases t <;> rfl
  fin_cases c <;> fin_cases t
  · obtain rfl : j = 0 := Fin.ext hj
    rfl
  · obtain rfl : j = 1 := Fin.ext hj
    rfl
  · obtain rfl : j = 2 := Fin.ext hj
    exact hold 0
  · obtain rfl : j = 3 := Fin.ext hj
    exact hold 1

lemma second_marking (p r : Bool) (s : Finset (Fin 2)) (j : Fin (marking p r).numRows) :
    (marking p r).second s j = splitVariables (markEquiv p r)
      (column (decide (0 ∈ s)) (decide (1 ∈ s)) (j.cast (numRows_marking p r))) := by
  induction j using Fin.addCases with
  | right q => exact (Fin.cast (by rw [arcs_marking]; rfl) q : Fin 0).elim0
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    have h : ∀ (c : Fin 2), localColumn ((![decide (0 ∈ s), decide (1 ∈ s)] : Fin 2 → Bool) c)
        (fun k => (marking p r).cornerVariable c k) t = (if c ∈ s then
          ![(marking p r).cornerVariable c 0 + (marking p r).cornerVariable c 1 -
              (marking p r).cornerVariable c 2 - (marking p r).cornerVariable c 3,
            (marking p r).cornerVariable c 0 * (marking p r).cornerVariable c 1 -
              (marking p r).cornerVariable c 2 * (marking p r).cornerVariable c 3]
        else ![(marking p r).cornerVariable c 0 - (marking p r).cornerVariable c 3,
          (marking p r).cornerVariable c 1 - (marking p r).cornerVariable c 2]) t := by
      intro c
      rw [show (![decide (0 ∈ s), decide (1 ∈ s)] : Fin 2 → Bool) c = decide (c ∈ s) by
        fin_cases c <;> rfl, localColumn]
      by_cases h : c ∈ s
      · rw [if_pos h, decide_eq_true h, if_pos rfl]
      · rw [if_neg h, decide_eq_false h, if_neg Bool.false_ne_true]
    refine ((marking p r).second_row s c t).trans ((h c).symm.trans ?_)
    refine Eq.trans ?_ (congrArg (splitVariables (markEquiv p r))
      (column_row (decide (0 ∈ s)) (decide (1 ∈ s)) c t rfl)).symm
    rw [map_localColumn]
    exact congrArg (fun x => localColumn _ x t) (funext fun k => cornerVariable_eq p r c k)

/-- The word of a stack: the upper letter first. -/
abbrev word (p : Bool) : BraidWord 2 := [((0 : Fin (2 - 1)), p), ((0 : Fin (2 - 1)), !p)]

/-- The sets of wide edges as states of the word. -/
def state (p : Bool) : Finset (Fin 2) ≃ BraidState (word p) where
  toFun s := (decide (0 ∈ s), decide (1 ∈ s), PUnit.unit)
  invFun x := Finset.univ.filter fun c => ![x.1, x.2.1] c
  left_inv := by intro s; revert p s; decide +kernel
  right_inv := by
    rintro ⟨a, b, ⟨⟩⟩
    cases a <;> cases b <;> rfl

lemma offset_eq (n : ℕ) (p r : Bool) (s : Finset (Fin 2)) :
    -(s.card : ℤ) + Marking.quantumShift (stackedBigon p r) n s =
      0 + (if !p || decide (1 ∈ s) then -1 else 1) +
        if p || decide (0 ∈ s) then -1 else 1 := by
  have hs : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by decide
  show -(s.card : ℤ) + ∑ c : Fin 2, (if (![p, !p] c : Bool) then (if c ∈ s then (n : ℤ) else n - 1)
    else (if c ∈ s then -(n : ℤ) else 1 - n)) = _
  rw [Fin.sum_univ_two]
  rcases hs s with rfl | rfl | rfl | rfl <;> cases p <;> simp <;> ring

/-- The model of the bimodule of a state of the word. -/
def model (p a b : Bool) : StateModel Var (stateObj ℚ (word p) (a, b, PUnit.unit)) top bottom 4
    (column a b) (0 + (if !p || b then -1 else 1) + if p || a then -1 else 1) :=
  ((unitModel 2).cons (0 : Fin (2 - 1)) (w := []) (s := PUnit.unit) (!p) b).cons
    (0 : Fin (2 - 1)) p a

/-- The resolutions as presentations of the bimodules of the states. -/
def resolution (n : ℕ) (p r : Bool) (s : Finset (Fin 2)) :
    Presentation (side r) n (boundaryPotential n (arcsPair r r).isInward) :=
  (marking p r).presentation (model p (decide (0 ∈ s)) (decide (1 ∈ s))) n
    (funext (isInward_stackedBigon p r)) s (variables_side p r) (numRows_marking p r)
    (second_marking p r s) (offset_eq n p r s)

/-- The sign of a resolution that turns the signs of the cube into those of the word. -/
def gauge (s : Finset (Fin 2)) : ℤˣ := if s = {1} then -1 else 1

lemma height_eq (p r : Bool) (s : Finset (Fin 2)) :
    Marking.height (stackedBigon p r) s = stateHeight (word p) (state p s) := by
  show (∑ c ∈ s, if (![p, !p] c : Bool) then (-1 : ℤ) else 1) = _
  clear r
  revert p s
  set_option synthInstance.maxHeartbeats 400000 in decide +kernel

lemma stateEntry_outer_mul (b : Bool) (u : MvPolynomial Var ℚ) :
    (stateEntry ℚ (word true) (true, b, PUnit.unit) (false, b, PUnit.unit)).toLinearMap
      ((model true true b).proj u) = (1 : ℤ) • (model true false b).proj (1 * u) := by
  rw [one_smul, one_mul]
  exact StateModel.stateEntry_cons_mul _ _ _

lemma stateEntry_outer_unit (b : Bool) (u : MvPolynomial Var ℚ) :
    (stateEntry ℚ (word false) (false, b, PUnit.unit) (true, b, PUnit.unit)).toLinearMap
      ((model false false b).proj u) =
        (1 : ℤ) • (model false true b).proj ((X (corner 0 0) - X (corner 0 2)) * u) := by
  rw [one_smul]
  exact StateModel.stateEntry_cons_unit _ _ _

lemma stateEntry_inner_mul (a : Bool) (u : MvPolynomial Var ℚ) :
    (stateEntry ℚ (word false) (a, true, PUnit.unit) (a, false, PUnit.unit)).toLinearMap
      ((model false a true).proj u) =
        (if a then 1 else -1 : ℤ) • (model false a false).proj (1 * u) := by
  have h := StateModel.stateEntry_cons (0 : Fin (2 - 1)) false a
    ((unitModel 2).cons (0 : Fin (2 - 1)) (w := []) (s := PUnit.unit) true true)
    ((unitModel 2).cons (0 : Fin (2 - 1)) (w := []) (s := PUnit.unit) true false) 1 1
    (fun v => by rw [one_smul, one_mul]; exact StateModel.stateEntry_cons_mul _ _ _) u
  rw [map_one] at h
  exact h

lemma stateEntry_inner_unit (a : Bool) (u : MvPolynomial Var ℚ) :
    (stateEntry ℚ (word true) (a, false, PUnit.unit) (a, true, PUnit.unit)).toLinearMap
      ((model true a false).proj u) = (if a then 1 else -1 : ℤ) •
        (model true a true).proj ((X (corner 1 0) - X (corner 1 2)) * u) := by
  have h := StateModel.stateEntry_cons (0 : Fin (2 - 1)) true a
    ((unitModel 2).cons (0 : Fin (2 - 1)) (w := []) (s := PUnit.unit) false false)
    ((unitModel 2).cons (0 : Fin (2 - 1)) (w := []) (s := PUnit.unit) false true) 1
    (X (some none) - X (some (some (id (BraidGroup.right (0 : Fin (2 - 1)))))))
    (fun v => by rw [one_smul]; exact StateModel.stateEntry_cons_unit _ _ _) u
  simp only [map_sub, oldPolys, rename_X] at h
  exact h

/-- The scalar at the edge into `t` at the crossing `c`. -/
def edgeScalar (p r : Bool) (t : Finset (Fin 2)) (c : Fin 2) : ℤ :=
  ((gauge (symmDiff t {c}) * gauge t : ℤˣ) : ℤ) * Marking.edgeSign (stackedBigon p r) t c

/-- The polynomial by which the edge into `t` at the crossing `c` multiplies. -/
def edgePolynomial (t : Finset (Fin 2)) (c : Fin 2) : MvPolynomial Var ℚ :=
  if c ∈ t then X (corner c 0) - X (corner c 2) else 1

lemma stateEntry_edge (p r : Bool) (t : Finset (Fin 2)) (c : Fin 2)
    (hc : Marking.EndsAt (stackedBigon p r) t c) (u : MvPolynomial Var ℚ) :
    (stateEntry ℚ (word p) (state p (symmDiff t {c})) (state p t)).toLinearMap
      ((model p (decide (0 ∈ symmDiff t {c})) (decide (1 ∈ symmDiff t {c}))).proj u) =
      edgeScalar p r t c •
        (model p (decide (0 ∈ t)) (decide (1 ∈ t))).proj (edgePolynomial t c * u) := by
  have hc' : c ∈ t ↔ (![p, !p] : Fin 2 → Bool) c = false := hc
  clear hc
  have ht : ∀ t : Finset (Fin 2), t = ∅ ∨ t = {0} ∨ t = {1} ∨ t = {0, 1} := by decide
  fin_cases c <;> rcases ht t with rfl | rfl | rfl | rfl <;> cases p <;>
    first
    | exact absurd hc' (by decide)
    | exact stateEntry_outer_mul _ u
    | exact stateEntry_outer_unit _ u
    | exact stateEntry_inner_mul _ u
    | exact stateEntry_inner_unit _ u

lemma splitVariables_edgePolynomial (p r : Bool) (t : Finset (Fin 2)) (c : Fin 2) :
    splitVariables (markEquiv p r) (edgePolynomial t c) =
      if c ∈ t then (marking p r).cornerVariable c 0 - (marking p r).cornerVariable c 2 else 1 := by
  rw [edgePolynomial]
  split_ifs with h
  · rw [map_sub, ← cornerVariable_eq, ← cornerVariable_eq]
  · rw [map_one]

/-- The decompositions of the Rouquier complex and of the complex of the stack by the resolutions,
with corresponding entries. -/
def matched (n : ℕ) (p r : Bool) :
    MatchedDecomposition Presentation.forget
      (Presentation.stabilisation (side r) n (boundaryPotential n (arcsPair r r).isInward))
      (Marking.height (stackedBigon p r)) (resolution n p r) (rouquierComplex ℚ (word p))
      ((marking p r).cubeComplex n (funext (isInward_stackedBigon p r))) where
  source := ((rouquierDecomposition (k := ℚ) (word p)).reindex (state p)).congrHeight
    (funext fun s => (height_eq p r s).symm)
  target :=
    haveI : IsEmpty (marking p r).MarklessCircle := ⟨fun f => (Fin.cast (by cases p <;> rfl) f.1 :
      Fin 0).elim0⟩
    ((marking p r).cubeStates n (funext (isInward_stackedBigon p r))).twist gauge
  entry_eq s t l h h' := by
    have hEmpty : IsEmpty (marking p r).MarklessCircle :=
      ⟨fun f => (Fin.cast (by cases p <;> rfl) f.1 : Fin 0).elim0⟩
    obtain ⟨c, hc, rfl⟩ : ∃ c, Marking.EndsAt (stackedBigon p r) t c ∧ symmDiff t {c} = s := by
      have hdiff : Marking.height (stackedBigon p r) t = Marking.height
          (stackedBigon p r) s + 1 := by
        rw [h, h']
      have key : ∀ (p : Bool) (s t : Finset (Fin 2)),
          (∑ c ∈ t, if (![p, !p] c : Bool) then (-1 : ℤ) else 1) =
            (∑ c ∈ s, if (![p, !p] c : Bool) then (-1 : ℤ) else 1) + 1 →
          ∃ c, (c ∈ t ↔ (![p, !p] c : Bool) = false) ∧ symmDiff t {c} = s := by
        set_option synthInstance.maxHeartbeats 400000 in decide +kernel
      exact key p s t hdiff
    refine ((StateDecomposition.twist_entry _ _ _ _ _ h h').trans ?_)
    refine (congrArg _ ((marking p r).cubeStates_entry_edge n _ t c hc l h h')).trans ?_
    refine (smul_smul _ _ _).trans ?_
    refine Eq.symm ?_
    set f := (Presentation.forget (side := side r) (n := n)
      (w := boundaryPotential n (arcsPair r r).isInward)).preimage
        (X := resolution n p r (symmDiff t {c})) (Y := resolution n p r t)
        ((((rouquierDecomposition (k := ℚ) (word p)).reindex (state p)).congrHeight
          (funext fun s => (height_eq p r s).symm)).entry (symmDiff t {c}) t l h h') with hf
    refine (marking p r).stabilisation_map_stateEdge (model p _ _) n _ (variables_side p r)
      (numRows_marking p r) (model p _ _) t c hc f (edgeScalar p r t c)
      (edgePolynomial t c) ?_ fun u => ?_
    · exact splitVariables_edgePolynomial p r t c
    · have e : (Presentation.forget (side := side r) (n := n)
          (w := boundaryPotential n (arcsPair r r).isInward)).map f =
            stateEntry ℚ (word p) (state p (symmDiff t {c})) (state p t) := by
        refine ((Presentation.forget (side := side r) (n := n)
          (w := boundaryPotential n (arcsPair r r).isInward)).map_preimage _).trans ?_
        exact rouquierDecomposition_entry (k := ℚ) (word p) (state p (symmDiff t {c})) (state p t)
          l _ _
      exact (congrArg
        (fun g : stateObj ℚ (word p) (state p (symmDiff t {c})) ⟶ stateObj ℚ (word p) (state p t) =>
          GradedBimodule.Hom.toLinearMap g _) e).trans
        (stateEntry_edge p r t c hc u)

end Canon.LinkHomology.KhovanovRozansky.ParallelBigon
