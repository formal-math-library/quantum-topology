import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CodeInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ParallelBigonModel
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Inverse

/-!
# The second move for parallel strands

Two arcs present the bimodule `R` of the empty word. As `F(σ) ⊗ F(σ⁻¹)` and `F(σ⁻¹) ⊗ F(σ)` are
homotopy equivalent to `R`, stabilisation shows that the complexes of a bigon of parallel strands
and of two arcs agree.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization Canon.Lemmas.LinkHomology VirtualTangleDiagram

namespace ParallelBigon

/-- Two arcs with no mark inside. -/
abbrev pairMarking (r : Bool) : Marking (arcsPair r r) := Marking.onInnerEdges (arcsPair r r)

/-- The variables of two strands, above and below. -/
abbrev PairVar : Type := Option (Option (Fin 2))

/-- The end of a variable of two strands. -/
def pairPlace (r : Bool) : PairVar → (pairMarking r).InternalMark ⊕ Fin 4
  | none => Sum.inr (halfTurnEnds r 0)
  | some none => Sum.inr (halfTurnEnds r 1)
  | some (some q) => Sum.inr (halfTurnEnds r (![2, 3] q))

lemma pairPlace_bijective (r : Bool) : Function.Bijective (pairPlace r) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  revert r
  set_option synthInstance.maxHeartbeats 400000 in set_option synthInstance.maxSize 1024 in
    decide +kernel

/-- The variables of two strands as the ends of the arcs. -/
def pairEquiv (r : Bool) : PairVar ≃ (pairMarking r).InternalMark ⊕ Fin 4 :=
  Equiv.ofBijective _ (pairPlace_bijective r)

lemma pairEquiv_side (r : Bool) (i : Fin 4) :
    (pairEquiv r).symm (Sum.inr i) =
      Sum.elim (newTop id (0 : Fin (2 - 1))) (fun q => some (some q)) (side r i) := by
  rw [Equiv.symm_apply_eq]
  show Sum.inr i = pairPlace r _
  revert r i
  set_option synthInstance.maxHeartbeats 400000 in set_option synthInstance.maxSize 1024 in
    decide +kernel

/-- The relations of two strands. -/
abbrev pairColumn : Fin 2 → MvPolynomial PairVar ℚ :=
  stepColumn false id Fin.elim0 (0 : Fin (2 - 1))

lemma arcs_pairMarking (r : Bool) : (pairMarking r).arcs =
    [(C (X (halfTurnEnds r 1)), C (X (halfTurnEnds r 2))),
      (C (X (halfTurnEnds r 0)), C (X (halfTurnEnds r 3)))] := by
  cases r <;> rfl

lemma numRows_pairMarking (r : Bool) : (pairMarking r).numRows = 2 := by
  show 0 * 2 + (pairMarking r).arcs.length = 2
  rw [arcs_pairMarking]
  rfl

lemma second_pairMarking (r : Bool) (s : Finset (Fin 0)) (j : Fin (pairMarking r).numRows) :
    (pairMarking r).second s j =
      splitVariables (pairEquiv r) (pairColumn (j.cast (numRows_pairMarking r))) := by
  induction j using Fin.addCases with
  | left q => exact (Fin.cast (Nat.zero_mul 2) q : Fin 0).elim0
  | right q =>
    refine (Fin.append_right _ _ q).trans ?_
    have h : ∀ (L : List ((pairMarking r).Ring × (pairMarking r).Ring)) (hL : L =
        [(C (X (halfTurnEnds r 1)), C (X (halfTurnEnds r 2))),
          (C (X (halfTurnEnds r 0)), C (X (halfTurnEnds r 3)))]) (i : Fin 2),
        (L.get (i.cast (hL ▸ rfl))).1 - (L.get (i.cast (hL ▸ rfl))).2 =
          splitVariables (pairEquiv r) (pairColumn i) := by
      rintro L rfl i
      fin_cases i
      · show _ = splitVariables (pairEquiv r) (X (some none) - X (some (some 0)))
        rw [map_sub, splitVariables_X, splitVariables_X]
        rfl
      · show _ = splitVariables (pairEquiv r) (X none - X (some (some 1)))
        rw [map_sub, splitVariables_X, splitVariables_X]
        rfl
    refine (h _ (arcs_pairMarking r)
      (Fin.cast (congrArg List.length (arcs_pairMarking r)) q)).trans ?_
    congr 2
    exact Fin.ext (Nat.zero_add _).symm

/-- The model of `R` at two strands. -/
def pairModel : StateModel PairVar (GradedBimodule.unit ℚ 2) (newTop id (0 : Fin (2 - 1)))
    (fun q => some (some q)) 2 pairColumn 0 :=
  let M := (((unitModel 2).arcs (0 : Fin (2 - 1))).reshift 0).copy
    (show (0 - 1 + 0 - -1 : ℤ) = 0 by norm_num)
  { proj := M.proj
    proj_top := M.proj_top
    proj_bottom := M.proj_bottom
    proj_eq_zero_iff := M.proj_eq_zero_iff
    surjective := M.surjective
    isRegular := M.isRegular
    proj_monomial_mem := fun e => sub_zero (0 + 2 * (e.degree : ℤ)) ▸ M.proj_monomial_mem e }

lemma height_arcsPair (r : Bool) (s : Finset (Fin 0)) : Marking.height (arcsPair r r) s = 0 :=
  Finset.sum_eq_zero fun c _ => (c : Fin 0).elim0

lemma offset_arcsPair (n : ℕ) (r : Bool) (s : Finset (Fin 0)) :
    -(s.card : ℤ) + Marking.quantumShift (arcsPair r r) n s = 0 := by
  rw [Subsingleton.elim s ∅, Finset.card_empty, Nat.cast_zero, neg_zero, zero_add]
  exact Finset.sum_eq_zero fun c _ => (c : Fin 0).elim0

/-- The resolution of two arcs as a presentation of `R`. -/
def pairResolution (n : ℕ) (r : Bool) (s : Finset (Fin 0)) :
    Presentation (side r) n (boundaryPotential n (arcsPair r r).isInward) :=
  (pairMarking r).presentation pairModel n rfl s (pairEquiv_side r) (numRows_pairMarking r)
    (second_pairMarking r s) (offset_arcsPair n r s)

/-- The state of the empty word. -/
def pairState : Finset (Fin 0) ≃ BraidState ([] : BraidWord 2) where
  toFun _ := PUnit.unit
  invFun _ := ∅
  left_inv s := Subsingleton.elim _ s
  right_inv _ := rfl

/-- The complex of two arcs and the complex of the empty word have the same decomposition. -/
def matchedPair (n : ℕ) (r : Bool) :
    MatchedDecomposition Presentation.forget
      (Presentation.stabilisation (side r) n (boundaryPotential n (arcsPair r r).isInward))
      (Marking.height (arcsPair r r)) (pairResolution n r) (rouquierComplex ℚ ([] : BraidWord 2))
      ((pairMarking r).cubeComplex n rfl) where
  source := ((rouquierDecomposition (k := ℚ) ([] : BraidWord 2)).reindex pairState).congrHeight
    (funext fun s => (height_arcsPair r s).symm)
  target :=
    haveI : IsEmpty (pairMarking r).MarklessCircle := ⟨fun f => (f.1 : Fin 0).elim0⟩
    (pairMarking r).cubeStates n rfl
  entry_eq s t l h h' := by
    have h₁ := (height_arcsPair r s).symm.trans h
    have h₂ := (height_arcsPair r t).symm.trans h'
    omega

/-- The two-letter words that cancel. -/
def wordEquiv : ∀ p : Bool, HomotopyEquiv (rouquierComplex ℚ (word p))
    (rouquierComplex ℚ ([] : BraidWord 2))
  | true => positiveNegativeEquiv (0 : Fin (2 - 1)) _
  | false => negativePositiveEquiv (0 : Fin (2 - 1)) _

/-- The complex of a stack is homotopy equivalent to that of two arcs. -/
theorem isShiftedComplex_stackedBigon (n : ℕ) (p r : Bool) :
    IsShiftedComplex n (stackedBigon p r) (arcsPair r r) := by
  intro ε hε
  obtain rfl : (arcsPair r r).isInward = ε :=
    (funext fun j => (isInward_stackedBigon p r j).symm).trans hε
  refine ⟨rfl, fun μ μ' => ?_⟩
  obtain ⟨i⟩ := Marking.nonempty_tangleComplex_iso_marking n hε μ (marking p r)
  obtain ⟨j⟩ := Marking.nonempty_tangleComplex_iso_marking n rfl (pairMarking r) μ'
  have hk : (0 : ZMod 2) = (stackedBigon p r).numCrossings + (arcsPair r r).numCrossings := by
    show (0 : ZMod 2) = ((2 : ℕ) : ZMod 2) + ((0 : ℕ) : ZMod 2)
    decide
  exact ⟨i ≪≫ HomotopyCategory.isoOfHomotopyEquiv
      ((matched n p r).pushEquiv (matchedPair n r) (wordEquiv p)) ≪≫ j ≪≫
    (shiftComplexesZero n _ _ _).symm ≪≫ shiftComplexesCongr n _ _ hk rfl _⟩

end ParallelBigon

/-- The complexes of a bigon of parallel strands and of two arcs differ by no shift, for all
markings. -/
theorem IsShiftedComplex.bigonAt_of_parallel (n : ℕ) {p q : Bool} {s t : Fin 4}
    (h : IsBigonShape p q s t)
    (hpar : (VirtualTangleDiagram.bigonAt p q s t h).isInward 0 =
      (VirtualTangleDiagram.bigonAt p q s t h).isInward 1) :
    IsShiftedComplex n (VirtualTangleDiagram.bigonAt p q s t h)
      (arcsPair ((VirtualTangleDiagram.bigonAt p q s t h).isInward 0)
        ((VirtualTangleDiagram.bigonAt p q s t h).isInward 1)) := by
  obtain ⟨p', r, hiso, hr⟩ := exists_isIso_stackedBigon h hpar
  rw [← hpar, hr]
  exact (IsShiftedComplex.of_isIso n hiso).trans
    (ParallelBigon.isShiftedComplex_stackedBigon n p' r)

end Canon.LinkHomology.KhovanovRozansky
