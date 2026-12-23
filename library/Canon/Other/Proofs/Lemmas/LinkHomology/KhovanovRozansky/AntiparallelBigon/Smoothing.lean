import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Arcs
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations

/-!
# The complex of the two strands of an antiparallel bigon pulled apart

The code of two arcs of opposite directions, without marks, has one term, the factorization of
the two arcs.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization VirtualTangleDiagram

variable (ρ : Bool)

/-- The marking of two arcs of opposite directions with no mark inside. -/
abbrev pairMarking : Marking (arcsPair ρ (!ρ)) := Marking.onInnerEdges (arcsPair ρ (!ρ))

/-- The directions at the ends of the two arcs are those of the bigon. -/
lemma isInward_arcsPair : (arcsPair ρ (!ρ)).isInward = inward ρ := by
  funext j
  revert ρ j
  decide +kernel

/-- No edge of the two arcs carries a mark. -/
instance : IsEmpty (pairMarking ρ).InternalMark := by
  rw [← Fintype.card_eq_zero_iff]
  revert ρ
  decide +kernel

/-- The arcs, those of the pairing pulled apart in the other order. -/
lemma arcs_pairMarking : (pairMarking ρ).arcs =
    [(C (X (ends ρ 2)), C (X (ends ρ 1))), (C (X (ends ρ 0)), C (X (ends ρ 3)))] := by
  cases ρ <;> rfl

/-- The rows of the two arcs, exchanged. -/
def pairRows : Fin (pairMarking ρ).numRows ≃ Fin 2 :=
  (finCongr (by
    show 0 * 2 + (pairMarking ρ).arcs.length = 2
    rw [arcs_pairMarking]
    rfl)).trans (Equiv.swap 0 1)

/-- The two arcs in the rows of the pairing pulled apart. -/
lemma get_arcs_pairMarking (q : Fin (pairMarking ρ).arcs.length) :
    (pairMarking ρ).arcs.get q =
      (C (X (ends ρ (heads (pairRows ρ (Fin.natAdd (0 * 2) q))))),
        C (X (ends ρ (tails true (pairRows ρ (Fin.natAdd (0 * 2) q)))))) := by
  have h : ∀ (L : List ((pairMarking ρ).Ring × (pairMarking ρ).Ring)) (hL : L =
      [(C (X (ends ρ 2)), C (X (ends ρ 1))), (C (X (ends ρ 0)), C (X (ends ρ 3)))]) (i : Fin 2),
      L.get (i.cast (hL ▸ rfl)) = (C (X (ends ρ (heads (Equiv.swap 0 1 i)))),
        C (X (ends ρ (tails true (Equiv.swap 0 1 i))))) := by
    rintro L rfl i
    fin_cases i <;> rfl
  refine (h _ (arcs_pairMarking ρ)
    (Fin.cast (congrArg List.length (arcs_pairMarking ρ)) q)).trans ?_
  have e : Equiv.swap (0 : Fin 2) 1 (Fin.cast (congrArg List.length (arcs_pairMarking ρ)) q) =
      pairRows ρ (Fin.natAdd (0 * 2) q) :=
    congrArg (Equiv.swap (0 : Fin 2) 1) (Fin.ext (Nat.zero_add _).symm)
  rw [e]

variable (n : ℕ)

/-- There is no resolution outside degree `0`. -/
lemma isZero_pairMarking (hε : (arcsPair ρ (!ρ)).isInward = inward ρ) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((pairMarking ρ).chainsObj n hε i) :=
  Marking.isZero_chainsObj _ hε ⟨fun x => hi <| x.1.2.symm.trans <|
    Finset.sum_eq_zero fun c _ => (c : Fin 0).elim0⟩

/-- The only resolution. -/
def pairSummand : (pairMarking ρ).Summand n 0 :=
  (⟨∅, Finset.sum_empty⟩, fun f => (f.1 : Fin 0).elim0)

/-- The term in degree `0` is the factorization of the two arcs pulled apart. -/
def pairIso (hε : (arcsPair ρ (!ρ)).isInward = inward ρ) :
    (pairMarking ρ).chains n hε 0 ≅ arcs ρ n true :=
  (pairMarking ρ).chainsIsoSummand hε (pairSummand ρ n)
      (fun _ => Prod.ext (Subtype.ext (Finset.eq_empty_of_forall_notMem
        fun c => (c : Fin 0).elim0)) (funext fun f => (f.1 : Fin 0).elim0)) ≪≫
    koszulRelabelIso (Equiv.equivOfIsEmpty (pairMarking ρ).InternalMark PEmpty) (pairRows ρ)
      (fun r => by
        induction r using Fin.addCases with
        | left q => exact (Fin.cast (Nat.zero_mul 2) q : Fin 0).elim0
        | right q =>
          refine Eq.trans ?_ (congrArg (rename _) (Fin.append_right _ _ q)).symm
          show _ = rename _ (arcPolynomial n ((pairMarking ρ).arcs.get q).1
            ((pairMarking ρ).arcs.get q).2)
          rw [get_arcs_pairMarking, map_arcPolynomial, rename_C, rename_C]
          rfl)
      (fun r => by
        induction r using Fin.addCases with
        | left q => exact (Fin.cast (Nat.zero_mul 2) q : Fin 0).elim0
        | right q =>
          refine Eq.trans ?_ (congrArg (rename _) (Fin.append_right _ _ q)).symm
          show _ = rename _ (((pairMarking ρ).arcs.get q).1 - ((pairMarking ρ).arcs.get q).2)
          rw [get_arcs_pairMarking, map_sub, rename_C, rename_C]
          rfl)
      (fun r => by
        induction r using Fin.addCases with
        | left q => exact (Fin.cast (Nat.zero_mul 2) q : Fin 0).elim0
        | right q => simp [Marking.rowDegree])
      (by rw [Fintype.card_eq_zero_iff.2 ⟨fun f => (f.1 : Fin 0).elim0⟩, Nat.cast_zero])
      (by
        simp [pairSummand, Marking.quantumShift, Marking.circleDegree,
          show (Finset.univ : Finset (Fin (arcsPair ρ (!ρ)).numCrossings)) = ∅ from
            Finset.eq_empty_of_forall_notMem fun c => (c : Fin 0).elim0,
          show (Finset.univ : Finset ((pairMarking ρ).MarklessCircle)) = ∅ from
            Finset.eq_empty_of_forall_notMem fun f => (f.1 : Fin 0).elim0]) ≪≫
    shiftZeroIso _

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
