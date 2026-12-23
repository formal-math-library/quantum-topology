import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.States
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Relabelling

/-!
# The marked code of an antiparallel bigon

With one mark on each of its two sides, the code of a bigon of opposite strands has the
resolutions in normal variables as its resolutions, and their edge maps as its maps at crossings.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization VirtualTangleDiagram

variable (ρ : Bool)

/-- The slots of the normal forms fit a bigon. -/
lemma isBigonShape_normal :
    IsBigonShape true false (if ρ then 3 else 1) (if ρ then 3 else 1) := by
  revert ρ; decide

/-- The code of an antiparallel bigon in normal form; its first crossing is the right-handed one. -/
abbrev bigon : VirtualTangleDiagram 4 :=
  bigonAt true false (if ρ then 3 else 1) (if ρ then 3 else 1) (isBigonShape_normal ρ)

/-- The directions at the ends of the normal form. -/
lemma isInward_bigon : (bigon ρ).isInward = inward ρ := by
  funext j
  revert ρ j
  decide +kernel

/-- The marking of the normal form with a mark on each side. -/
abbrev marking : Marking (bigon ρ) := Marking.onInnerEdges (bigon ρ)

/-- The slots at which the two sides start. -/
def sideSlot (i : Fin 2) : Fin 2 × Fin 4 := (i, if ρ then ![2, 3] i else ![1, 2] i)

/-- The sides start at their slots and end at crossings. -/
lemma side_spec (i : Fin 2) :
    isSource (bigon ρ) (Sum.inl (sideSlot ρ i)) = true ∧
      ((bigon ρ).edge (Sum.inl (sideSlot ρ i))).isLeft = true := by
  revert ρ i; decide +kernel

/-- The marks on the two sides. -/
def sideMark (i : Fin 2) : (marking ρ).InternalMark :=
  Sum.inl ⟨⟨Sum.inl (sideSlot ρ i), (side_spec ρ i).1⟩,
    ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos
      (if_pos (Bool.and_eq_true _ _ ▸ ⟨rfl, (side_spec ρ i).2⟩)).symm⟩⟩

/-- There are no other marks. -/
lemma sideMark_bijective : Function.Bijective (sideMark ρ) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  revert ρ
  set_option synthInstance.maxHeartbeats 400000 in set_option synthInstance.maxSize 1024 in
    decide +kernel

/-- The marks as the variables of the two sides. -/
def markEquiv : (marking ρ).InternalMark ≃ Fin 2 :=
  (Equiv.ofBijective _ (sideMark_bijective ρ)).symm

/-- The mark on a side is its variable. -/
@[simp] lemma markEquiv_sideMark (i : Fin 2) : markEquiv ρ (sideMark ρ i) = i :=
  (Equiv.ofBijective _ (sideMark_bijective ρ)).symm_apply_apply i

/-- The side or the end at each corner. -/
def place (c : Fin 2) : Fin 4 → Fin 2 ⊕ Fin 4 :=
  if ρ then
    ![![.inl 0, .inr 0, .inr 1, .inl 1], ![.inl 1, .inr 2, .inr 3, .inl 0]] c
  else
    ![![.inr 0, .inl 0, .inl 1, .inr 1], ![.inr 2, .inl 1, .inl 0, .inr 3]] c

/-- The corners in normal variables, by their places. -/
lemma corners_eq (c : Fin 2) (k : Fin 4) :
    corners ρ c k = Sum.elim side (endVariable ρ) (place ρ c k) := by
  cases ρ <;> fin_cases c <;> fin_cases k <;> rfl

/-- The corners of the marked code, by their places. -/
lemma cornerVariable_eq (c : Fin 2) (k : Fin 4) :
    (marking ρ).cornerVariable c k =
      Sum.elim (fun i => X (sideMark ρ i)) (fun j => C (X (ends ρ j))) (place ρ c k) := by
  cases ρ <;> fin_cases c <;> fin_cases k <;> rfl

/-- In the variables of the sides the corners of the code are those of the normal form. -/
lemma rename_cornerVariable (c : Fin 2) (k : Fin 4) :
    rename (markEquiv ρ) ((marking ρ).cornerVariable c k) = corners ρ c k := by
  rw [cornerVariable_eq, corners_eq]
  cases place ρ c k <;> simp [side, endVariable]

/-- No arc is left. -/
lemma arcs_marking : (marking ρ).arcs = [] :=
  Marking.arcs_onInnerEdges (by revert ρ; decide +kernel) rfl

/-- The code has no free circle. -/
instance : IsEmpty (marking ρ).MarklessCircle := ⟨fun f => (f.1 : Fin 0).elim0⟩

/-- The four rows. -/
def rows : Fin (marking ρ).numRows ≃ Fin (2 * 2 + 0) :=
  finCongr (by
    show 2 * 2 + (marking ρ).arcs.length = 2 * 2 + 0
    rw [arcs_marking]
    rfl)

/-- Rows keep their crossing and their place at it. -/
lemma rows_row (c t : Fin 2) :
    rows ρ (PairMap.row c t) = (PairMap.row c t : Fin (2 * 2 + 0)) :=
  Fin.ext (by
    show ((PairMap.row (K := (marking ρ).arcs.length) c t : Fin _) : ℕ) = _
    rw [PairMap.row_val, PairMap.row_val])

/-- Every row of the code is at a crossing. -/
lemma exists_row_marking (r : Fin (marking ρ).numRows) : ∃ c t : Fin 2, r = PairMap.row c t := by
  obtain ⟨c, t, h⟩ := exists_row (rows ρ r)
  exact ⟨c, t, (rows ρ).injective (h.trans (rows_row ρ c t).symm)⟩

variable (n : ℕ) (s : Finset (Fin 2))

/-- The first columns agree. -/
lemma first_rows (r : Fin (marking ρ).numRows) :
    first ρ n s (rows ρ r) = rename (markEquiv ρ) ((marking ρ).first n s r) := by
  obtain ⟨c, t, rfl⟩ := exists_row_marking ρ r
  refine (congrArg (first ρ n s) (rows_row ρ c t)).trans ((first_row ρ n s c t).trans
    (Eq.trans ?_ (congrArg (rename (markEquiv ρ)) ((marking ρ).first_row n s c t)).symm))
  exact (Marking.map_crossingFirst (rename (markEquiv ρ)).toRingHom n
    (x := (marking ρ).cornerVariable c) (rename_cornerVariable ρ c) t).symm

/-- The second columns agree. -/
lemma second_rows (r : Fin (marking ρ).numRows) :
    second ρ s (rows ρ r) = rename (markEquiv ρ) ((marking ρ).second s r) := by
  obtain ⟨c, t, rfl⟩ := exists_row_marking ρ r
  refine (congrArg (second ρ s) (rows_row ρ c t)).trans ((second_row ρ s c t).trans
    (Eq.trans ?_ (congrArg (rename (markEquiv ρ)) ((marking ρ).second_row s c t)).symm))
  exact (Marking.map_crossingSecond (rename (markEquiv ρ)).toRingHom
    (x := (marking ρ).cornerVariable c) (rename_cornerVariable ρ c) t).symm

/-- The degrees of the rows agree. -/
lemma rowDegree_rows (r : Fin (marking ρ).numRows) :
    rowDegree n s (rows ρ r) = (marking ρ).rowDegree n s r := by
  obtain ⟨c, t, rfl⟩ := exists_row_marking ρ r
  exact (congrArg (rowDegree n s) (rows_row ρ c t)).trans
    ((rowDegree_row n s c t).trans ((marking ρ).rowDegree_row n s c t).symm)

/-- The shifts of the resolutions agree. -/
lemma offset_eq : offset n s = -(s.card : ℤ) + Marking.quantumShift (bigon ρ) n s := by
  show _ = -(s.card : ℤ) + ∑ c : Fin 2, (if (![true, false] c : Bool) then
    (if c ∈ s then (n : ℤ) else n - 1) else (if c ∈ s then -(n : ℤ) else 1 - n))
  rw [Fin.sum_univ_two]
  rfl

variable (hε : (bigon ρ).isInward = inward ρ)

/-- The chains of the code in normal variables. -/
abbrev normalise :
    (Finset (Fin (marking ρ).numRows) → (marking ρ).Ring) ≃ₗ[MvPolynomial (Fin 4) ℚ]
      (Finset (Fin (2 * 2 + 0)) → Ring) :=
  relabel (renameEquiv (MvPolynomial (Fin 4) ℚ) (markEquiv ρ)) (rows ρ)

/-- A resolution of the code is that resolution in normal variables. -/
def stateIso : (marking ρ).stateFactorization n hε s ≅ state ρ n s :=
  (shiftZeroIso _).symm ≪≫
    koszulRelabelIso (markEquiv ρ) (rows ρ) (first_rows ρ n s) (second_rows ρ s)
      (rowDegree_rows ρ n s) rfl (congrArg (· + 0) (offset_eq ρ n s)) ≪≫
    shiftZeroIso _

/-- In normal variables the maps at the crossings are the edge maps. -/
lemma normalise_neighbourMap (c : Fin 2)
    (v : Finset (Fin (marking ρ).numRows) → (marking ρ).Ring) :
    normalise ρ ((marking ρ).neighbourMap n s c v) = edge ρ n s c (normalise ρ v) := by
  refine (PairMap.map_relabel (σ := Equiv.refl (Fin 2))
    (renameEquiv (MvPolynomial (Fin 4) ℚ) (markEquiv ρ)) (rows_row ρ) c (fun p => ?_) v).symm
  refine Matrix.ext fun a b => ?_
  show _ = rename (markEquiv ρ) ((if c ∈ s then
      chiZero n ((marking ρ).cornerVariable c 0) ((marking ρ).cornerVariable c 1)
        ((marking ρ).cornerVariable c 2) ((marking ρ).cornerVariable c 3)
    else chiOne n ((marking ρ).cornerVariable c 0) ((marking ρ).cornerVariable c 1)
        ((marking ρ).cornerVariable c 2) ((marking ρ).cornerVariable c 3)) p a b)
  by_cases hc : c ∈ s
  · rw [if_pos hc, if_pos hc]
    fin_cases p <;> fin_cases a <;> fin_cases b <;>
      simp [chiZero, map_crossCoeff, rename_cornerVariable]
  · rw [if_neg hc, if_neg hc]
    fin_cases p <;> fin_cases a <;> fin_cases b <;>
      simp [chiOne, map_crossCoeff, rename_cornerVariable]

/-- The edge maps of the code between resolutions in normal variables. -/
def stateEdge (c : Fin 2) (hc : Marking.EndsAt (bigon ρ) s c) :
    state ρ n (symmDiff s {c}) ⟶ state ρ n s :=
  (stateIso ρ n (symmDiff s {c}) hε).inv ≫ (marking ρ).stateEdge n hε s c hc ≫
    (stateIso ρ n s hε).hom

/-- Their values. -/
lemma stateEdge_apply (c : Fin 2) (hc : Marking.EndsAt (bigon ρ) s c)
    (v : Finset (Fin (2 * 2 + 0)) → Ring) :
    (stateEdge ρ n s hε c hc).1 v = edge ρ n s c v :=
  (normalise_neighbourMap ρ n s c ((normalise ρ).symm v)).trans
    (congrArg (edge ρ n s c) ((normalise ρ).apply_symm_apply v))

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
