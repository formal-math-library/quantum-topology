import Canon.Other.Proofs.Lemmas.Knot.Tangle.LocalMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CodeInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkResolution
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Relabelling

/-!
# The first move on codes

The complex of a kink, with its loop on either side and of either sign, is homotopy equivalent to
the complex of the strand moved by `⟨1⟩`.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization VirtualTangleDiagram

namespace KinkMove

variable {k : ℕ}

/-- Whether the loop of a kink is on the left of its crossing, both strands pointing up. -/
def loopOnLeft (s : Fin 4) : Bool := decide (2 ≤ (s : ℕ))

/-- The two ends of a kink as variables. -/
def curl (s : Fin 4) : CurlData (Fin 2) where
  out := X (if loopOnLeft s then 1 else 0)
  inc := X (if loopOnLeft s then 0 else 1)
  out_degree := HasDegree.var _
  inc_degree := HasDegree.var _
  out_ne_inc h := by
    have := X_injective h
    revert this
    cases loopOnLeft s <;> decide

lemma curl_potential (n : ℕ) (s : Fin 4) :
    (curl s).out ^ (n + 1) - (curl s).inc ^ (n + 1) =
      boundaryPotential n (kinkAt s).isInward := by
  fin_cases s <;>
    simp [curl, loopOnLeft, boundaryPotential, Fin.sum_univ_two, kinkAt, ofSlotTable, kinkEnds,
      slotLeaves] <;> ring

/-- The only crossing of a kink. -/
def crossing (s : Fin 4) : Fin (kinkAt s).numCrossings := (0 : Fin 1)

lemma eq_crossing {s : Fin 4} (c : Fin (kinkAt s).numCrossings) : c = crossing s :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The marking of a kink with one mark on its loop. -/
abbrev marking (s : Fin 4) : Marking (kinkAt s) := Marking.onInnerEdges (kinkAt s)

lemma card_internalMark (s : Fin 4) : Fintype.card (marking s).InternalMark = 1 := by
  revert s
  decide +kernel

/-- The mark of a kink as the internal variable. -/
def markEquiv (s : Fin 4) : (marking s).InternalMark ≃ PUnit :=
  (Fintype.equivFinOfCardEq (card_internalMark s)).trans finOneEquiv

lemma rename_cornerVariable (s : Fin 4) (i : Fin 4) :
    rename (markEquiv s) ((marking s).cornerVariable (crossing s) i) =
      (curl s).corners (loopOnLeft s) i := by
  rw [Marking.cornerVariable,
    Marking.rename_slotVariable_onInnerEdges (markEquiv s) (u := PUnit.unit) fun _ => rfl]
  fin_cases s <;> fin_cases i <;> rfl

lemma arcs_marking (s : Fin 4) : (marking s).arcs = [] :=
  Marking.arcs_onInnerEdges (by revert s; decide +kernel) rfl

/-- The two rows of a kink. -/
def rows (s : Fin 4) : Fin (marking s).numRows ≃ Fin 2 :=
  finCongr (by
    show (kinkAt s).numCrossings * 2 + (marking s).arcs.length = 2
    rw [arcs_marking]
    rfl)

lemma rows_row (s : Fin 4) (t : Fin 2) : rows s (PairMap.row (crossing s) t) = t :=
  Fin.ext (by
    show ((PairMap.row (K := (marking s).arcs.length) (crossing s) t : Fin _) : ℕ) = t
    rw [PairMap.row_val]
    simp [crossing])

lemma exists_row (s : Fin 4) (r : Fin (marking s).numRows) :
    ∃ t, r = PairMap.row (crossing s) t :=
  ⟨rows s r, (rows s).injective (rows_row s _).symm⟩

variable {s : Fin 4}

/-- The resolution in a homological degree, with the only state of the circles. -/
def stateSummand {i : ℤ} (t : Finset (Fin (kinkAt s).numCrossings))
    (ht : Marking.height (kinkAt s) t = i) : (marking s).Summand (k + 1) i :=
  (⟨t, ht⟩, fun f => (f.1 : Fin 0).elim0)

lemma eq_stateSummand {i : ℤ} {t : Finset (Fin (kinkAt s).numCrossings)}
    (ht : Marking.height (kinkAt s) t = i)
    (h : ∀ t', Marking.height (kinkAt s) t' = i → t' = t) (y : (marking s).Summand (k + 1) i) :
    y = stateSummand t ht :=
  Prod.ext (Subtype.ext (h _ y.1.2)) (funext fun f => (f.1 : Fin 0).elim0)

lemma state_cases (t : Finset (Fin (kinkAt s).numCrossings)) : t = ∅ ∨ t = {crossing s} :=
  ArcData.finset_fin_one t

lemma height_crossing : Marking.height (kinkAt s) {crossing s} =
    if (kinkAt s).isPositive (crossing s) then -1 else 1 :=
  Finset.sum_singleton _ _

lemma height_empty : Marking.height (kinkAt s) ∅ = 0 := Finset.sum_empty

lemma quantumShift_eq (t : Finset (Fin (kinkAt s).numCrossings)) :
    Marking.quantumShift (kinkAt s) (k + 1) t =
      if (kinkAt s).isPositive (crossing s) then
        (if crossing s ∈ t then ((k + 1 : ℕ) : ℤ) else ((k + 1 : ℕ) : ℤ) - 1)
      else (if crossing s ∈ t then -((k + 1 : ℕ) : ℤ) else 1 - ((k + 1 : ℕ) : ℤ)) :=
  Finset.sum_eq_single (crossing s) (fun c _ hc => absurd (eq_crossing c) hc)
    fun h => absurd (Finset.mem_univ _) h

lemma circleDegree_stateSummand {i : ℤ} (t : Finset (Fin (kinkAt s).numCrossings))
    (ht : Marking.height (kinkAt s) t = i) :
    (marking s).circleDegree (k + 1) (stateSummand (k := k) t ht).2 = 0 :=
  Finset.sum_eq_zero fun f _ => (f.1 : Fin 0).elim0

lemma card_marklessCircle : (Fintype.card (marking s).MarklessCircle : ZMod 2) = 0 := by
  rw [Fintype.card_eq_zero_iff.2 ⟨fun f => (f.1 : Fin 0).elim0⟩, Nat.cast_zero]

variable (s k) in
/-- The arc of a kink. -/
def arc : ArcData (k + 1) (boundaryPotential (k + 1) (kinkAt s).isInward) :=
  (curl s).arc (curl_potential (k + 1) s)

variable {i : ℤ} {o : ℤ}

/-- The smoothed resolution of a kink in the variables of the curl. -/
def smoothSummandIso (ht : Marking.height (kinkAt s) ∅ = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) ∅) :
    (marking s).summand (k + 1) rfl i (stateSummand ∅ ht) ≅
      (curl s).smoothResolution (loopOnLeft s) (curl_potential (k + 1) s) o :=
  koszulRelabelIso (markEquiv s) (rows s)
      (fun r => by
        obtain ⟨t, rfl⟩ := exists_row s r
        rw [rows_row, Marking.first_row, if_neg (by simp [stateSummand])]
        fin_cases t <;> simp [map_arcPolynomial, rename_cornerVariable])
      (fun r => by
        obtain ⟨t, rfl⟩ := exists_row s r
        rw [rows_row, Marking.second_row, if_neg (by simp [stateSummand])]
        fin_cases t <;> simp [rename_cornerVariable])
      (fun r => by
        obtain ⟨t, rfl⟩ := exists_row s r
        rw [Marking.rowDegree_row, if_neg (by simp [stateSummand])])
      card_marklessCircle.symm
      (by
        rw [circleDegree_stateSummand, ho]
        simp [stateSummand]) ≪≫
    shiftZeroIso _

/-- The wide edge of a kink in the variables of the curl. -/
def wideSummandIso (ht : Marking.height (kinkAt s) {crossing s} = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) {crossing s} - 1) :
    (marking s).summand (k + 1) rfl i (stateSummand {crossing s} ht) ≅
      (curl s).wideResolution (loopOnLeft s) (curl_potential (k + 1) s) o :=
  koszulRelabelIso (markEquiv s) (rows s)
      (fun r => by
        obtain ⟨t, rfl⟩ := exists_row s r
        rw [rows_row, Marking.first_row, if_pos (by simp [stateSummand])]
        fin_cases t <;> simp [wideEdgeFirst, wideEdgeSecond, map_powerSumDiffSum,
          map_powerSumDiffProd, rename_cornerVariable])
      (fun r => by
        obtain ⟨t, rfl⟩ := exists_row s r
        rw [rows_row, Marking.second_row, if_pos (by simp [stateSummand])]
        fin_cases t <;> simp [rename_cornerVariable])
      (fun r => by
        obtain ⟨t, rfl⟩ := exists_row s r
        rw [rows_row, Marking.rowDegree_row]
        fin_cases t <;> simp [stateSummand])
      card_marklessCircle.symm
      (by
        rw [circleDegree_stateSummand, ho]
        simp [stateSummand]
        ring) ≪≫
    shiftZeroIso _

/-- The relabelling of the rows and of the mark of a kink. -/
abbrev relabelMap (s : Fin 4) :
    (Finset (Fin (marking s).numRows) → (marking s).Ring) ≃ₗ[MvPolynomial (Fin 2) ℚ]
      (Finset (Fin 2) → OneMarkRing (Fin 2)) :=
  relabel (renameEquiv (MvPolynomial (Fin 2) ℚ) (markEquiv s)) (rows s)

lemma relabelMap_neighbourMap (t : Finset (Fin (kinkAt s).numCrossings))
    (v : Finset (Fin (marking s).numRows) → (marking s).Ring) :
    relabelMap s ((marking s).neighbourMap (k + 1) t (crossing s) v) =
      PairMap.map (N := 1) (K := 0) 0
        (if crossing s ∈ t then
          chiZero (k + 1) ((curl s).corners (loopOnLeft s) 0) ((curl s).corners (loopOnLeft s) 1)
            ((curl s).corners (loopOnLeft s) 2) ((curl s).corners (loopOnLeft s) 3)
        else
          chiOne (k + 1) ((curl s).corners (loopOnLeft s) 0) ((curl s).corners (loopOnLeft s) 1)
            ((curl s).corners (loopOnLeft s) 2) ((curl s).corners (loopOnLeft s) 3))
        (relabelMap s v) := by
  refine (PairMap.map_relabel (N' := 1) (K' := 0)
    (renameEquiv (MvPolynomial (Fin 2) ℚ) (markEquiv s)) (σ := Equiv.refl (Fin 1))
    (e := rows s) (fun c t => by
      obtain rfl := eq_crossing c
      exact (rows_row s t).trans (Fin.ext (by rw [PairMap.row_val]; simp [crossing])))
    (crossing s) (fun p => ?_) v).symm
  ext a b
  by_cases hc : crossing s ∈ t
  · rw [if_pos hc, if_pos hc]
    fin_cases p <;> fin_cases a <;> fin_cases b <;>
      simp [chiZero, map_crossCoeff, rename_cornerVariable]
  · rw [if_neg hc, if_neg hc]
    fin_cases p <;> fin_cases a <;> fin_cases b <;>
      simp [chiOne, map_crossCoeff, rename_cornerVariable]

/-- Between two terms with one resolution each the differential is the map at the crossing. -/
lemma cubeMap_inv_apply {t t' : Finset (Fin (kinkAt s).numCrossings)}
    (ht : Marking.height (kinkAt s) t = i) (hu : ∀ a, Marking.height (kinkAt s) a = i → a = t)
    (ht' : Marking.height (kinkAt s) t' = i + 1)
        (hends : Marking.EndsAt (kinkAt s) t' (crossing s))
    (u : ((marking s).summand (k + 1) rfl i (stateSummand t ht)).Carrier) :
    (marking s).cubeMap (k + 1) rfl i
      (((marking s).chainsIsoSummand rfl (stateSummand t ht) (eq_stateSummand ht hu)).inv.1 u)
      (stateSummand t' ht') = (marking s).neighbourMap (k + 1) t' (crossing s) u := by
  rw [Marking.cubeMap_apply, Finset.sum_eq_single (crossing s)
    (fun c _ hc => absurd (eq_crossing c) hc) (fun h => absurd (Finset.mem_univ _) h)]
  refine (dif_pos hends).trans ?_
  have hsign : Marking.edgeSign (kinkAt s) t' (crossing s) = 1 := by
    simp [Marking.edgeSign, eq_crossing]
  have h₁ : ∀ g : Finset (Fin (marking s).numRows) → (marking s).Ring,
      Marking.edgeSign (kinkAt s) t' (crossing s) • g = g := fun g => by rw [hsign, one_smul]
  refine (h₁ _).trans ?_
  refine congrArg ((marking s).neighbourMap (k + 1) t' (crossing s)) ?_
  refine Eq.trans (congrArg _ (eq_stateSummand ht hu _)) ?_
  exact (marking s).chainsIsoSummand_inv_apply rfl _ _ _

lemma smoothSummandIso_hom_apply (ht : Marking.height (kinkAt s) ∅ = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) ∅)
    (v : Finset (Fin (marking s).numRows) → (marking s).Ring) :
    (smoothSummandIso (k := k) ht ho).hom.1 v = relabelMap s v := rfl

lemma smoothSummandIso_inv_apply (ht : Marking.height (kinkAt s) ∅ = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) ∅)
    (v : Finset (Fin 2) → OneMarkRing (Fin 2)) :
    (smoothSummandIso (k := k) ht ho).inv.1 v = (relabelMap s).symm v := rfl

lemma wideSummandIso_hom_apply (ht : Marking.height (kinkAt s) {crossing s} = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) {crossing s} - 1)
    (v : Finset (Fin (marking s).numRows) → (marking s).Ring) :
    (wideSummandIso (k := k) ht ho).hom.1 v = relabelMap s v := rfl

lemma wideSummandIso_inv_apply (ht : Marking.height (kinkAt s) {crossing s} = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) {crossing s} - 1)
    (v : Finset (Fin 2) → OneMarkRing (Fin 2)) :
    (wideSummandIso (k := k) ht ho).inv.1 v = (relabelMap s).symm v := rfl

/-- The edge to the smoothed resolution between the normal forms. -/
lemma projectionMap_edge_empty {d : ℕ} {o' j : ℤ} (P : Divisor (Fin 2) (k + 1))
    (ht : Marking.height (kinkAt s) {crossing s} = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) {crossing s} - 1)
    (ht' : Marking.height (kinkAt s) ∅ = j)
    (ho' : o' = Marking.quantumShift (kinkAt s) (k + 1) ∅)
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial (Fin 2) ℚ)) :
    ArcData.projectionMap P ((smoothSummandIso ht' ho' ≪≫
        (curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1
      ((marking s).neighbourMap (k + 1) ∅ (crossing s)
        ((wideSummandIso ht ho ≪≫
          (curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o).inv.1
            (ArcData.inclusionMap (Fin 2) d y)))) =
      tupleMap _ (P.mulMatrix
        (C (if loopOnLeft s then (curl s).inc else (curl s).out) - X PUnit.unit) d) y := by
  have e : ∀ u : Finset (Fin 2) → OneMarkRing (Fin 2),
      (wideSummandIso ht ho ≪≫
        (curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o).inv.1 u =
      (relabelMap s).symm
        (((curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s)
            o).inv.1 u) := fun u =>
    Eq.trans (trans_inv_apply (wideSummandIso ht ho)
      ((curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o) u)
          (wideSummandIso_inv_apply ht ho _)
  have e' : ∀ v : Finset (Fin (marking s).numRows) → (marking s).Ring,
      (smoothSummandIso ht' ho' ≪≫
        (curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1 v =
      ((curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1 (relabelMap s v) :=
    fun v => Eq.trans (trans_hom_apply (smoothSummandIso ht' ho')
      ((curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o') v)
      (congrArg (fun u => ((curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1 u)
        (smoothSummandIso_hom_apply ht' ho' v))
  have e₂ : ∀ u : Finset (Fin 2) → OneMarkRing (Fin 2),
      relabelMap s ((relabelMap s).symm u) = u := (relabelMap s).apply_symm_apply
  rw [e, e', relabelMap_neighbourMap, if_neg (Finset.notMem_empty _)]
  refine Eq.trans (congrArg (fun u => ArcData.projectionMap P
    (((curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1
      (PairMap.map (N := 1) (K := 0) 0 (chiOne (k + 1) ((curl s).corners (loopOnLeft s) 0)
        ((curl s).corners (loopOnLeft s) 1) ((curl s).corners (loopOnLeft s) 2)
        ((curl s).corners (loopOnLeft s) 3)) u))) (e₂ _))
    ((curl s).projectionMap_chiOne (loopOnLeft s) (curl_potential (k + 1) s) o o' P y)

/-- The edge to the wide edge between the normal forms. -/
lemma projectionMap_edge_crossing {d : ℕ} {o' j : ℤ} (P : Divisor (Fin 2) k)
    (ht : Marking.height (kinkAt s) ∅ = i)
    (ho : o = Marking.quantumShift (kinkAt s) (k + 1) ∅)
    (ht' : Marking.height (kinkAt s) {crossing s} = j)
    (ho' : o' = Marking.quantumShift (kinkAt s) (k + 1) {crossing s} - 1)
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial (Fin 2) ℚ)) :
    ArcData.projectionMap P ((wideSummandIso ht' ho' ≪≫
        (curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1
      ((marking s).neighbourMap (k + 1) {crossing s} (crossing s)
        ((smoothSummandIso ht ho ≪≫
          (curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o).inv.1
            (ArcData.inclusionMap (Fin 2) d y)))) =
      tupleMap _ (P.mulMatrix (C (C (if loopOnLeft s then -1 else 1))) d) y := by
  have e : ∀ u : Finset (Fin 2) → OneMarkRing (Fin 2),
      (smoothSummandIso ht ho ≪≫
        (curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o).inv.1 u =
      (relabelMap s).symm
        (((curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o).inv.1 u) := fun u =>
    Eq.trans (trans_inv_apply (smoothSummandIso ht ho)
      ((curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o) u)
          (smoothSummandIso_inv_apply ht ho _)
  have e' : ∀ v : Finset (Fin (marking s).numRows) → (marking s).Ring,
      (wideSummandIso ht' ho' ≪≫
        (curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1 v =
      ((curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1
          (relabelMap s v) :=
    fun v => Eq.trans (trans_hom_apply (wideSummandIso ht' ho')
      ((curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o') v)
      (congrArg (fun u => ((curl s).wideResolutionIso (loopOnLeft s)
          (curl_potential (k + 1) s) o').hom.1 u)
        (wideSummandIso_hom_apply ht' ho' v))
  have e₂ : ∀ u : Finset (Fin 2) → OneMarkRing (Fin 2),
      relabelMap s ((relabelMap s).symm u) = u := (relabelMap s).apply_symm_apply
  rw [e, e', relabelMap_neighbourMap, if_pos (Finset.mem_singleton_self _)]
  refine Eq.trans (congrArg (fun u => ArcData.projectionMap P
    (((curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o').hom.1
      (PairMap.map (N := 1) (K := 0) 0 (chiZero (k + 1) ((curl s).corners (loopOnLeft s) 0)
        ((curl s).corners (loopOnLeft s) 1) ((curl s).corners (loopOnLeft s) 2)
        ((curl s).corners (loopOnLeft s) 3)) u))) (e₂ _))
    ((curl s).projectionMap_chiZero (loopOnLeft s) (curl_potential (k + 1) s) o o' P y)

section Presentation

variable {d : ℕ} (P : Divisor (Fin 2) d)

/-- A term with one resolution as copies of the arc. -/
def presentation {t : Finset (Fin (kinkAt s).numCrossings)}
    (ht : Marking.height (kinkAt s) t = i) (hu : ∀ t', Marking.height (kinkAt s) t' = i → t' = t)
    (R : (marking s).summand (k + 1) rfl i (stateSummand t ht) ≅ (arc k s).withDivisor P o) :
    CopiesPresentation (arc k s).factorization 1 (ArcData.copiesShift (k + 1) d o)
      ((marking s).chainsObj (k + 1) rfl i) :=
  (CategoryTheory.Quotient.functor _).mapIso
      ((marking s).chainsIsoSummand rfl (stateSummand t ht) (eq_stateSummand ht hu) ≪≫ R) ≪≫
    (arc k s).divisorIso P o

/-- The differential between two terms with one resolution each has the matrix of multiplication
by `v` if between the normal forms its map multiplies by `v`. -/
lemma cubeComplex_d {d' : ℕ} (P' : Divisor (Fin 2) d') {o' j : ℤ}
    {t t' : Finset (Fin (kinkAt s).numCrossings)} (hij : i + 1 = j)
    (ht : Marking.height (kinkAt s) t = i) (hu : ∀ a, Marking.height (kinkAt s) a = i → a = t)
    (ht' : Marking.height (kinkAt s) t' = j) (hu' : ∀ a, Marking.height (kinkAt s) a = j → a = t')
    (hends : Marking.EndsAt (kinkAt s) t' (crossing s))
    (R : (marking s).summand (k + 1) rfl i (stateSummand t ht) ≅ (arc k s).withDivisor P o)
    (R' : (marking s).summand (k + 1) rfl j (stateSummand t' ht') ≅
      (arc k s).withDivisor P' o')
    {v : OneMarkRing (Fin 2)}
    (hv : ∀ y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial (Fin 2) ℚ),
      ArcData.projectionMap P' (R'.hom.1 ((marking s).neighbourMap (k + 1) t' (crossing s)
        (R.inv.1 (ArcData.inclusionMap (Fin 2) d y)))) = tupleMap _ (P'.mulMatrix v d) y)
    (hdeg : HasShiftDegree (ArcData.copiesShift (k + 1) d o)
      (ArcData.copiesShift (k + 1) d' o') (P'.mulMatrix v d)) :
    ((marking s).cubeComplex (k + 1) rfl).d i j =
      presentedHom (presentation P ht hu R) (presentation P' ht' hu' R') (P'.mulMatrix v d)
        hdeg := by
  subst hij
  simp only [Marking.cubeComplex, CochainComplex.of_d]
  refine (presentedHom_eq_of_map _ _ hdeg
    (ι := (arc k s).inclusion P o ≫
      ((marking s).chainsIsoSummand rfl (stateSummand t ht) (eq_stateSummand ht hu) ≪≫ R).inv)
    (π := ((marking s).chainsIsoSummand rfl (stateSummand t' ht') (eq_stateSummand ht' hu') ≪≫
      R').hom ≫ (arc k s).projection P' o')
    ((CategoryTheory.Quotient.functor _).map_comp _ _).symm
    ((CategoryTheory.Quotient.functor _).map_comp _ _).symm
    (MatrixFactorization.hom_ext (LinearMap.ext fun y => ?_))).symm
  refine (comp_apply _ _ y).trans ((comp_apply _ _ _).trans ((comp_apply _ _ _).trans ?_))
  refine (congrArg ((arc k s).projection P' o').1 (trans_hom_apply _ _ _)).trans ?_
  refine Eq.trans (congrArg (fun u => ((arc k s).projection P' o').1 (R'.hom.1 u)) ?_) (hv y)
  refine ((marking s).chainsIsoSummand_hom_apply rfl _ _ _).trans ?_
  refine Eq.trans (congrArg (fun u => (marking s).cubeMap (k + 1) rfl i u (stateSummand t' ht'))
    ((comp_apply _ _ y).trans (trans_inv_apply _ _ _))) ?_
  exact cubeMap_inv_apply ht hu ht' hends _

end Presentation

variable (k s) in
/-- The marked strand that replaces a kink. -/
abbrev strand : VirtualTangleDiagram 2 := oneStrand ((kinkAt s).isInward 0)

lemma isInward_strand : (strand s).isInward = (kinkAt s).isInward := by
  funext j
  fin_cases j
  exacts [rfl, (isInward_kinkAt_one s).symm]

instance (s : Fin 4) : IsEmpty (Marking.onInnerEdges (strand s)).InternalMark := by
  refine ⟨?_⟩
  rintro (⟨x, m⟩ | ⟨f, -⟩)
  · have h0 : (Marking.onInnerEdges (strand s)).edgeMarks x = 0 := by
      rcases hx : x.1 with y | j
      · exact (y.1 : Fin 0).elim0
      · simp [Marking.onInnerEdges, hx]
    exact (Fin.cast h0 m).elim0
  · exact (f : Fin 0).elim0

lemma quantumShift_strand (t : Finset (Fin (strand s).numCrossings)) :
    Marking.quantumShift (strand s) (k + 1) t = 0 :=
  Finset.sum_eq_zero fun c _ => (c : Fin 0).elim0

lemma circleDegree_strand (e : (Marking.onInnerEdges (strand s)).CircleBasis (k + 1)) :
    (Marking.onInnerEdges (strand s)).circleDegree (k + 1) e = 0 :=
  Finset.sum_eq_zero fun f _ => (f.1 : Fin 0).elim0

lemma arcs_strand (s : Fin 4) :
    (Marking.onInnerEdges (strand s)).arcs = [(C (curl s).out, C (curl s).inc)] := by
  fin_cases s <;> rfl

lemma get_arcs_strand (q : Fin (Marking.onInnerEdges (strand s)).arcs.length) :
    (Marking.onInnerEdges (strand s)).arcs.get q = (C (curl s).out, C (curl s).inc) :=
  (by rw [arcs_strand]; simp :
    ∀ a ∈ (Marking.onInnerEdges (strand s)).arcs, a = (C (curl s).out, C (curl s).inc))
      _ (List.get_mem _ _)

variable (k s) in
/-- The term of the strand, moved by `⟨1⟩`, as one copy of the arc. -/
def strandPresentation :
    CopiesPresentation (arc k s).factorization 1 (fun _ : Fin 1 => (0 : ℤ))
      ((MatrixFactorization.shiftFunctor (k + 1) _ 1 0).obj
        ((Marking.onInnerEdges (strand s)).chainsObj (k + 1) isInward_strand 0)) :=
  (CategoryTheory.Quotient.functor _).mapIso
    (shiftIso
      ((Marking.onInnerEdges (strand s)).chainsIsoSummand isInward_strand
          (⟨∅, Finset.sum_empty⟩, fun f => (f.1 : Fin 0).elim0)
          (fun y => Prod.ext (Subtype.ext (Finset.eq_empty_of_forall_notMem
            fun c => (c : Fin 0).elim0)) (funext fun f => (f.1 : Fin 0).elim0)) ≪≫
        koszulRelabelIso
          (Equiv.equivOfIsEmpty (Marking.onInnerEdges (strand s)).InternalMark PEmpty)
          (finCongr (show (Marking.onInnerEdges (strand s)).numRows = 1 by
            show 0 * 2 + (Marking.onInnerEdges (strand s)).arcs.length = 1
            rw [arcs_strand]; rfl))
          (fun r => by
            induction r using Fin.addCases with
            | left q => exact (Fin.cast (by simp [oneStrand]) q : Fin 0).elim0
            | right q =>
              simp only [Marking.first, Fin.append_right]
              rw [get_arcs_strand]
              simp [arc, CurlData.arc, map_arcPolynomial])
          (fun r => by
            induction r using Fin.addCases with
            | left q => exact (Fin.cast (by simp [oneStrand]) q : Fin 0).elim0
            | right q =>
              simp only [Marking.second, Fin.append_right]
              rw [get_arcs_strand]
              simp [arc, CurlData.arc])
          (fun r => by
            induction r using Fin.addCases with
            | left q => exact (Fin.cast (by simp [oneStrand]) q : Fin 0).elim0
            | right q => simp [Marking.rowDegree])
          (by rw [Fintype.card_eq_zero_iff.2 ⟨fun f => (f.1 : Fin 0).elim0⟩, Nat.cast_zero])
          (by simp [quantumShift_strand, circleDegree_strand]) ≪≫
        shiftZeroIso (arc k s).factorization) 1 0 ≪≫
      (piUniqueIso fun _ : Fin 1 => (arc k s).factorization.shift 1 0).symm)

lemma isZero_strand {i : ℤ} (hi : i ≠ 0) :
    IsZero ((MatrixFactorization.shiftFunctor (k + 1) _ 1 0).obj
      ((Marking.onInnerEdges (strand s)).chainsObj (k + 1) isInward_strand i)) :=
  Functor.map_isZero _ <| Marking.isZero_chainsObj _ _ ⟨fun x => hi <| x.1.2.symm.trans <|
    Finset.sum_eq_zero fun c _ => (c : Fin 0).elim0⟩

/-- The complexes of a kink with the loop marked and of the moved strand are homotopy
equivalent. -/
lemma nonempty_homotopyEquiv (k : ℕ) (s : Fin 4) :
    Nonempty (HomotopyEquiv ((marking s).cubeComplex (k + 1) rfl)
      (((MatrixFactorization.shiftFunctor (k + 1) _ 1 0).mapHomologicalComplex _).obj
        ((Marking.onInnerEdges (strand s)).cubeComplex (k + 1) isInward_strand))) := by
  have hz : ∀ i, (∀ t, Marking.height (kinkAt s) t ≠ i) →
      IsZero ((marking s).chainsObj (k + 1) rfl i) :=
    fun i h => Marking.isZero_chainsObj _ _ ⟨fun x => h _ x.1.2⟩
  have zeroPres : ∀ i, (∀ t, Marking.height (kinkAt s) t ≠ i) → ∀ a : Fin 0 → ℤ,
      Nonempty (CopiesPresentation (arc k s).factorization 1 a
        ((marking s).chainsObj (k + 1) rfl i)) := fun i h a => by
    refine ⟨IsZero.iso (Functor.map_isZero (ObjectProperty.ι _) (hz i h)) ?_⟩
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      show 𝟙 (MatrixFactorization.pi fun i : Fin 0 => (arc k s).factorization.shift 1 (a i)) = 0
        from MatrixFactorization.hom_ext (LinearMap.ext fun v => funext fun i => i.elim0)]
    rfl
  have hend : ∀ i, i ≠ 0 → IsZero ((((MatrixFactorization.shiftFunctor (k + 1) _ 1 0
      ).mapHomologicalComplex _).obj ((Marking.onInnerEdges (strand s)).cubeComplex (k + 1)
        isInward_strand)).X i) := fun i hi => isZero_strand hi
  rcases Bool.eq_false_or_eq_true ((kinkAt s).isPositive (crossing s)) with hp | hp
  · have hh : Marking.height (kinkAt s) {crossing s} = -1 := by rw [height_crossing, hp]; rfl
    have hs : ∀ t, Marking.height (kinkAt s) t ≠ 1 := fun t => by
      rcases state_cases t with rfl | rfl <;> simp [hh, height_empty]
    have hu : ∀ t, Marking.height (kinkAt s) t = -1 → t = {crossing s} := fun t h => by
      rcases state_cases t with rfl | rfl
      · simp [height_empty] at h
      · rfl
    have hu' : ∀ t, Marking.height (kinkAt s) t = 0 → t = ∅ := fun t h => by
      rcases state_cases t with rfl | rfl
      · rfl
      · simp [hh] at h
    obtain ⟨e₂⟩ := zeroPres 1 hs fun i => i.elim0
    let c : MvPolynomial (Fin 2) ℚ := if loopOnLeft s then (curl s).inc else (curl s).out
    have hc : HasDegree c 2 := by
      simp only [c]; split
      exacts [(curl s).inc_degree, (curl s).out_degree]
    let o : ℤ := ((k + 1 : ℕ) : ℤ) - 1
    let T := linearSplitting (a₀ := ArcData.copiesShift (k + 1) (k + 1) o)
      (a₁' := ArcData.copiesShift (k + 1) k o) (a₂' := fun i : Fin 0 => i.elim0)
      (b := fun _ => 0) (CurlData.smoothDivisor (σ := Fin 2) (k + 1)) hc
      (fun i => by simp [ArcData.copiesShift, o]; ring)
      (fun i => by simp [ArcData.copiesShift, o]; ring)
    have h₁ : HasShiftDegree (ArcData.copiesShift (k + 1) k o)
        (ArcData.copiesShift (k + 1) (k + 1) o)
        ((CurlData.smoothDivisor (σ := Fin 2) (k + 1)).mulMatrix (C c - X PUnit.unit) k) :=
      Divisor.hasShiftDegree_mulMatrix _
        ((hasTotalDegree_C_of_forall hc).sub (hasTotalDegree_X _))
        fun j i => by simp [ArcData.copiesShift]; ring
    let R := wideSummandIso (k := k) hh (o := o) (by rw [quantumShift_eq, hp]; simp [o]) ≪≫
      (curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o
    let R' := smoothSummandIso (k := k) height_empty (o := o)
        (by rw [quantumShift_eq, hp]; simp [o]) ≪≫
      (curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o
    refine T.nonempty_homotopyEquiv (e₁ := presentation _ hh hu R)
      (e₀ := presentation _ height_empty hu' R') (e₂ := e₂)
      (fun i h₁ h₀ h₂ => hz i fun t => ?_) hend (strandPresentation k s) h₁
      (hasShiftDegree_zero _ _) (cubeComplex_d _ _ (by norm_num) hh hu height_empty hu' ?_ R R'
        (fun y => ?_) h₁) ((hz 1 hs).eq_of_tgt _ _)
    · rcases state_cases t with rfl | rfl
      · rw [height_empty]; exact Ne.symm h₀
      · rw [hh]; exact Ne.symm h₁
    · simp [Marking.EndsAt, hp]
    · exact projectionMap_edge_empty _ _ _ _ _ y
  · have hh : Marking.height (kinkAt s) {crossing s} = 1 := by rw [height_crossing, hp]; rfl
    have hs : ∀ t, Marking.height (kinkAt s) t ≠ -1 := fun t => by
      rcases state_cases t with rfl | rfl <;> simp [hh, height_empty]
    have hu : ∀ t, Marking.height (kinkAt s) t = 1 → t = {crossing s} := fun t h => by
      rcases state_cases t with rfl | rfl
      · simp [height_empty] at h
      · rfl
    have hu' : ∀ t, Marking.height (kinkAt s) t = 0 → t = ∅ := fun t h => by
      rcases state_cases t with rfl | rfl
      · rfl
      · simp [hh] at h
    obtain ⟨e₁⟩ := zeroPres (-1) hs fun i => i.elim0
    let o : ℤ := 1 - ((k + 1 : ℕ) : ℤ)
    let o' : ℤ := -((k + 1 : ℕ) : ℤ) - 1
    let ε : ℚ := if loopOnLeft s then -1 else 1
    have hε : ε ≠ 0 := by simp only [ε]; split <;> norm_num
    let P := (curl s).wideDivisor k
    let T := scalarSplitting (a₁ := fun i : Fin 0 => i.elim0)
      (a₀ := ArcData.copiesShift (k + 1) (k + 1) o) (a₂ := ArcData.copiesShift (k + 1) k o')
      (b := fun _ => 0) P hε (fun i => by simp [ArcData.copiesShift, o, o']; ring)
      (by simp [ArcData.copiesShift, o]; ring)
    have h₂ : HasShiftDegree (ArcData.copiesShift (k + 1) (k + 1) o)
        (ArcData.copiesShift (k + 1) k o') (P.mulMatrix (C (C ε)) (k + 1)) :=
      Divisor.hasShiftDegree_mulMatrix _ (hasTotalDegree_C ε)
        fun j i => by simp [ArcData.copiesShift, o, o']; ring
    let R := smoothSummandIso (k := k) height_empty (o := o)
        (by rw [quantumShift_eq, hp]; simp [o]) ≪≫
      (curl s).smoothIso (loopOnLeft s) (curl_potential (k + 1) s) o
    let R' := wideSummandIso (k := k) hh (o := o') (by rw [quantumShift_eq, hp]; simp [o']) ≪≫
      (curl s).wideResolutionIso (loopOnLeft s) (curl_potential (k + 1) s) o'
    refine T.nonempty_homotopyEquiv (e₁ := e₁) (e₀ := presentation _ height_empty hu' R)
      (e₂ := presentation _ hh hu R') (fun i h₁ h₀ h₂ => hz i fun t => ?_) hend
      (strandPresentation k s) (hasShiftDegree_zero _ _) h₂ ((hz (-1) hs).eq_of_src _ _)
      (cubeComplex_d _ _ (by norm_num) height_empty hu' hh hu ?_ R R' (fun y => ?_) h₂)
    · rcases state_cases t with rfl | rfl
      · rw [height_empty]; exact Ne.symm h₀
      · rw [hh]; exact Ne.symm h₂
    · simp [Marking.EndsAt, hp]
    · exact projectionMap_edge_crossing _ _ _ _ _ y

end KinkMove

/-- The complexes of a kink and of the strand differ by `⟨1⟩`, for all markings. -/
theorem IsShiftedComplex.kinkAt {n : ℕ} (hn : 0 < n) (s : Fin 4) :
    IsShiftedComplex n (VirtualTangleDiagram.kinkAt s)
      (oneStrand ((VirtualTangleDiagram.kinkAt s).isInward 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro ε hε
  subst hε
  refine ⟨KinkMove.isInward_strand, fun μ μ' => ?_⟩
  obtain ⟨i⟩ := Marking.nonempty_tangleComplex_iso_marking (k + 1) rfl μ (KinkMove.marking s)
  obtain ⟨j⟩ := Marking.nonempty_tangleComplex_iso_marking (k + 1) KinkMove.isInward_strand
    (Marking.onInnerEdges (KinkMove.strand s)) μ'
  obtain ⟨e⟩ := KinkMove.nonempty_homotopyEquiv k s
  exact ⟨i ≪≫ HomotopyCategory.isoOfHomotopyEquiv e ≪≫
    ((MatrixFactorization.shiftFunctor (k + 1) _ 1 0).mapHomotopyCategory _).mapIso j ≪≫
    shiftComplexesCongr (k + 1) _ _ (by simp [VirtualTangleDiagram.kinkAt, ofSlotTable, oneStrand])
      rfl _⟩

end Canon.LinkHomology.KhovanovRozansky
