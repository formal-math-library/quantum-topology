import Canon.Other.Proofs.Lemmas.LinkHomology.HomotopyTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.BraidMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Invariance
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.StateModel

/-!
# The complex of a braid-like code is the stabilised Rouquier complex

For a code whose crossings and strands are those of a positive word, the factorization of each
resolution stabilises the bimodule of the state and the maps at the crossings stabilise the
multiplications. So the complex of the code is matched with a shift of the Rouquier complex.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization Canon.Lemmas.LinkHomology
open Canon.LinkHomology.GradedBimodule (shiftMap)

variable {b r : ℕ}

/-- A labelling of a code by a positive word: its states and resolutions correspond, and variables
of the word sit at all slots and ends with the relations of the word at the crossings. -/
structure WordLabelling (D : VirtualTangleDiagram b) (l : List (Fin (r - 1)))
    (side : Fin b → Fin r ⊕ Fin r) where
  /-- The resolution of each state. -/
  state : BraidState (positiveWord l) ≃ Finset (Fin D.numCrossings)
  /-- The variable at each slot. -/
  slot : Fin D.numCrossings × Fin 4 → WordVar l
  /-- A sign for each state. -/
  sign : BraidState (positiveWord l) → ℤˣ
  numFreeCircles_eq : D.numFreeCircles = 0
  isPositive_eq : ∀ c, D.isPositive c = true
  ends : ∀ i, (D.edge (.inr i)).isLeft = true
  rows_eq : D.numCrossings * 2 = wordRows l
  slot_eq : ∀ y, slot y =
    Sum.elim slot (fun i => Sum.elim (wordTop l) (wordBottom l) (side i)) (D.edge (.inl y))
  bijective : Function.Bijective (Marking.placeVariable numFreeCircles_eq slot
    fun i => Sum.elim (wordTop l) (wordBottom l) (side i))
  rowData_eq : ∀ (st : BraidState (positiveWord l)) (r : Fin (D.numCrossings * 2)),
    wordRowData l st (Fin.cast rows_eq r) = (decide ((finProdFinEquiv.symm r).1 ∈ state st),
      fun k => slot ((finProdFinEquiv.symm r).1, ![2, 1, 0, 3] k), (finProdFinEquiv.symm r).2)
  height_eq : ∀ st, Marking.height D (state st) = stateHeight (positiveWord l) st - l.length
  entry_sign : ∀ s t, stateHeight (positiveWord l) t = stateHeight (positiveWord l) s + 1 →
    (∃ c, Marking.EndsAt D (state t) c ∧ symmDiff (state t) {c} = state s ∧
      ((sign s * sign t : ℤˣ) : ℤ) * Marking.edgeSign D (state t) c =
        ((l.length : ℤ).negOnePow : ℤ) * stateCoeff l s t) ∨
    (∀ c, Marking.EndsAt D (state t) c → symmDiff (state t) {c} ≠ state s) ∧ stateCoeff l s t = 0

namespace WordLabelling

variable {D : VirtualTangleDiagram b} {l : List (Fin (r - 1))} {side : Fin b → Fin r ⊕ Fin r}
  (W : WordLabelling D l side) (n : ℕ) {ε : Fin b → Bool} (hε : D.isInward = ε)

/-- The variables of the word as the marks and ends of the code. -/
def variableEquiv : WordVar l ≃ (Marking.onInnerEdges D).InternalMark ⊕ Fin b :=
  Marking.placeEquiv W.bijective

include W in
lemma numRows_eq : (Marking.onInnerEdges D).numRows = wordRows l := by
  rw [Marking.numRows, Marking.arcs_onInnerEdges W.ends W.numFreeCircles_eq, List.length_nil,
    Nat.add_zero, W.rows_eq]

include W in
lemma isEmpty_marklessCircle : IsEmpty (Marking.onInnerEdges D).MarklessCircle :=
  ⟨fun f => (Fin.cast W.numFreeCircles_eq f.1).elim0⟩

/-- The second column of a resolution is the column of its state. -/
lemma second_eq (st : BraidState (positiveWord l)) {a : Finset (Fin D.numCrossings)}
    (ha : W.state st = a) (i : Fin (Marking.onInnerEdges D).numRows) :
    (Marking.onInnerEdges D).second a i =
      splitVariables W.variableEquiv (wordColumn l st (Fin.cast W.numRows_eq i)) := by
  subst ha
  induction i using Fin.addCases with
  | right j =>
    exact (Fin.cast (by rw [Marking.arcs_onInnerEdges W.ends W.numFreeCircles_eq, List.length_nil])
      j : Fin 0).elim0
  | left i =>
    have hc : Fin.cast W.numRows_eq (Fin.castAdd _ i) = Fin.cast W.rows_eq i := Fin.ext rfl
    rw [hc, wordColumn_eq, W.rowData_eq, map_localColumn, Marking.second, Fin.append_left]
    simp only [variableEquiv, Marking.cornerVariable, W.isPositive_eq, if_true,
      ← Marking.slotVariable_eq_splitVariables W.bijective W.slot_eq, localColumn]
    by_cases h : (finProdFinEquiv.symm i).1 ∈ W.state st <;> simp

include W in
lemma quantumShift_eq (a : Finset (Fin D.numCrossings)) :
    -(a.card : ℤ) + Marking.quantumShift D n a = -(l.length : ℤ) + n * l.length := by
  have hN : D.numCrossings = l.length := by
    have : ∀ l : List (Fin (r - 1)), wordRows l = l.length * 2 := fun l => by
      induction l with
      | nil => rfl
      | cons _ l ih => show wordRows l + 1 + 1 = _; rw [ih, List.length_cons]; ring
    have := this l ▸ W.rows_eq
    omega
  have h : ∀ c, (if D.isPositive c then (if c ∈ a then (n : ℤ) else n - 1)
      else (if c ∈ a then -(n : ℤ) else 1 - n)) = (n - 1) + if c ∈ a then 1 else 0 := fun c => by
    rw [if_pos (W.isPositive_eq c)]
    split <;> ring
  rw [Marking.quantumShift, Finset.sum_congr rfl fun c _ => h c, Finset.sum_add_distrib]
  simp [hN]
  ring

/-- The model of a state, in the quantum degrees of its resolution. -/
def model (st : BraidState (positiveWord l)) :
    StateModel (WordVar l) ((stateObj ℚ (positiveWord l) st).shift (n * l.length : ℤ)) (wordTop l)
      (wordBottom l) (wordRows l) (wordColumn l st) (-(l.length : ℤ) + n * l.length) :=
  (wordModel l st).shift _

/-- The factorization of a resolution presents the bimodule of its state. -/
def presentation (st : BraidState (positiveWord l)) (a : Finset (Fin D.numCrossings))
    (ha : W.state st = a) : Presentation side n (boundaryPotential n ε) :=
  (Marking.onInnerEdges D).presentation (model n st) n hε a (e := W.variableEquiv)
    (fun _ => rfl) W.numRows_eq (W.second_eq st ha) (W.quantumShift_eq n a)

/-- A complex of bimodules in degrees lowered by `N` and in quantum degrees raised by `n N`. -/
def loweredComplex (N : ℕ) (X : CochainComplex (GradedBimodule ℚ r) ℤ) :
    CochainComplex (GradedBimodule ℚ r) ℤ :=
  (CategoryTheory.shiftFunctor _ (N : ℤ)).obj
    (((GradedBimodule.shiftFunctor (n * N : ℤ)).mapHomologicalComplex _).obj X)

/-- The Rouquier complex decomposed by states. -/
def source : StateDecomposition (loweredComplex n l.length (rouquierComplex ℚ (positiveWord l)))
    (fun st => stateHeight (positiveWord l) st - l.length)
    fun st => Presentation.forget.obj (W.presentation n hε st (W.state st) rfl) :=
  ((rouquierDecomposition (positiveWord l)).map
    (GradedBimodule.shiftFunctor (n * l.length : ℤ))).shiftDegree l.length

/-- The complex of the code decomposed by states, with signs. -/
def target : StateDecomposition ((Marking.onInnerEdges D).cubeComplex n hε)
    (fun st => stateHeight (positiveWord l) st - l.length)
    fun st => (Presentation.stabilisation side n (boundaryPotential n ε)).obj
      (W.presentation n hε st (W.state st) rfl) :=
  haveI := W.isEmpty_marklessCircle
  ((((Marking.onInnerEdges D).cubeStates n hε).reindex W.state).congrHeight
      (funext W.height_eq)).twist
    W.sign

lemma source_entry_apply (s t : BraidState (positiveWord l)) (m : ℤ)
    (h : stateHeight (positiveWord l) s - l.length = m)
    (h' : stateHeight (positiveWord l) t - l.length = m + 1) (u : MvPolynomial (WordVar l) ℚ) :
    GradedBimodule.Hom.toLinearMap ((W.source n hε).entry s t m h h') ((model n s).proj u) =
      (((l.length : ℤ).negOnePow : ℤ) * stateCoeff l s t) • (model n t).proj u := by
  have e₁ := (((rouquierDecomposition (k := ℚ) (positiveWord l)).map
    (GradedBimodule.shiftFunctor (n * l.length : ℤ))).shiftDegree_entry l.length s t m h h')
  rw [StateDecomposition.map_entry, rouquierDecomposition_entry, Units.smul_def] at e₁
  refine (LinearMap.congr_fun (congrArg GradedBimodule.Hom.toLinearMap e₁)
    ((model n s).proj u)).trans ?_
  show ((l.length : ℤ).negOnePow : ℤ) •
    (stateEntry ℚ (positiveWord l) s t).toLinearMap ((wordModel l s).proj u) = _
  rw [stateEntry_proj, smul_smul]
  rfl

/-- The entry between two resolutions that differ at one crossing. -/
lemma cubeStates_entry_eq [IsEmpty (Marking.onInnerEdges D).MarklessCircle]
    (t a : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (hc : Marking.EndsAt D t c) (h : a = symmDiff t {c}) (m : ℤ) (ha : Marking.height D a = m)
    (ht : Marking.height D t = m + 1) :
    ((Marking.onInnerEdges D).cubeStates n hε).entry a t m ha ht = Marking.edgeSign D t c •
      HMF.mapOfHom ((Marking.onInnerEdges D).stateFactorization_hasFiniteCohomology n hε a)
        ((Marking.onInnerEdges D).stateFactorization_hasFiniteCohomology n hε t)
        (eqToHom (congrArg ((Marking.onInnerEdges D).stateFactorization n hε) h) ≫
          (Marking.onInnerEdges D).stateEdge n hε t c hc) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact (Marking.onInnerEdges D).cubeStates_entry_edge n hε t c hc m ha ht

/-- A multiple of the map at a crossing represents the map of bimodules that is that multiple of
the identity on representatives. -/
lemma stabilisation_map_stateEdge (s t : BraidState (positiveWord l)) (c : Fin D.numCrossings)
    (hc : Marking.EndsAt D (W.state t) c) (a : Finset (Fin D.numCrossings)) (ha : W.state s = a)
    (h : a = symmDiff (W.state t) {c})
    (f : W.presentation n hε s a ha ⟶ W.presentation n hε t (W.state t) rfl) (k : ℤ)
    (hf : ∀ u, GradedBimodule.Hom.toLinearMap f ((model n s).proj u) =
      k • (model n t).proj u) :
    (Presentation.stabilisation side n (boundaryPotential n ε)).map f =
      k • HMF.mapOfHom ((Marking.onInnerEdges D).stateFactorization_hasFiniteCohomology n hε a)
        ((Marking.onInnerEdges D).stateFactorization_hasFiniteCohomology n hε (W.state t))
        (eqToHom (congrArg ((Marking.onInnerEdges D).stateFactorization n hε) h) ≫
          (Marking.onInnerEdges D).stateEdge n hε (W.state t) c hc) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  have hcs : c ∉ W.state t := fun hm => by simpa [W.isPositive_eq c] using hc.1 hm
  refine (Marking.onInnerEdges D).stabilisation_map_stateEdge (model n s) n hε (fun _ => rfl)
    W.numRows_eq (model n t) (W.state t) c hc f k 1 ?_ fun u => ?_
  · rw [map_one, if_neg hcs]
  · exact (hf u).trans (by rw [one_mul])

/-- The two complexes have matched decompositions. -/
def matched : MatchedDecomposition (Presentation.forget (side := side) (n := n)
      (w := boundaryPotential n ε)) (Presentation.stabilisation side n (boundaryPotential n ε))
    (fun st => stateHeight (positiveWord l) st - l.length)
    (fun st => W.presentation n hε st (W.state st) rfl)
    (loweredComplex n l.length (rouquierComplex ℚ (positiveWord l)))
        ((Marking.onInnerEdges D).cubeComplex n hε) where
  source := W.source n hε
  target := W.target n hε
  entry_eq s t m h h' := by
    have := W.isEmpty_marklessCircle
    obtain ⟨f, hf⟩ := (Presentation.forget (side := side) (n := n)
      (w := boundaryPotential n ε)).map_surjective ((W.source n hε).entry s t m h h')
    rw [← hf, Functor.preimage_map]
    have hval : ∀ u, GradedBimodule.Hom.toLinearMap f ((model n s).proj u) =
        (((l.length : ℤ).negOnePow : ℤ) * stateCoeff l s t) • (model n t).proj u := fun u => by
      rw [show f = (W.source n hε).entry s t m h h' from hf]
      exact W.source_entry_apply n hε s t m h h' u
    refine (StateDecomposition.twist_entry _ W.sign s t m h h').trans ?_
    show ((W.sign s * W.sign t : ℤˣ) : ℤ) • ((Marking.onInnerEdges D).cubeStates n hε).entry
      (W.state s) (W.state t) m ((W.height_eq s).trans h) ((W.height_eq t).trans h') = _
    rcases W.entry_sign s t (by omega) with ⟨c, hc, hs, hk⟩ | ⟨hne, h0⟩
    · rw [W.stabilisation_map_stateEdge n hε s t c hc (W.state s) rfl hs.symm f _ hval, ← hk,
        mul_smul]
      exact congrArg _ (cubeStates_entry_eq n hε (W.state t) (W.state s) c hc hs.symm m _ _)
    · have hf0 : f = 0 := by
        refine GradedBimodule.hom_ext (LinearMap.ext fun x => ?_)
        obtain ⟨u, rfl⟩ := (model n s).surjective x
        rw [hval, h0, mul_zero, zero_smul]
        rfl
      rw [(Marking.onInnerEdges D).cubeStates_entry_eq_zero n hε _ _ m _ _ hne, smul_zero, hf0,
        Functor.map_zero]
      rfl

include W in
/-- Codes labelled by positive words of one braid have isomorphic complexes. -/
theorem nonempty_tangleComplex_iso {D' : VirtualTangleDiagram b} {l' : List (Fin (r - 1))}
    (W' : WordLabelling D' l' side) (hlen : l.length = l'.length)
    (hw : BraidGroup.ofWord (positiveWord l) = BraidGroup.ofWord (positiveWord l'))
    (hε' : D'.isInward = ε) :
    Nonempty ((Marking.onInnerEdges D).tangleComplex n hε ≅
        (Marking.onInnerEdges D').tangleComplex n hε') := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_rouquierComplex (k := ℚ) hw
  have e₁ := HomotopyCategory.isoOfHomotopyEquiv
    ((GradedBimodule.shiftFunctor (k := ℚ) (n := r) (n * l.length : ℤ)).mapHomotopyEquiv e)
  have e₂ : (HomotopyCategory.quotient _ _).obj (loweredComplex n l.length
      (rouquierComplex ℚ (positiveWord l))) ≅
      (HomotopyCategory.quotient _ _).obj (loweredComplex n l'.length
          (rouquierComplex ℚ (positiveWord l'))) := by
    rw [← hlen]
    exact ((HomotopyCategory.quotient _ _).commShiftIso (l.length : ℤ)).app _ ≪≫
      (CategoryTheory.shiftFunctor _ (l.length : ℤ)).mapIso e₁ ≪≫
      (((HomotopyCategory.quotient _ _).commShiftIso (l.length : ℤ)).app _).symm
  exact ⟨HomotopyCategory.isoOfHomotopyEquiv
    ((W.matched n hε).pushEquiv (W'.matched n hε') (HomotopyCategory.homotopyEquivOfIso e₂))⟩

end WordLabelling

end Canon.LinkHomology.KhovanovRozansky
