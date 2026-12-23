import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.ArcPairings
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.DegreeZero
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingIndependence

/-!
# Pairs of crossingless codes

Without crossings and marks the complex of a code is a sum of shifts of the factorization of its
arcs, one for each basis vector of its circles, so two such codes have a generator: of
characteristic the number of their circles if they join their ends alike, as for an isotopy, a
birth or a death, and one less if they differ at two arcs as the two sides of a saddle.

## Main results

* `hasGenerator_of_partner_eq`;
* `hasGenerator_of_saddle`;
* `subsingleton_hom_of_one_arc`: the maps of the other parity between codes of one arc.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization Marking

variable {b : ℕ}

section Code

variable (D : VirtualTangleDiagram b) [IsEmpty (Fin D.numCrossings)]

/-- The end to which an end is joined, there being no crossings. -/
def boundaryPartner (i : Fin b) : Fin b :=
  Sum.elim (fun y => isEmptyElim y.1) id (D.edge (.inr i))

lemma edge_inr (i : Fin b) : D.edge (.inr i) = .inr (boundaryPartner D i) := by
  rcases h : D.edge (.inr i) with y | j
  · exact isEmptyElim y.1
  · simp [boundaryPartner, h]

lemma boundaryPartner_partner (i : Fin b) : boundaryPartner D (boundaryPartner D i) = i := by
  have h := D.edge_edge (.inr i)
  rw [edge_inr, edge_inr] at h
  exact Sum.inr_injective h

lemma boundaryPartner_ne (i : Fin b) : boundaryPartner D i ≠ i := fun h =>
  D.edge_ne (.inr i) (by rw [edge_inr, h])

lemma boundaryPartner_injective : Function.Injective (boundaryPartner D) :=
  Function.LeftInverse.injective (boundaryPartner_partner D)

lemma isInward_boundaryPartner (i : Fin b) :
    D.isInward (boundaryPartner D i) = !D.isInward i := by
  have h := D.edge_outgoing (.inr i)
  rw [edge_inr] at h
  simpa using h

variable {ε : Fin b → Bool} (hε : D.isInward = ε)

/-- The number of arcs. -/
abbrev numArcs (ε : Fin b → Bool) : ℕ := Fintype.card {i // ε i = true}

/-- The inward ends in order. -/
def inwardEnd (ε : Fin b → Bool) : Fin (numArcs ε) ≃ {i // ε i = true} :=
  (Fintype.equivFin {i // ε i = true}).symm

/-- The arcs of the code, from each inward end. -/
def arcPairing : ArcPairing ε (numArcs ε) where
  head r := boundaryPartner D (inwardEnd ε r)
  tail r := inwardEnd ε r
  isInward_tail r := (inwardEnd ε r).2
  isInward_head r := by
    subst hε
    rw [isInward_boundaryPartner, (inwardEnd D.isInward r).2]
    rfl
  bijective := by
    subst hε
    have hflag : ∀ r, D.isInward (boundaryPartner D (inwardEnd D.isInward r)) = false := fun r => by
      rw [isInward_boundaryPartner, (inwardEnd D.isInward r).2]
      rfl
    refine ⟨?_, fun i => ?_⟩
    · rintro (r | r) (r' | r') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl ((inwardEnd _).injective
          (Subtype.ext (boundaryPartner_injective D h)))
      · have := hflag r
        rw [h, (inwardEnd D.isInward r').2] at this
        exact Bool.noConfusion this
      · have := hflag r'
        rw [← h, (inwardEnd D.isInward r).2] at this
        exact Bool.noConfusion this
      · exact congrArg Sum.inr ((inwardEnd _).injective (Subtype.ext h))
    · by_cases hi : D.isInward i = true
      · exact ⟨.inr ((inwardEnd _).symm ⟨i, hi⟩), by simp⟩
      · exact ⟨.inl ((inwardEnd _).symm ⟨boundaryPartner D i, by
          simpa [isInward_boundaryPartner] using hi⟩), by simp [boundaryPartner_partner]⟩

/-- The marking without marks. -/
def boundaryMarking : Marking D where
  edgeMarks _ := 0
  circleMarks _ := 0
  edgeMarks_pos _ y _ _ _ := isEmptyElim y.1

instance : IsEmpty (boundaryMarking D).InternalMark :=
  ⟨fun | .inl x => x.2.elim0 | .inr x => x.2.elim0⟩

lemma card_marklessCircle_boundaryMarking :
    Fintype.card (boundaryMarking D).MarklessCircle = D.numFreeCircles :=
  (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans (Fintype.card_fin _)

/-- The end at which an edge starts. -/
def edgeStart (x : DiagramEdge D) : Fin b := Sum.elim (fun y => isEmptyElim y.1) id x.1

lemma inr_edgeStart (x : DiagramEdge D) : Sum.inr (edgeStart D x) = x.1 := by
  obtain ⟨y | i, h⟩ := x
  · exact isEmptyElim y.1
  · rfl

/-- The edges are the inward ends. -/
def edgeEquiv : DiagramEdge D ≃ {i // D.isInward i = true} where
  toFun x := ⟨edgeStart D x, by
    have h := x.2
    rw [← inr_edgeStart D x] at h
    exact h⟩
  invFun i := ⟨.inr i, i.2⟩
  left_inv x := Subtype.ext (inr_edgeStart D x)
  right_inv _ := rfl

lemma arcs_boundaryMarking : (boundaryMarking D).arcs = (edgeList D).map fun x =>
    (C (X (boundaryPartner D (edgeStart D x))), C (X (edgeStart D x))) := by
  have he : ∀ x, (boundaryMarking D).edgeArcs x =
      [(C (X (boundaryPartner D (edgeStart D x))), C (X (edgeStart D x)))] := by
    intro x
    have hx := inr_edgeStart D x
    generalize edgeStart D x = i at hx
    have hp : (boundaryMarking D).edgePoints x = [C (X i), C (X (boundaryPartner D i))] := by
      have hl : List.ofFn (fun k : Fin ((boundaryMarking D).edgeMarks x) =>
          (X (.inl ⟨x, k⟩) : (boundaryMarking D).Ring)) = [] := List.ofFn_eq_nil_iff.2 rfl
      rw [edgePoints, hl, ← hx, edge_inr]
      rfl
    rw [edgeArcs, hp]
    rfl
  have hc : ∀ f, (boundaryMarking D).circleArcs f = [] := fun f => by
    have hl : (boundaryMarking D).circlePoints f = [] := List.ofFn_eq_nil_iff.2 rfl
    rw [circleArcs, hl]
    rfl
  rw [arcs, List.flatMap_eq_nil_iff.2 fun f _ => hc f, List.append_nil, funext he]
  exact List.map_eq_flatMap.symm

/-- The rows are the inward ends. -/
def rowEnd : Fin (boundaryMarking D).numRows ≃ Fin (numArcs ε) :=
  have : IsEmpty (Fin (D.numCrossings * 2)) :=
    ⟨fun r => isEmptyElim (finProdFinEquiv.symm r).1⟩
  finSumFinEquiv.symm.trans ((Equiv.emptySum _ _).trans
    ((finCongr ((congrArg List.length (arcs_boundaryMarking D)).trans (List.length_map _))).trans
      ((List.Nodup.getEquivOfForallMemList _ nodup_edgeList mem_edgeList).trans
        ((edgeEquiv D).trans ((Equiv.subtypeEquivRight fun i => by rw [hε]).trans
          (inwardEnd ε).symm)))))

lemma rowEnd_natAdd (q : Fin (boundaryMarking D).arcs.length) :
    (arcPairing D hε).tail (rowEnd D hε (Fin.natAdd _ q)) =
      edgeStart D ((edgeList D).get (Fin.cast
        ((congrArg List.length (arcs_boundaryMarking D)).trans (List.length_map _)) q)) := by
  simp [rowEnd, arcPairing, edgeEquiv]
  rfl

lemma get_arcs_boundaryMarking (q : Fin (boundaryMarking D).arcs.length) :
    (boundaryMarking D).arcs.get q =
      (C (X ((arcPairing D hε).head (rowEnd D hε (Fin.natAdd _ q)))),
        C (X ((arcPairing D hε).tail (rowEnd D hε (Fin.natAdd _ q))))) := by
  have h : (arcPairing D hε).head (rowEnd D hε (Fin.natAdd _ q)) =
      boundaryPartner D ((arcPairing D hε).tail (rowEnd D hε (Fin.natAdd _ q))) := rfl
  rw [h, rowEnd_natAdd, List.get_of_eq (arcs_boundaryMarking D)]
  simp

variable (n : ℕ)

/-- The summand of a basis vector of the circles is a shift of the factorization of the arcs. -/
def summandIsoArcs (x : (boundaryMarking D).Summand n 0) :
    (boundaryMarking D).summand n hε 0 x ≅
      ((arcPairing D hε).factorization n).shift (D.numFreeCircles : ZMod 2)
        ((boundaryMarking D).circleDegree n x.2) :=
  koszulRelabelIso (Equiv.equivOfIsEmpty (boundaryMarking D).InternalMark Empty) (rowEnd D hε)
    (fun r => by
      induction r using Fin.addCases with
      | left q => exact isEmptyElim (finProdFinEquiv.symm q).1
      | right q =>
        simp only [Marking.first, Fin.append_right, get_arcs_boundaryMarking D hε q,
          map_arcPolynomial, rename_C]
        rfl)
    (fun r => by
      induction r using Fin.addCases with
      | left q => exact isEmptyElim (finProdFinEquiv.symm q).1
      | right q =>
        simp only [Marking.second, Fin.append_right, get_arcs_boundaryMarking D hε q, map_sub,
          rename_C]
        rfl)
    (fun r => by
      induction r using Fin.addCases with
      | left q => exact isEmptyElim (finProdFinEquiv.symm q).1
      | right q => simp [Marking.rowDegree])
    (by rw [card_marklessCircle_boundaryMarking])
    (by
      have hs : x.1.1 = ∅ := Finset.eq_empty_of_forall_notMem fun c => isEmptyElim c
      simp [hs, quantumShift])

lemma isZero_chainsObj_boundaryMarking {i : ℤ} (hi : i ≠ 0) :
    IsZero ((boundaryMarking D).chainsObj n hε i) :=
  Marking.isZero_chainsObj _ hε ⟨fun x => hi <| x.1.2.symm.trans <|
    Finset.sum_eq_zero fun c _ => isEmptyElim c⟩

/-- The summands in degree `0` are the basis vectors of the circles. -/
def circleSummand (e : (boundaryMarking D).CircleBasis n) : (boundaryMarking D).Summand n 0 :=
  (⟨∅, Finset.sum_empty⟩, e)

lemma eq_circleSummand (x : (boundaryMarking D).Summand n 0) : x = circleSummand D n x.2 :=
  Prod.ext (Subtype.ext (Finset.eq_empty_of_forall_notMem fun c => isEmptyElim c)) rfl

end Code

section Degrees

variable {D : VirtualTangleDiagram b} (μ : Marking D) {n : ℕ} (hn : 1 ≤ n)

/-- The top vector of the circles. -/
def topBasis : μ.CircleBasis n := fun _ => ⟨n - 1, by omega⟩

/-- The bottom vector of the circles. -/
def bottomBasis : μ.CircleBasis n := fun _ => ⟨0, by omega⟩

lemma circleDegree_topBasis :
    μ.circleDegree n (topBasis μ hn) = Fintype.card μ.MarklessCircle * ((n : ℤ) - 1) := by
  simp only [circleDegree, topBasis, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.cast_sub hn]
  ring

lemma circleDegree_bottomBasis :
    μ.circleDegree n (bottomBasis μ hn) = Fintype.card μ.MarklessCircle * (1 - (n : ℤ)) := by
  simp [circleDegree, bottomBasis]
  ring

lemma circleDegree_lt_top {e : μ.CircleBasis n} (he : e ≠ topBasis μ hn) :
    μ.circleDegree n e < μ.circleDegree n (topBasis μ hn) := by
  obtain ⟨f, hf⟩ := Function.ne_iff.1 he
  refine Finset.sum_lt_sum (fun g _ => ?_) ⟨f, Finset.mem_univ f, ?_⟩
  · have := (e g).isLt
    simp only [topBasis]
    omega
  · have := (e f).isLt
    have hne : (e f : ℕ) ≠ n - 1 := fun h => hf (Fin.ext h)
    simp only [topBasis]
    omega

lemma circleDegree_le_top (e : μ.CircleBasis n) :
    μ.circleDegree n e ≤ μ.circleDegree n (topBasis μ hn) := by
  rcases eq_or_ne e (topBasis μ hn) with rfl | h
  exacts [le_rfl, (circleDegree_lt_top μ hn h).le]

lemma circleDegree_bottom_lt {e : μ.CircleBasis n} (he : e ≠ bottomBasis μ hn) :
    μ.circleDegree n (bottomBasis μ hn) < μ.circleDegree n e := by
  obtain ⟨f, hf⟩ := Function.ne_iff.1 he
  refine Finset.sum_lt_sum (fun g _ => ?_) ⟨f, Finset.mem_univ f, ?_⟩
  · simp only [bottomBasis]
    omega
  · have hne : (e f : ℕ) ≠ 0 := fun h => hf (Fin.ext h)
    simp only [bottomBasis]
    omega

lemma circleDegree_bottom_le (e : μ.CircleBasis n) :
    μ.circleDegree n (bottomBasis μ hn) ≤ μ.circleDegree n e := by
  rcases eq_or_ne e (bottomBasis μ hn) with rfl | h
  exacts [le_rfl, (circleDegree_bottom_lt μ hn h).le]

end Degrees

section Generator

variable {D D' : VirtualTangleDiagram b} [IsEmpty (Fin D.numCrossings)]
  [IsEmpty (Fin D'.numCrossings)] {n : ℕ}

/-- The maps between the complexes of crossingless codes are those between the factorizations of
the codes without marks. -/
lemma nonempty_hom_addEquiv_boundaryMarking (h : D'.isInward = D.isInward) (μ : Marking D)
    (μ' : Marking D') (P : ZMod 2) (s : ℤ) :
    Nonempty ((μ.tangleComplex n rfl ⟶ ((shiftFunctor n _ P s).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj (μ'.tangleComplex n h)) ≃+
      ((boundaryMarking D).chainsObj n rfl 0 ⟶
        (shiftFunctor n _ P s).obj ((boundaryMarking D').chainsObj n h 0))) := by
  obtain ⟨e⟩ := μ.nonempty_tangleComplex_iso_marking n rfl (boundaryMarking D)
  obtain ⟨e'⟩ := μ'.nonempty_tangleComplex_iso_marking n h (boundaryMarking D')
  let F := shiftFunctor n (boundaryPotential n D.isInward) P s
  obtain ⟨g⟩ := nonempty_addEquiv_of_degreeZero (K := (boundaryMarking D).cubeComplex n rfl)
    (L := (F.mapHomologicalComplex _).obj ((boundaryMarking D').cubeComplex n h))
    (fun i hi => isZero_chainsObj_boundaryMarking D rfl n hi)
    fun i hi => Functor.map_isZero F (isZero_chainsObj_boundaryMarking D' h n hi)
  let E := (F.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso e'
  exact ⟨(AddEquiv.mk' (e.homCongr E) fun f f' => by
    simp [Iso.homCongr, Preadditive.add_comp, Preadditive.comp_add]).trans g⟩

/-- Crossingless codes have a generator of characteristic the number of their circles less `δ`
when the maps between their arcs of degree `δ (n - 1)` and parity `δ` form a line and there are
none of smaller degree. -/
theorem hasGenerator_of_arcs (hn : 1 ≤ n) (h : D'.isInward = D.isInward) (δ : ℕ)
    (hline : ∀ {p₁ p₂ p₃ : ZMod 2} {q₁ q₂ q₃ : ℤ}, q₁ - q₂ - q₃ = δ * ((n : ℤ) - 1) →
      p₁ + p₂ + p₃ = δ → HasLine (((arcPairing D rfl).factorization n).shift p₁ q₁)
        ((((arcPairing D' h).factorization n).shift p₂ q₂).shift p₃ q₃))
    (hnone : ∀ {p₁ p₂ p₃ : ZMod 2} {q₁ q₂ q₃ : ℤ}, q₁ - q₂ - q₃ < δ * ((n : ℤ) - 1) →
      p₁ + p₂ + p₃ = δ → HasNone (((arcPairing D rfl).factorization n).shift p₁ q₁)
        ((((arcPairing D' h).factorization n).shift p₂ q₂).shift p₃ q₃)) :
    HasGenerator n D D' (D.numFreeCircles + D'.numFreeCircles - δ) := by
  refine ⟨h, fun μ μ' => ?_⟩
  set χ : ℤ := (D.numFreeCircles : ℤ) + D'.numFreeCircles - δ with hχ
  set P : ZMod 2 := (χ : ZMod 2) + D.numCrossings + D'.numCrossings with hP
  set ν := boundaryMarking D
  set ν' := boundaryMarking D'
  have hpar : ((D.numFreeCircles : ℕ) : ZMod 2) + (D'.numFreeCircles : ℕ) + P = δ := by
    have h0 : D.numCrossings = 0 := 
      (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
    have h0' : D'.numCrossings = 0 := 
      (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
    rw [hP, hχ, h0, h0']
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination ((D.numFreeCircles : ZMod 2) + D'.numFreeCircles - δ) * h2
  have transfer := fun s : ℤ => nonempty_hom_addEquiv_boundaryMarking (n := n) h μ μ' P s
  have hsummand : ∀ (s : ℤ) (x : ν.Summand n 0) (y : ν'.Summand n 0),
      (ν.circleDegree n x.2 - ν'.circleDegree n y.2 - s = δ * ((n : ℤ) - 1) →
        HasLine (ν.summand n rfl 0 x) ((ν'.summand n h 0 y).shift P s)) ∧
      (ν.circleDegree n x.2 - ν'.circleDegree n y.2 - s < δ * ((n : ℤ) - 1) →
        HasNone (ν.summand n rfl 0 x) ((ν'.summand n h 0 y).shift P s)) := fun s x y =>
    ⟨fun hk => (hline hk hpar).of_iso (summandIsoArcs D rfl n x).symm
      (shiftIso (summandIsoArcs D' h n y).symm P s),
    fun hk => (hnone hk hpar).of_iso (summandIsoArcs D rfl n x).symm
      (shiftIso (summandIsoArcs D' h n y).symm P s)⟩
  have htop : ν.circleDegree n (topBasis ν hn) - ν'.circleDegree n (bottomBasis ν' hn) -
      ((n : ℤ) - 1) * χ = δ * ((n : ℤ) - 1) := by
    rw [circleDegree_topBasis, circleDegree_bottomBasis, card_marklessCircle_boundaryMarking,
      card_marklessCircle_boundaryMarking, hχ]
    ring
  refine ⟨?_, fun s hs => ?_⟩
  · have hline' : HasLine (ν.chains n rfl 0) ((ν'.chains n h 0).shift P (((n : ℤ) - 1) * χ)) := by
      refine hasLine_pi (circleSummand D n (topBasis ν hn)) (circleSummand D' n (bottomBasis ν' hn))
        ((hsummand _ _ _).1 htop) fun x y hxy => (hsummand _ x y).2 ?_
      have h₁ := circleDegree_le_top ν hn x.2
      have h₂ := circleDegree_bottom_le ν' hn y.2
      rcases hxy with hx | hy
      · have := circleDegree_lt_top ν hn (e := x.2) fun he => hx (by
          rw [eq_circleSummand D n x, he])
        omega
      · have := circleDegree_bottom_lt ν' hn (e := y.2) fun he => hy (by
          rw [eq_circleSummand D' n y, he])
        omega
    obtain ⟨g⟩ := transfer (((n : ℤ) - 1) * χ)
    obtain ⟨g'⟩ := hline'.nonempty_addEquiv (ν.chains_hasFiniteCohomology n rfl 0)
      (hasFiniteCohomology_shift (ν'.chains_hasFiniteCohomology n h 0) _ _)
    exact ⟨g.trans g'⟩
  · have hnone' : HasNone (ν.chains n rfl 0) ((ν'.chains n h 0).shift P s) := by
      refine hasNone_pi fun x y => (hsummand s x y).2 ?_
      have h₁ := circleDegree_le_top ν hn x.2
      have h₂ := circleDegree_bottom_le ν' hn y.2
      omega
    obtain ⟨g⟩ := transfer s
    have := hnone'.subsingleton (ν.chains_hasFiniteCohomology n rfl 0)
      (hasFiniteCohomology_shift (ν'.chains_hasFiniteCohomology n h 0) _ _)
    exact ⟨fun f f' => g.injective (this.elim _ _)⟩

/-- Crossingless codes that join their ends alike have a generator of characteristic the number of
their circles. -/
theorem hasGenerator_of_partner_eq (hn : 1 ≤ n) (h : D'.isInward = D.isInward)
    (hpartner : boundaryPartner D' = boundaryPartner D) :
    HasGenerator n D D' (D.numFreeCircles + D'.numFreeCircles) := by
  have e : arcPairing D' h = arcPairing D rfl := by simp [arcPairing, hpartner]
  have key := hasGenerator_of_arcs hn h 0
    (fun hk hp => by
      rw [e]
      exact ArcPairing.hasLine_self hn (by simpa using hk) (by simpa using hp))
    fun hk hp => by
      rw [e]
      exact ArcPairing.hasNone_self hn (by simpa using hk) (by simpa using hp)
  simpa using key

/-- Between crossingless codes of one arc with circles the maps of the parity opposite to that of
the circles and of degree at most `n - 1` above the smallest vanish. -/
theorem subsingleton_hom_of_one_arc (hn : 1 ≤ n) (h : D'.isInward = D.isInward)
    (hpartner : boundaryPartner D' = boundaryPartner D) (hone : numArcs D.isInward = 1)
    (μ : Marking D) (μ' : Marking D') {P : ZMod 2}
    (hP : P = (D.numFreeCircles : ZMod 2) + D'.numFreeCircles + 1) {s : ℤ}
    (hs : ((n : ℤ) - 1) * ((D.numFreeCircles : ℤ) + D'.numFreeCircles - 1) ≤ s) :
    Subsingleton (μ.tangleComplex n rfl ⟶
      ((shiftFunctor n _ P s).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        (μ'.tangleComplex n h)) := by
  set ν := boundaryMarking D
  set ν' := boundaryMarking D'
  have e : arcPairing D' h = arcPairing D rfl := by simp [arcPairing, hpartner]
  have hpar : ((D.numFreeCircles : ℕ) : ZMod 2) + (D'.numFreeCircles : ℕ) + P = 1 := by
    rw [hP, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hnone : HasNone (ν.chains n rfl 0) ((ν'.chains n h 0).shift P s) := by
    refine hasNone_pi fun x y => (ArcPairing.hasNone_self_odd hn hone (P := arcPairing D rfl)
      (q₁ := ν.circleDegree n x.2) (q₂ := ν'.circleDegree n y.2) (q₃ := s) ?_ hpar).of_iso
      (summandIsoArcs D rfl n x).symm (shiftIso (e ▸ (summandIsoArcs D' h n y).symm) P s)
    have h₁ := circleDegree_le_top ν hn x.2
    have h₂ := circleDegree_bottom_le ν' hn y.2
    rw [circleDegree_topBasis, card_marklessCircle_boundaryMarking] at h₁
    rw [circleDegree_bottomBasis, card_marklessCircle_boundaryMarking] at h₂
    linarith
  obtain ⟨g⟩ := nonempty_hom_addEquiv_boundaryMarking (n := n) h μ μ' P s
  have := hnone.subsingleton (ν.chains_hasFiniteCohomology n rfl 0)
    (hasFiniteCohomology_shift (ν'.chains_hasFiniteCohomology n h 0) _ _)
  exact ⟨fun f f' => g.injective (this.elim _ _)⟩

/-- Crossingless codes that differ as before and after a saddle have a generator of
characteristic one less than the number of their circles. -/
theorem hasGenerator_of_saddle (hn : 1 ≤ n) (h : D'.isInward = D.isInward) {i₀ j₀ : Fin b}
    (h₀ : j₀ ≠ i₀) (h₁ : j₀ ≠ boundaryPartner D i₀) (h₂ : boundaryPartner D' i₀ = j₀)
    (hrest : ∀ x, x ≠ i₀ → x ≠ boundaryPartner D i₀ → x ≠ j₀ → x ≠ boundaryPartner D j₀ →
      boundaryPartner D' x = boundaryPartner D x) :
    HasGenerator n D D' (D.numFreeCircles + D'.numFreeCircles - 1) := by
  wlog hi : D.isInward i₀ = true generalizing i₀ j₀
  · refine this h₀.symm (fun he => h₁ (by rw [he, boundaryPartner_partner])) ?_
      (fun x a b c d => hrest x c d a b) ?_
    · rw [← h₂, boundaryPartner_partner]
    · rw [← h₂, ← h, isInward_boundaryPartner, h]
      simpa using hi
  have hj : D.isInward j₀ = false := by
    rw [← h₂, ← h, isInward_boundaryPartner, h, hi]
    rfl
  have h₂' : boundaryPartner D' j₀ = i₀ := by rw [← h₂, boundaryPartner_partner]
  set i₁ := boundaryPartner D i₀ with hi₁
  set j₁ := boundaryPartner D j₀ with hj₁
  have hj₁i : j₁ ≠ i₀ := fun he => h₁ (by rw [hi₁, ← he, hj₁, boundaryPartner_partner])
  have hfour : boundaryPartner D' j₁ = i₁ := by
    have a₁ : boundaryPartner D' j₁ ≠ i₀ := fun he =>
      boundaryPartner_ne D j₀ (boundaryPartner_injective D' (he.trans h₂'.symm))
    have a₂ : boundaryPartner D' j₁ ≠ j₀ := fun he =>
      hj₁i (boundaryPartner_injective D' (he.trans h₂.symm))
    have a₃ : boundaryPartner D' j₁ ≠ j₁ := boundaryPartner_ne D' j₁
    by_contra a₄
    have he := hrest _ a₁ a₄ a₂ a₃
    rw [boundaryPartner_partner] at he
    exact a₂ (by rw [← boundaryPartner_partner D (boundaryPartner D' j₁), ← he, hj₁,
      boundaryPartner_partner])
  set u := (inwardEnd D.isInward).symm ⟨i₀, hi⟩ with hu
  set v := (inwardEnd D.isInward).symm ⟨j₁, by rw [hj₁, isInward_boundaryPartner, hj]; rfl⟩ with hv
  have htu : ((inwardEnd D.isInward u : {i // D.isInward i = true}) : Fin b) = i₀ := by simp [hu]
  have htv : ((inwardEnd D.isInward v : {i // D.isInward i = true}) : Fin b) = j₁ := by simp [hv]
  have hs : (arcPairing D rfl).IsSaddle (arcPairing D' h) u v := by
    refine ⟨fun he => hj₁i (by rw [← htv, ← he, htu]), rfl, funext fun r => ?_⟩
    show boundaryPartner D' (inwardEnd D.isInward r) =
      boundaryPartner D (inwardEnd D.isInward (Equiv.swap u v r))
    by_cases hru : r = u
    · rw [hru, Equiv.swap_apply_left, htu, htv, h₂, hj₁, boundaryPartner_partner]
    by_cases hrv : r = v
    · rw [hrv, Equiv.swap_apply_right, htu, htv, hfour]
    rw [Equiv.swap_apply_of_ne_of_ne hru hrv]
    have hr : D.isInward (inwardEnd D.isInward r : Fin b) = true := (inwardEnd _ r).2
    refine hrest _ (fun he => hru ((inwardEnd _).injective (Subtype.ext (he.trans htu.symm))))
      (fun he => ?_) (fun he => ?_)
      (fun he => hrv ((inwardEnd _).injective (Subtype.ext (he.trans htv.symm))))
    · rw [he, hi₁, isInward_boundaryPartner, hi] at hr
      exact Bool.noConfusion hr
    · rw [he, hj] at hr
      exact Bool.noConfusion hr
  have key := hasGenerator_of_arcs hn h 1
    (fun hk hp => ArcPairing.hasLine_saddle hn hs (by simpa using hk) (by simpa using hp))
    fun hk hp => ArcPairing.hasNone_saddle hn hs (by simpa using hk) (by simpa using hp)
  simpa using key

end Generator

end Canon.LinkHomology.KhovanovRozansky

end
