/-
The clauses on the incidences of an exact certificate.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.CuspClauses

/-!
# Clauses of the incidences

Each incidence of balls and horoballs in a certificate is a clause: far, or one of the listed
ones.  Two further families say that the short listed elements generate and that no listed
element other than the identity acts trivially.

## Main definitions

* `LowDimensionalTopology.Exact.listClauses`, `LowDimensionalTopology.Exact.cuspListClauses`,
  `LowDimensionalTopology.Exact.apartClauses`, `LowDimensionalTopology.Exact.generationClauses`.

## Main results

* `LowDimensionalTopology.Exact.farNum_pos_iff`, `LowDimensionalTopology.Exact.meetsClause_faithfulClause`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- A number that is positive when `t` exceeds the cosine of twice the logarithm of `Q`. -/
def farNum (Q t : Num) : Num :=
  numSub (numMul (numMul (numConst 2 0) (numMul Q Q)) t)
    (numAdd (numMul (numMul Q Q) (numMul Q Q)) (numConst 1 0))

/-- The ball at the value of the word misses the ball with a margin. -/
def farAlt (L : LatticeCode) (P : Presentation) (Ms : List Mat) (w : GenWord) : Alternative :=
  posAlt [farNum L.bigRadius (orbit P Ms w).1]

/-- The horoball misses the ball at the value of the word with a margin. -/
def highAlt (L : LatticeCode) (x : Num) : Alternative :=
  posAlt [numSub x L.bigRadius]

/-- The clauses on the list of elements. -/
def listClauses (P : Presentation) (Ms : List Mat) (L : LatticeCode) : Demands :=
  listedAlts L.nearList [] :: (L.nearList.map fun u => listedAlts L.nearList (invRev u)) ++
    (L.nearList.flatMap fun u => L.nearList.map fun v =>
      farAlt L P Ms (u ++ v) :: listedAlts L.nearList (u ++ v)) ++
    L.coverList.map fun w => farAlt L P Ms w :: listedAlts L.nearList w

/-- The word between two horoball representatives through an element of the stabiliser. -/
def CuspCode.between (c : CuspCode) (f f' t : GenWord) (i k : ℕ) : GenWord :=
  f ++ (powWord c.fstGen i c.bound ++ powWord c.sndGen k c.bound ++ t) ++ invRev f'

/-- The clauses on the lists of one cusp. -/
def cuspListClauses (P : Presentation) (Ms : List Mat) (L : LatticeCode) (c : CuspCode) : Demands :=
  (L.nearList.flatMap fun u => c.cuspList.map fun f =>
      farAlt L P Ms u :: highAlt L (c.nullVec P Ms (u ++ f)).1 ::
        cosetAlts c.stabGens c.cuspList (u ++ f)) ++
    (c.cuspList.flatMap fun f => c.cuspList.flatMap fun f' => c.stabList.flatMap fun t =>
      (List.range (2 * c.bound + 1)).flatMap fun i => (List.range (2 * c.bound + 1)).map fun k =>
        farAlt L P Ms (c.between f f' t i k) :: listedAlts L.nearList (c.between f f' t i k)) ++
    (L.coverList.map fun w =>
      highAlt L (lorentzNum (orbit P Ms w) c.null) ::
        cosetAlts c.stabGens c.cuspList (invRev w)) ++
    (c.coverCusps.map fun f =>
      highAlt L (c.nullVec P Ms f).1 :: cosetAlts c.stabGens c.cuspList f) ++
    [c.cuspList.map fun f => posAlt [numSub L.bigRadius (c.nullVec P Ms f).1]]

/-- The clauses on two cusps with numbers. -/
def apartClauses (P : Presentation) (Ms : List Mat) (L : LatticeCode) (i j : ℕ) : Demands :=
  ((L.cuspAt i).cuspList.flatMap fun f => (L.cuspAt j).cuspList.map fun f' =>
    posAlt [numSub (lorentzNum ((L.cuspAt i).nullVec P Ms f) ((L.cuspAt j).nullVec P Ms f'))
        (numConst 2 0)] ::
      bif decide (i = j) then [memAlt (L.cuspAt i).stabGens (invRev f ++ f')] else []) ++
    (L.cuspAt i).coverCusps.map fun f =>
      [zeroAlt (eqObligations ((L.cuspAt i).nullVec P Ms f) (L.cuspAt j).null),
        posAlt [numSub (lorentzNum ((L.cuspAt i).nullVec P Ms f) (L.cuspAt j).null)
          (numConst 2 0)]]

/-- The clauses saying that short listed elements generate. -/
def generationClauses (P : Presentation) (Ms : List Mat) (L : LatticeCode) : Demands :=
  (L.shortList.map fun u => [posAlt [numNeg (farNum L.bigRadius (orbit P Ms u).1)]]) ++
    (L.shortList.map fun u => listedAlts L.nearList u) ++
    (List.range P.1).map fun k => [memAlt L.shortList [(k, true)]]

/-- The clause saying that the value of the word is trivial or moves a unit vector. -/
def faithfulClause (P : Presentation) (Ms : List Mat) (u : GenWord) : List Alternative :=
  memAlt [] u :: ((columns unitMat).flatMap fun a =>
    eqObligations (applyWord Ms (trim P.1 u) a.1) a.1).map fun d => posAlt [numMul d d]

variable {θ : ℝ} {P : Presentation} {Ms : List Mat}

/-- The sign of the far number. -/
theorem farNum_pos_iff {Q : Num} (hQ : 1 < numVal θ Q) (t : Num) :
    0 < numVal θ (farNum Q t) ↔
      (numVal θ Q ^ 2 + (numVal θ Q ^ 2)⁻¹) / 2 < numVal θ t := by
  have hq : (0 : ℝ) < numVal θ Q * numVal θ Q := by positivity
  simp only [farNum, numVal_sub, numVal_mul, numVal_add, numVal_const, Nat.cast_zero, zero_add,
    Int.cast_ofNat, Int.cast_one, div_one, sq, sub_pos]
  rw [div_lt_iff₀ two_pos]
  constructor
  · intro h
    nlinarith [mul_inv_cancel₀ hq.ne']
  · intro h
    nlinarith [mul_inv_cancel₀ hq.ne']

/-- The generators generate. -/
theorem closure_generators (P : Presentation) :
    Subgroup.closure {x : listedGroup P | ∃ k < P.1, listedVal P [(k, true)] = x} = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k P.1 with hk | hk
  · exact Subgroup.subset_closure ⟨k, hk, rfl⟩
  · rw [show (PresentedGroup.of k : listedGroup P) = 1 from
      PresentedGroup.one_of_mem (Or.inr ⟨k, hk, rfl⟩)]
    exact one_mem _

variable {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- **The clause says that the element is trivial or acts nontrivially.** -/
theorem meetsClause_faithfulClause (h : Realizes θ P Ms ρ) (u : GenWord) :
    MeetsClause θ P (faithfulClause P Ms u) ↔
      (ρ (listedVal P u) = 1 → listedVal P u = 1) := by
  simp only [faithfulClause, meetsClause_cons, meetsClause_map, meetsAlternative_memAlt,
    wordsSubgroup_nil, Subgroup.mem_bot, meetsAlternative_posAlt, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, imp_true_iff, and_true, numVal_mul, mul_self_pos,
    List.mem_flatMap]
  constructor
  · rintro (h1 | ⟨d, ⟨a, -, hd⟩, hne⟩) h1'
    · exact h1
    · refine absurd (eqObligations_iff.2 ?_ d hd) hne
      rw [← h.linearRep_word, h1', map_one, one_apply_eq_self]
  · intro h1
    by_cases hfix : ∀ a ∈ columns unitMat,
        vecVal θ (applyWord Ms (trim P.1 u) a.1) = vecVal θ a.1
    · refine .inl (h1 (linearRep_injective ?_))
      rw [map_one]
      simp only [← h.linearRep_word, columns, unitMat, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, imp_true_iff, and_true, (vecVal_unitVecs θ).1, (vecVal_unitVecs θ).2.1,
        (vecVal_unitVecs θ).2.2.1, (vecVal_unitVecs θ).2.2.2] at hfix
      exact ext_unit hfix.1 hfix.2.1 hfix.2.2.1 hfix.2.2.2
    · simp only [← eqObligations_iff, not_forall] at hfix
      obtain ⟨a, ha, d, hd, hne⟩ := hfix
      exact .inr ⟨d, ⟨a, ha, hd⟩, hne⟩

end LowDimensionalTopology.Exact
