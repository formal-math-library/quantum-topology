import Canon.Other.Proofs.Knot.Families.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumPlanarity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Basic

/-!
# The state sums of elementary tangle codes

A planar matching, drawn as a code without crossings, has itself for state sum. A single crossing
whose upper strand rises from left to right has `u` times the two vertical strands plus `v` times
a cap under a cup, and the opposite crossing has the two factors exchanged.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open CategoryTheory Sum

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- A planar matching as a code without crossings. -/
def ofMatching (P : PlanarMatching n m) : UnorientedVirtualTangleDiagram (n + m) where
  numCrossings := 0
  numFreeCircles := 0
  edge := Function.Involutive.toPerm (Sum.map id (toEndPairing P).1) (by
    rintro (x | i)
    · rfl
    · exact congrArg inr ((toEndPairing P).2.1 i))
  edge_edge := by
    rintro (x | i)
    · rfl
    · exact congrArg inr ((toEndPairing P).2.1 i)
  edge_ne := by
    rintro (x | i)
    · exact x.1.elim0
    · exact fun h => (toEndPairing P).2.2 i (inr_injective h)

/-- A matching drawn without crossings is a planar code. -/
theorem isPlanar_ofMatching (P : PlanarMatching n m) : (ofMatching P).IsPlanar := by
  classical
  refine isPlanar_of_forall_exists_faceFunction fun g hg _ hsum => ?_
  set p : Fin (n + m) → Fin (n + m) := (toEndPairing P).1
  have hgp : ∀ i, g (inr (p i)) = g (inr i) := fun i => hg (inr i)
  let S : ℕ → ZMod 2 := fun k => ∑ i : Fin (n + m), if (i : ℕ) ≤ k then g (inr i) else 0
  -- between the two ends of an arc every arc has both or none of its ends
  have hS : ∀ i, i < p i → S (p i) = S i + g (inr i) := by
    intro i hi
    have hnc : ∀ j, i < j → j < p i → i < p j ∧ p j < p i := by
      intro j hj hj'
      have hb : ∀ a, PlanarMatching.boundaryPosition ((stripBoundaryEquiv n m).symm a) = (a : ℕ) :=
        fun a => by rw [boundaryPosition_eq, Equiv.apply_symm_apply]
      have hp : ∀ a, PlanarMatching.boundaryPosition (P.partner ((stripBoundaryEquiv n m).symm a)) =
          (p a : ℕ) := fun a => boundaryPosition_eq _
      have h₁ := P.noncrossing ((stripBoundaryEquiv n m).symm i) ((stripBoundaryEquiv n m).symm j)
      have h₂ := P.noncrossing ((stripBoundaryEquiv n m).symm (p j))
        ((stripBoundaryEquiv n m).symm i)
      simp only [hb, hp, show p (p j) = j from (toEndPairing P).2.1 j]
        at h₁ h₂
      have e₁ : p j ≠ i := fun h => hj'.ne (by rw [← h]; exact ((toEndPairing P).2.1 j).symm)
      have e₂ : p j ≠ p i := fun h => hj.ne' ((Function.Involutive.injective
        ((toEndPairing P).2.1 : Function.Involutive p)) h)
      constructor <;> by_contra hh <;> simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at * <;> omega
    have hin : ∑ j, (if i < j ∧ j < p i then g (inr j) else 0) = 0 := by
      refine Gluing.sum_eq_zero_of_invariant (p := p) (toEndPairing P).2.1 (toEndPairing P).2.2
        fun j => ?_
      have hpp := (toEndPairing P).2.1 j
      refine if_congr ⟨fun h => ?_, fun h => hnc j h.1 h.2⟩ (hgp j) rfl
      have := hnc (p j) h.1 h.2
      rwa [show p (p j) = j from hpp] at this
    have hsplit : ∀ j : Fin (n + m), (if (j : ℕ) ≤ p i then g (inr j) else 0) =
        (if (j : ℕ) ≤ i then g (inr j) else 0) + (if i < j ∧ j < p i then g (inr j) else 0) +
          if j = p i then g (inr j) else 0 := by
      intro j
      simp only [Fin.lt_def, Fin.ext_iff] at hi ⊢
      split_ifs <;> first | omega | simp
    simp only [S, Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, hin,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hgp, add_zero]
  refine ⟨Sum.elim (fun y => y.1.elim0) fun i => S i, ?_, ?_⟩
  · rintro (y | i)
    · exact y.1.elim0
    · have hi := i.isLt
      show S ((i + (n + m - 1)) % (n + m) : ℕ) = S i + g (inr i)
      by_cases h0 : (i : ℕ) = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have htot : S (n + m - 1) = 0 := by
          rw [← hsum]
          exact Finset.sum_congr rfl fun j _ => if_pos (by omega)
        have hz : S 0 = g (inr i) :=
          (Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (Fin.ext (by omega)))
            (by simp)).trans (if_pos (by omega))
        rw [htot, hz, CharTwo.add_self_eq_zero]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          show (i : ℕ) + (n + m - 1) - (n + m) = i - 1 by omega]
        have hs : ∀ j : Fin (n + m), (if (j : ℕ) ≤ i then g (inr j) else 0) =
            (if (j : ℕ) ≤ (i : ℕ) - 1 then g (inr j) else 0) + if j = i then g (inr j) else 0 := by
          intro j
          simp only [Fin.ext_iff]
          split_ifs <;> first | omega | simp
        simp only [S, Finset.sum_congr rfl fun j _ => hs j, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
  · rintro (y | i)
    · exact y.1.elim0
    · show S (p i) = S i + g (inr i)
      rcases lt_or_gt_of_ne ((toEndPairing P).2.2 i) with h | h
      · have := hS (p i) (by rwa [show p (p i) = i from (toEndPairing P).2.1 i])
        rw [show p (p i) = i from (toEndPairing P).2.1 i, hgp] at this
        rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · exact hS i h

/-- A matching drawn without crossings has itself for state sum. -/
theorem matchingSum_ofMatching (P : PlanarMatching n m) (u v δ : R) :
    (ofMatching P).matchingSum u v δ = TL.diagram δ P := by
  have : IsEmpty (Fin (ofMatching P).numCrossings) := Fin.isEmpty
  have hP := isPlanar_ofMatching P
  have hjoin : ∀ x, (ofMatching P).stateSetoid ∅ (inr (stripBoundaryEquiv n m x))
      (inr (stripBoundaryEquiv n m (P.partner x))) := fun x =>
    .rel _ _ (.inl (show inr ((toEndPairing P).1 _) = _ by simp only [toEndPairing, Equiv.symm_apply_apply]; rfl))
  have hclosed : (ofMatching P).numClosed ((ofMatching P).smoothPartner ∅) = 0 := by
    refine Nat.card_eq_zero.2 (.inl ⟨fun ⟨q, hq⟩ => ?_⟩)
    induction q using Quotient.inductionOn with | _ x => ?_
    rcases x with y | i
    · exact isEmptyElim y.1
    · exact hq i rfl
  rw [matchingSum_eq_sum u v δ hP, Fintype.sum_unique, Subsingleton.elim default ∅,
    ← eq_stripMatching hP ∅ hjoin]
  simp only [stateWeight, hclosed, Finset.card_empty]
  simp [ofMatching]

/-- The pairs of ends in the two states of a single crossing. -/
theorem stateSetoid_singleCrossing (p : Bool) (B : Finset (Fin 1)) (i : Fin 4) :
    (singleCrossing p).stateSetoid B (inr i)
      (inr (![![1, 0, 3, 2], ![3, 2, 1, 0]] (if (0 : Fin 1) ∈ B then 1 else 0)
        (i - if p then 1 else 0) + if p then 1 else 0)) :=
  ((singleCrossing p).mem_stateClass_iff B).1 <| by revert p B i; decide

/-- A single crossing has no circle in either state. -/
theorem numClosed_singleCrossing (p : Bool) (B : Finset (Fin 1)) :
    (singleCrossing p).numClosed ((singleCrossing p).smoothPartner B) = 0 := by
  have h : ∀ p B, (singleCrossing p).stateCircles B = 0 := by decide
  have := stateCircles_eq_numClosed (singleCrossing p) B
  have := h p B
  have : (singleCrossing p).numFreeCircles = 0 := rfl
  omega

/-- The state sum of a single crossing, from the matchings of its two states. -/
theorem matchingSum_singleCrossing (p : Bool) (u v δ : R) {P Q : PlanarMatching 2 2}
    (hP : ∀ x, stripBoundaryEquiv 2 2 (P.partner x) =
      ![1, 0, 3, 2] (stripBoundaryEquiv 2 2 x - if p then 1 else 0) + if p then 1 else 0)
    (hQ : ∀ x, stripBoundaryEquiv 2 2 (Q.partner x) =
      ![3, 2, 1, 0] (stripBoundaryEquiv 2 2 x - if p then 1 else 0) + if p then 1 else 0) :
    matchingSum (n := 2) (m := 2) (singleCrossing p) u v δ =
      u • TL.diagram δ P + v • TL.diagram δ Q := by
  let D : UnorientedVirtualTangleDiagram (2 + 2) := singleCrossing p
  have hD : D.IsPlanar := isPlanar_singleCrossing p
  have h₀ : P = stripMatching hD (∅ : Finset (Fin 1)) :=
    eq_stripMatching hD _ fun x => by
      rw [hP]
      exact stateSetoid_singleCrossing p ∅ _
  have h₁ : Q = stripMatching hD ({0} : Finset (Fin 1)) :=
    eq_stripMatching hD _ fun x => by
      rw [hQ]
      exact stateSetoid_singleCrossing p {0} _
  have hw : ∀ B : Finset (Fin 1), D.stateWeight u v δ B = u ^ (1 - B.card) * v ^ B.card := by
    intro B
    show u ^ (1 - B.card) * v ^ B.card *
      δ ^ ((singleCrossing p).numClosed ((singleCrossing p).smoothPartner B) + 0) = _
    rw [numClosed_singleCrossing, pow_zero, mul_one]
  show D.matchingSum u v δ = _
  rw [matchingSum_eq_sum u v δ hD, h₀, h₁]
  refine (Finset.sum_congr
    (show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide) fun _ _ => rfl).trans ((Finset.sum_pair (by decide)).trans ?_)
  rw [hw, hw]
  simp

/-- The crossing whose upper strand rises has `u` times two vertical strands and `v` times a cup
over a cap. -/
theorem matchingSum_singleCrossing_true (u v δ : R) :
    matchingSum (n := 2) (m := 2) (singleCrossing true) u v δ =
      u • 𝟙 (TLCat.of δ 2) +
        v • (TL.diagram δ PlanarMatching.cap ≫ TL.diagram δ PlanarMatching.cup) := by
  rw [TL.diagram_comp, PlanarMatching.loopCount_eq_zero fun j => j.elim0, pow_zero, one_smul,
    ← TL.diagram_id]
  exact matchingSum_singleCrossing true u v δ (by decide) (by decide)

/-- The crossing whose upper strand falls has `v` times two vertical strands and `u` times a cup
over a cap. -/
theorem matchingSum_singleCrossing_false (u v δ : R) :
    matchingSum (n := 2) (m := 2) (singleCrossing false) u v δ =
      v • 𝟙 (TLCat.of δ 2) +
        u • (TL.diagram δ PlanarMatching.cap ≫ TL.diagram δ PlanarMatching.cup) := by
  rw [TL.diagram_comp, PlanarMatching.loopCount_eq_zero fun j => j.elim0, pow_zero, one_smul,
    ← TL.diagram_id, add_comm]
  exact matchingSum_singleCrossing false u v δ (by decide) (by decide)

end Canon.UnorientedVirtualTangleDiagram
