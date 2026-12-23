import Canon.Lemmas.SharedLemmas.Bridges.CodeRealisation
import Canon.Lemmas.Diagram.TurnOver
import Canon.Lemmas.StandardForms.VirtualAlexander.Invariance
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# The determinant of a signed Gauss code and the generalised Alexander polynomial

The proofs about the generalised Alexander polynomial work with
`Reidemeister.GaussCode.codeAlexander`, a determinant attached to a signed Gauss code.  The official
notion is `Virtual.OrientedDiagram.generalizedAlexanderPolynomial`, attached to a diagram of a
virtual link.  The two agree for all inputs.  The polynomial of a diagram at `s`, `t` is the
determinant of the code of its classical crossings at `s⁻¹`, `t⁻¹`, times `-1` to the number of
components, and every signed Gauss code is the code of the classical crossings of some diagram.

## Main results

* `SharedLemmas.CodeAlexander.generalizedAlexanderPolynomial_eq_codeAlexander`: the official notion in
  terms of the determinant.
* `SharedLemmas.CodeAlexander.codeAlexander_eq_generalizedAlexanderPolynomial`,
  `SharedLemmas.CodeAlexander.exists_codeAlexander_eq_generalizedAlexanderPolynomial`: the determinant
  in terms of the official notion.
-/

open Diagram Reidemeister GaussCode Virtual

universe u

namespace SharedLemmas.CodeAlexander

/-- Following the strands of an oriented diagram code in both directions runs through each component
of its Gauss code twice. -/
theorem numCycles_strand_eq_two_mul (P : PD) (o : P.Orientation) :
    numCycles (P.oppPerm * P.edgePerm) = 2 * numCycles (gaussOfPD P o).nxt := by
  have hopp : ∀ d, pdPassage P (P.opp d) = pdPassage P d := fun d => by
    refine Prod.ext rfl ?_
    have h : ∀ (i : ZMod 4) (w : Bool), (decide (i + 2 = 1 ∨ i + 2 = 3) == w) =
        (decide (i = 1 ∨ i = 3) == w) := by decide
    show P.isOver (d.1, d.2 + 2) = P.isOver (d.1, d.2)
    rw [P.isOver_eq, P.isOver_eq, h]
  let e : P.Dart ≃ (P.Crossing × Bool) ⊕ (P.Crossing × Bool) :=
    { toFun := fun d => if o.out d = true then Sum.inl (pdPassage P d)
        else Sum.inr (pdPassage P d)
      invFun := Sum.elim (pdOutDart P o) (pdInDart P o)
      left_inv := fun d => by
        cases h : o.out d
        · simp [h, pdInDart_pdPassage P o d h]
        · simp [h, pdOutDart_pdPassage P o d h]
      right_inv := fun q => by
        rcases q with q | q
        · simp [out_pdOutDart, pdPassage_pdOutDart]
        · simp [out_pdInDart, pdPassage_pdInDart] }
  have he : ∀ d, e d = if o.out d = true then Sum.inl (pdPassage P d)
      else Sum.inr (pdPassage P d) := fun _ => rfl
  rw [numCycles_eq_of_conj e (P.oppPerm * P.edgePerm)
    (Equiv.Perm.sumCongr (gaussOfPD P o).nxt (gaussOfPD P o).nxt⁻¹) fun d => ?_,
    numCycles_sumCongr, numCycles_inv, two_mul]
  have hd : (P.oppPerm * P.edgePerm) d = P.opp (P.edge d) := rfl
  rw [hd, he, he, o.out_opp, o.out_edge, hopp]
  cases h : o.out d
  · simp [← gaussOfPD_nxt_symm_pdPassage P o d h]
  · simp [← gaussOfPD_nxt_pdPassage P o d h]

/-- The code of the classical crossings of a diagram has as many components as the diagram. -/
theorem componentCount_diagramCode (X : OrientedDiagram) :
    Arrow.componentCount (Arrow.diagramCode X) = X.code.numComponentsB := by
  refine (Arrow.componentCount_of_deletion
    (GaussCode.classicalCode_embeds (gaussOfPD X.code X.orientation) X.isVirtual)
    (Finset.nodup_toList _) fun c => ?_).symm.trans ?_
  · refine GaussCode.mem_virtualList.trans ⟨fun hc b hb => ?_, fun h => ?_⟩
    · rw [← hb, b.2] at hc
      exact Bool.noConfusion hc
    · by_contra hc
      exact h ⟨c, by simpa using hc⟩ rfl
  · show numCycles (gaussOfPD X.code X.orientation).nxt + X.code.loops =
      numCycles (X.code.oppPerm * X.code.edgePerm) / 2 + X.code.loops
    rw [numCycles_strand_eq_two_mul X.code X.orientation]
    omega

variable {R : Type*} [CommRing R]

/-- The official polynomial of a diagram is the determinant of the code of its classical crossings
at the inverse units, times `-1` to the number of components. -/
theorem generalizedAlexanderPolynomial_eq_codeAlexander (X : OrientedDiagram) (s t : Rˣ) :
    X.generalizedAlexanderPolynomial s t =
      (-1) ^ X.code.numComponentsB * codeAlexander s⁻¹ t⁻¹ (Arrow.diagramCode X) := by
  rw [← componentCount_diagramCode]
  exact StandardForms.VirtualAlexander.generalizedAlexanderPolynomial_eq_neg_one_pow_mul X s t

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The determinant of a signed Gauss code is the official polynomial, at the inverse units, of any
diagram whose classical crossings have this code, times `-1` to the number of components. -/
theorem codeAlexander_eq_generalizedAlexanderPolynomial {G : GaussCode C} {X : OrientedDiagram}
    {e : C ≃ X.ClassicalCrossing} (h : Arrow.diagramCode X = G.map e) (a b : Rˣ) :
    codeAlexander a b G =
      (-1) ^ X.code.numComponentsB * X.generalizedAlexanderPolynomial a⁻¹ b⁻¹ := by
  rw [generalizedAlexanderPolynomial_eq_codeAlexander, inv_inv, inv_inv, h, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  exact codeAlexander_eq_of_embeds a b (Arrow.embeds_map G e) e.surjective

/-- Every signed Gauss code is that of the classical crossings of a diagram, so its determinant is
always a value of the official polynomial, up to the sign given by the number of components. -/
theorem exists_codeAlexander_eq_generalizedAlexanderPolynomial (G : GaussCode C) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e ∧
      ∀ (R : Type u) [CommRing R] (a b : Rˣ), codeAlexander a b G =
        (-1) ^ X.code.numComponentsB * X.generalizedAlexanderPolynomial a⁻¹ b⁻¹ := by
  obtain ⟨X, e, h⟩ := CodeRealisation.exists_diagramCode_eq_map G
  exact ⟨X, e, h, fun R _ => codeAlexander_eq_generalizedAlexanderPolynomial h⟩

end SharedLemmas.CodeAlexander
