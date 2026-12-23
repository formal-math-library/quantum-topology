import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovChains
import Mathlib.Algebra.Ring.Parity

/-!
# Degrees in Lee's complex

Lee's differential raises the height by one and the quantum degree by `0` or `4`. The oriented
resolution of a diagram with `n` crossings and `k` components has as many circles as `n + k`,
up to an even number.
-/

open Finset

namespace Canon

namespace LinkHomology

open UnorientedDiagram KhovanovGenerator

lemma lee_degree_of_frobeniusMul_ne_zero {u v w : KhovanovLabel}
    (h : frobeniusMul (0 : ℚ) 1 u v w ≠ 0) :
    w.degree + 1 = u.degree + v.degree ∨ w.degree + 1 = u.degree + v.degree + 4 := by
  cases u <;> cases v <;> cases w <;> simp_all [frobeniusMul, KhovanovLabel.degree]

lemma lee_degree_of_frobeniusComul_ne_zero {u v w : KhovanovLabel}
    (h : frobeniusComul (0 : ℚ) 1 u v w ≠ 0) :
    v.degree + w.degree + 1 = u.degree ∨ v.degree + w.degree + 1 = u.degree + 4 := by
  cases u <;> cases v <;> cases w <;> simp_all [frobeniusComul, KhovanovLabel.degree]

variable {D : UnorientedDiagram}

/-- An edge of Lee's cube changes the sum of the degrees of the labels by `-1` or `3`. -/
theorem lee_sum_degree_of_edgeCoeff_ne_zero (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {g g' : KhovanovGenerator D} (ha : a ∉ g.state) (hg : g'.state = insert a g.state)
    (hne : edgeCoeff (0 : ℚ) 1 a g g' ≠ 0) :
    (∑ C, (g'.label C).degree) + 1 = ∑ C, (g.label C).degree ∨
      (∑ C, (g'.label C).degree) + 1 = (∑ C, (g.label C).degree) + 4 := by
  classical
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  subst hg
  have hagree : AgreeAwayFrom a ⟨B, l⟩ ⟨insert a B, l'⟩ := by
    by_contra hn
    exact hne (by simp [edgeCoeff, hn])
  have hrel : ∀ (S : Finset (Fin D.numCrossings)) x y,
      D.circleSetoid S x y ↔ D.circleOf S x = D.circleOf S y := fun _ _ _ => Iff.rfl
  have hw : ∀ x, ¬ D.circleSetoid B x (.inl (a, 0)) → ¬ D.circleSetoid B x (.inl (a, 2)) →
      (l (D.circleOf B x)).degree = (l' (D.circleOf (insert a B) x)).degree := by
    rintro (x | i) h0 h2
    · exact congrArg _ (hagree.1 x h0 h2)
    · exact congrArg _ (hagree.2 i)
  rcases hD.isSaddle ha with hm | hm
  · have h0 : D.circleThrough B (a, 0) ≠ D.circleThrough B (a, 2) := hm.not_rel
    have hmul : frobeniusMul (0 : ℚ) 1 (l (D.circleThrough B (a, 0)))
        (l (D.circleThrough B (a, 2))) (l' (D.circleThrough (insert a B) (a, 0))) ≠ 0 := by
      simpa [edgeCoeff, hagree, h0] using hne
    have hsum := hm.sum_classes (D.circleOf_surjective B) (D.circleOf_surjective (insert a B))
      (hrel B) (hrel _) (fun C => (l C).degree) (fun C => (l' C).degree) hw
    simp only [circleOf, Sum.elim_inl] at hsum
    rcases lee_degree_of_frobeniusMul_ne_zero hmul with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · have h0 : D.circleThrough B (a, 0) = D.circleThrough B (a, 2) := hm.rel
    have h1 : D.circleThrough (insert a B) (a, 0) ≠ D.circleThrough (insert a B) (a, 2) :=
      hm.not_rel
    have hcomul : frobeniusComul (0 : ℚ) 1 (l (D.circleThrough B (a, 0)))
        (l' (D.circleThrough (insert a B) (a, 0)))
        (l' (D.circleThrough (insert a B) (a, 2))) ≠ 0 := by
      simpa [edgeCoeff, hagree, h0, h1] using hne
    have hsum := hm.sum_classes (D.circleOf_surjective (insert a B)) (D.circleOf_surjective B)
      (hrel _) (hrel B) (fun C => (l' C).degree) (fun C => (l C).degree) (fun x hx0 hx2 =>
        (hw x (fun h => (hm.rel_left_iff.1 h).elim hx0 hx2)
          (fun h => (hm.rel_left_iff.1 ((D.circleSetoid B).trans h
            ((D.circleSetoid B).symm hm.rel))).elim hx0 hx2)).symm)
    simp only [circleOf, Sum.elim_inl] at hsum
    rcases lee_degree_of_frobeniusComul_ne_zero hcomul with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

/-- An entry of Lee's differential raises the height by one and the quantum degree by `0` or
`4`. -/
theorem lee_degree_of_differentialCoeff_ne_zero (hD : D.IsPlanar) {g g' : KhovanovGenerator D}
    (hne : differentialCoeff (0 : ℚ) 1 g g' ≠ 0) :
    g'.bracketHeight = g.bracketHeight + 1 ∧
      (g'.bracketDegree = g.bracketDegree ∨ g'.bracketDegree = g.bracketDegree + 4) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨⟨ha', hg⟩, h⟩ := ite_ne_right_iff.1 ha
  have hs := lee_sum_degree_of_edgeCoeff_ne_zero hD ha' hg (fun h0 => h (by rw [h0, mul_zero]))
  simp only [bracketHeight, bracketDegree, hg, Finset.card_insert_of_notMem ha']
  push_cast
  exact ⟨rfl, hs.imp (fun h => by linarith) fun h => by linarith⟩

end LinkHomology

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The pairing of the slots that smooths the crossings in `S` along the orientation and runs
straight through the others. -/
def partlyOrientedPartner (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if x.1 ∈ S then D.smoothPartner (univ.filter fun c => D.isPositive c = false) x
  else D.opposite x

lemma partlyOrientedPartner_involutive (S : Finset (Fin D.numCrossings)) :
    Function.Involutive (D.partlyOrientedPartner S) := by
  intro x
  by_cases h : x.1 ∈ S
  · simp only [partlyOrientedPartner, h, if_true]
    rw [if_pos (by simpa [UnorientedDiagram.smoothPartner] using h)]
    exact D.smoothPartner_involutive _ x
  · simp only [partlyOrientedPartner, h, if_false]
    rw [if_neg (by simpa [UnorientedDiagram.opposite] using h)]
    obtain ⟨c, s⟩ := x
    simp only [UnorientedDiagram.opposite, Prod.mk.injEq, true_and]
    clear h
    revert s
    decide

lemma isOutgoing_partlyOrientedPartner (S : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (D.partlyOrientedPartner S x) = !D.isOutgoing x := by
  obtain ⟨c, s⟩ := x
  by_cases h : c ∈ S
  · simp only [partlyOrientedPartner, h, if_true]
    cases hp : D.isPositive c <;> fin_cases s <;>
      simp [isOutgoing, UnorientedDiagram.smoothPartner, hp]
  · simp only [partlyOrientedPartner, h, if_false]
    cases hp : D.isPositive c <;> fin_cases s <;>
      simp [isOutgoing, UnorientedDiagram.opposite, hp]

/-- Smoothing one more crossing along the orientation changes the number of classes by one. -/
lemma card_quotient_insert (S : Finset (Fin D.numCrossings)) {a : Fin D.numCrossings}
    (ha : a ∉ S) :
    Even (Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner (insert a S)))) +
      Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner S))) + 1) := by
  have hout : ∀ s, D.isOutgoing (a, s) = ![false, D.isPositive a, true, !D.isPositive a] s :=
    fun _ => rfl
  have key := LinkHomology.isMerge_or_isMerge_of_alternating D.isOutgoing D.edge_edge
    (D.partlyOrientedPartner_involutive S) D.edge_outgoing
    (D.isOutgoing_partlyOrientedPartner S) (D.partlyOrientedPartner_involutive (insert a S))
    (D.isOutgoing_partlyOrientedPartner _) (p := (a, 2))
    (q := (a, if D.isPositive a then 1 else 3)) (hout 2)
    (by rw [hout]; cases D.isPositive a <;> rfl)
    (by cases D.isPositive a <;> simp)
    (by cases hp : D.isPositive a <;>
      simp [partlyOrientedPartner, ha, UnorientedDiagram.smoothPartner,
        UnorientedDiagram.opposite, hp])
    (by cases hp : D.isPositive a <;>
      simp [partlyOrientedPartner, ha, UnorientedDiagram.smoothPartner,
        UnorientedDiagram.opposite, hp])
    (by
      rintro ⟨c, s⟩ h0 h1 h2 h3
      have hc : c ≠ a := by
        rintro rfl
        cases hp : D.isPositive c <;> fin_cases s <;>
          simp [partlyOrientedPartner, ha, UnorientedDiagram.opposite, hp] at h0 h1 h2 h3
      simp [partlyOrientedPartner, hc])
  obtain ⟨-, h⟩ | ⟨-, h⟩ := key <;> have hc := h.card_quotient
  · exact ⟨Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner S))), by omega⟩
  · exact ⟨Nat.card (Quotient (generatedSetoid D.edge
      (D.partlyOrientedPartner (insert a S)))), by omega⟩

/-- The numbers of Seifert circles, crossings and components add up to an even number. -/
theorem even_numSeifertCircles_add :
    Even (D.numSeifertCircles + D.numCrossings + D.numComponents) := by
  have key : ∀ S : Finset (Fin D.numCrossings),
      Even (Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner S))) + S.card +
        Nat.card (Quotient (generatedSetoid D.edge (D.partlyOrientedPartner ∅)))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨_, by rw [card_empty, add_zero]⟩
    | insert a S ha ih =>
      have := D.card_quotient_insert S ha
      rw [card_insert_of_notMem ha]
      rw [Nat.even_iff] at *
      omega
  have h₁ : D.partlyOrientedPartner univ =
      D.smoothPartner (univ.filter fun c => D.isPositive c = false) :=
    funext fun _ => if_pos (mem_univ _)
  have h₂ : D.partlyOrientedPartner ∅ = D.opposite := funext fun _ => if_neg (notMem_empty _)
  have h := key univ
  rw [h₁, h₂, card_univ, Fintype.card_fin] at h
  rw [numSeifertCircles, D.stateCircles_eq, UnorientedDiagram.numComponents,
    numClassesUnder_eq_card_quotient D.edge_injective
      (f := D.edge) (g := D.opposite) (by
        intro x y hxy
        obtain ⟨c, s⟩ := x
        obtain ⟨c', s'⟩ := y
        simpa [UnorientedDiagram.opposite] using hxy)]
  rw [Nat.even_iff] at *
  simp only [UnorientedDiagram.stateSetoid] at *
  omega

end LinkDiagram

end Canon
