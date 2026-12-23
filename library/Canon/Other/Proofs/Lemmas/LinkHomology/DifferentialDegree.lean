import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Weights
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology

/-!
# The Khovanov differential has bidegree `(1, 0)`

For a planar diagram the undeformed differential raises the height by one and keeps the quantum
degree, so that boundaries are cycles in every bidegree.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R]

theorem degree_of_frobeniusMul_ne_zero {u v w : KhovanovLabel}
    (h : frobeniusMul (0 : R) 0 u v w ≠ 0) : w.degree + 1 = u.degree + v.degree := by
  cases u <;> cases v <;> cases w <;> simp_all [frobeniusMul, KhovanovLabel.degree]

theorem degree_of_frobeniusComul_ne_zero {u v w : KhovanovLabel}
    (h : frobeniusComul (0 : R) 0 u v w ≠ 0) : v.degree + w.degree + 1 = u.degree := by
  cases u <;> cases v <;> cases w <;> simp_all [frobeniusComul, KhovanovLabel.degree]

variable {D : UnorientedDiagram}

/-- An edge of the cube lowers the sum of the degrees of the labels by one. -/
theorem sum_degree_of_edgeCoeff_ne_zero (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {g g' : KhovanovGenerator D} (ha : a ∉ g.state) (hg : g'.state = insert a g.state)
    (hne : edgeCoeff (0 : R) 0 a g g' ≠ 0) :
    (∑ C, (g'.label C).degree) + 1 = ∑ C, (g.label C).degree := by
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
    have hmul : frobeniusMul (0 : R) 0 (l (D.circleThrough B (a, 0)))
        (l (D.circleThrough B (a, 2))) (l' (D.circleThrough (insert a B) (a, 0))) ≠ 0 := by
      simpa [edgeCoeff, hagree, h0] using hne
    have hdeg := degree_of_frobeniusMul_ne_zero hmul
    have hsum := hm.sum_classes (D.circleOf_surjective B) (D.circleOf_surjective (insert a B))
      (hrel B) (hrel _) (fun C => (l C).degree) (fun C => (l' C).degree) hw
    simp only [circleOf, Sum.elim_inl] at hsum
    linarith
  · have h0 : D.circleThrough B (a, 0) = D.circleThrough B (a, 2) := hm.rel
    have h1 : D.circleThrough (insert a B) (a, 0) ≠ D.circleThrough (insert a B) (a, 2) :=
      hm.not_rel
    have hcomul : frobeniusComul (0 : R) 0 (l (D.circleThrough B (a, 0)))
        (l' (D.circleThrough (insert a B) (a, 0)))
        (l' (D.circleThrough (insert a B) (a, 2))) ≠ 0 := by
      simpa [edgeCoeff, hagree, h0, h1] using hne
    have hdeg := degree_of_frobeniusComul_ne_zero hcomul
    have hsum := hm.sum_classes (D.circleOf_surjective (insert a B)) (D.circleOf_surjective B)
      (hrel _) (hrel B) (fun C => (l' C).degree) (fun C => (l C).degree) (fun x hx0 hx2 =>
        (hw x (fun h => (hm.rel_left_iff.1 h).elim hx0 hx2)
          (fun h => (hm.rel_left_iff.1
            ((D.circleSetoid B).trans h ((D.circleSetoid B).symm hm.rel))).elim
            hx0 hx2)).symm)
    simp only [circleOf, Sum.elim_inl] at hsum
    linarith

/-- A nonzero entry of the differential joins generators whose heights differ by one and whose
quantum degrees agree. -/
theorem degree_of_differentialCoeff_ne_zero (hD : D.IsPlanar) {g g' : KhovanovGenerator D}
    (hne : differentialCoeff (0 : R) 0 g g' ≠ 0) :
    g'.bracketHeight = g.bracketHeight + 1 ∧ g'.bracketDegree = g.bracketDegree := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨⟨ha', hg⟩, h⟩ := ite_ne_right_iff.1 ha
  have hs := sum_degree_of_edgeCoeff_ne_zero (R := R) hD ha' hg (fun h0 => h (by rw [h0, mul_zero]))
  simp only [bracketHeight, bracketDegree, hg, Finset.card_insert_of_notMem ha']
  push_cast
  constructor <;> linarith

variable (R) in
/-- On a planar diagram the Khovanov differential maps `C^{i,j}` into `C^{i+1,j}`. -/
theorem map_khovanovChains_le {D : LinkDiagram} (hD : D.IsPlanar) (i j : ℤ) :
    (khovanovChains R D i j).map (khovanovDifferential R D) ≤ khovanovChains R D (i + 1) j := by
  rintro _ ⟨v, hv, rfl⟩ g' hg'
  show Matrix.mulVec _ v g' = 0
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hne : differentialCoeff (0 : R) 0 g g' = 0
  · simp [hne]
  · refine mul_eq_zero_of_right _ (hv g fun hg => hg' ?_)
    obtain ⟨h₁, h₂⟩ := degree_of_differentialCoeff_ne_zero hD hne
    simp only [homologicalDegree, quantumDegree] at hg ⊢
    omega

variable (R) in
/-- On a planar diagram boundaries are cycles in every bidegree. -/
theorem khovanovBoundaries_le_cycles {D : LinkDiagram} (hD : D.IsPlanar) (i j : ℤ) :
    khovanovBoundaries R D i j ≤ khovanovCycles R D i j := by
  refine le_inf ?_ ?_
  · simpa [khovanovBoundaries] using map_khovanovChains_le R hD (i - 1) j
  · rintro _ ⟨v, -, rfl⟩
    exact congr($(bracketDifferential_comp_self (0 : R) 0 hD) v)

end Canon.LinkHomology
