import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.LinkHomology.Khovanov.Homology

/-!
# Khovanov homology of adequate diagrams in the extreme heights

The homology of a diagram lives in the homological degrees from `-n₋` to `n₊`. For an `A`-adequate
diagram the state with no `1`-smoothing and every circle labelled `x` is a cocycle that is no
coboundary, so the lower bound is attained; for a planar `B`-adequate diagram so is the upper
one, by the state with only `1`-smoothings and every circle labelled `1`.
-/

namespace Canon.LinkHomology

open KhovanovGenerator UnorientedDiagram

variable {R : Type*} [CommRing R] {D : LinkDiagram}

/-- Nonzero homology only occurs in homological degrees from `-n₋` to `n₊`. -/
theorem mem_Icc_of_nontrivial_khovanovHomology {i j : ℤ}
    [Nontrivial (khovanovHomology R D i j)] :
    i ∈ Set.Icc (-(D.numNegative : ℤ)) ((D.numCrossings : ℤ) - D.numNegative) := by
  by_contra hi
  obtain ⟨x, hx⟩ := exists_ne (0 : khovanovHomology R D i j)
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine hx ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  have h0 : v = 0 := funext fun g => hv.1 g fun hg => hi ?_
  · show v ∈ khovanovBoundaries R D i j
    rw [h0]
    exact Submodule.zero_mem _
  · have hc : g.state.card ≤ D.numCrossings := by
      simpa using g.state.card_le_univ
    rw [← hg.1, homologicalDegree, bracketHeight, Set.mem_Icc]
    omega

/-- A cycle with a coordinate that vanishes on all coboundaries and not on it gives nonzero
homology. -/
theorem nontrivial_khovanovHomology {i j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → R}
    {g : KhovanovGenerator D.toUnorientedDiagram} (hv : v ∈ khovanovCycles R D i j) (hg : v g ≠ 0)
    (hb : ∀ w ∈ khovanovBoundaries R D i j, w g = 0) :
    Nontrivial (khovanovHomology R D i j) :=
  nontrivial_of_ne (Submodule.Quotient.mk ⟨v, hv⟩) 0 fun h => by
    have h' := (Submodule.Quotient.mk_eq_zero _).1 h
    exact hg (hb v h')

/-- An `A`-adequate diagram has nonzero homology in homological degree `-n₋`. -/
theorem exists_nontrivial_of_isAAdequate [Nontrivial R] (hA : D.IsAAdequate) :
    ∃ j, Nontrivial (khovanovHomology R D (-(D.numNegative : ℤ)) j) := by
  classical
  let g₀ : KhovanovGenerator D.toUnorientedDiagram := ⟨∅, fun _ => .x⟩
  refine ⟨g₀.quantumDegree,
    nontrivial_khovanovHomology (v := Pi.single g₀ 1) (g := g₀) ⟨fun g hg => ?_, ?_⟩ (by simp) ?_⟩
  · refine Pi.single_eq_of_ne (fun h => hg ?_) 1
    subst h
    simp [g₀, homologicalDegree, bracketHeight]
  · show khovanovDifferential R D _ = 0
    funext g'
    rw [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    show differentialCoeff (0 : R) 0 g₀ g' = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · have hne : D.circleThrough g₀.state (a, 0) ≠ D.circleThrough g₀.state (a, 2) := fun e =>
        hA a ((mem_closureUnder_iff D.edge_injective
          (D.smoothPartner_involutive _).injective).2 ((D.circleThrough_eq_iff _).1 e))
      refine mul_eq_zero_of_right _ ?_
      unfold edgeCoeff
      simp only [hne, ne_eq, not_false_eq_true, if_true]
      split_ifs
      · generalize g'.label _ = c
        cases c <;> rfl
      · rfl
    · rfl
  · rintro w ⟨u, hu, rfl⟩
    have h0 : u = 0 := funext fun g => hu g fun hg => by
      have := hg.1
      simp only [homologicalDegree, bracketHeight] at this
      omega
    simp [h0]

/-- A planar `B`-adequate diagram has nonzero homology in homological degree `n₊`. -/
theorem exists_nontrivial_of_isBAdequate [Nontrivial R] (hp : D.IsPlanar) (hB : D.IsBAdequate) :
    ∃ j, Nontrivial (khovanovHomology R D ((D.numCrossings : ℤ) - D.numNegative) j) := by
  classical
  let g₁ : KhovanovGenerator D.toUnorientedDiagram := ⟨Finset.univ, fun _ => .one⟩
  refine ⟨g₁.quantumDegree,
    nontrivial_khovanovHomology (v := Pi.single g₁ 1) (g := g₁) ⟨fun g hg => ?_, ?_⟩ (by simp) ?_⟩
  · refine Pi.single_eq_of_ne (fun h => hg ?_) 1
    subst h
    simp [g₁, homologicalDegree, bracketHeight]
  · show khovanovDifferential R D _ = 0
    funext g'
    rw [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    show differentialCoeff (0 : R) 0 g₁ g' = 0
    exact Finset.sum_eq_zero fun a _ => if_neg fun h => h.1 (Finset.mem_univ a)
  · rintro w ⟨u, -, rfl⟩
    show ∑ g, differentialCoeff (0 : R) 0 g g₁ * u g = 0
    refine Finset.sum_eq_zero fun g _ => mul_eq_zero_of_left ?_ _
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · refine mul_eq_zero_of_right _ ?_
      have hne : ¬ D.stateSetoid g₁.state (a, 0) (a, 2) := fun e =>
        hB a ((mem_closureUnder_iff D.edge_injective
          (D.smoothPartner_involutive _).injective).2 e)
      have hsame : D.circleThrough g.state (a, 0) = D.circleThrough g.state (a, 2) := by
        rcases hp.isMerge_or_isMerge h.1 with ⟨-, hm⟩ | ⟨hr, -⟩
        · rw [← h.2] at hm
          exact absurd hm.rel hne
        · exact (D.circleThrough_eq_iff _).2 hr
      have hne' : D.circleThrough g₁.state (a, 0) ≠ D.circleThrough g₁.state (a, 2) := fun e =>
        hne ((D.circleThrough_eq_iff _).1 e)
      unfold edgeCoeff
      simp only [hsame, hne', ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false]
      split_ifs
      · generalize g.label _ = c
        cases c <;> simp [g₁, frobeniusComul]
      · rfl
    · rfl

/-- An `A`-adequate diagram has no more negative crossings than a diagram with the same
homology. -/
theorem numNegative_le_of_isAAdequate {D' : LinkDiagram}
    (h : ∀ i j, Nonempty (khovanovHomology ℤ D i j ≃+ khovanovHomology ℤ D' i j))
    (hA : D.IsAAdequate) : D.numNegative ≤ D'.numNegative := by
  obtain ⟨j, hj⟩ := exists_nontrivial_of_isAAdequate (R := ℤ) hA
  obtain ⟨E⟩ := h (-(D.numNegative : ℤ)) j
  have := E.toEquiv.symm.nontrivial
  have := (mem_Icc_of_nontrivial_khovanovHomology (R := ℤ) (D := D') (j := j)
    (i := -(D.numNegative : ℤ))).1
  omega

/-- A planar `B`-adequate diagram has no more positive crossings than a diagram with the same
homology. -/
theorem numPositive_le_of_isBAdequate {D' : LinkDiagram}
    (h : ∀ i j, Nonempty (khovanovHomology ℤ D i j ≃+ khovanovHomology ℤ D' i j))
    (hp : D.IsPlanar) (hB : D.IsBAdequate) : D.numPositive ≤ D'.numPositive := by
  obtain ⟨j, hj⟩ := exists_nontrivial_of_isBAdequate (R := ℤ) hp hB
  obtain ⟨E⟩ := h ((D.numCrossings : ℤ) - D.numNegative) j
  have := E.toEquiv.symm.nontrivial
  have := (mem_Icc_of_nontrivial_khovanovHomology (R := ℤ) (D := D') (j := j)
    (i := (D.numCrossings : ℤ) - D.numNegative)).2
  have := D.numPositive_add_numNegative
  have := D'.numPositive_add_numNegative
  omega

end Canon.LinkHomology
