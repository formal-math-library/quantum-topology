/-
Without a condition on the numbers of crossings the complex is no invariant of the tangle.
-/
import Canon.KhovanovRozansky.DiagramPotential
import Canon.Lemmas.StandardForms.KhovanovRozansky.KinkedCircle
import Canon.Lemmas.StandardForms.KhovanovRozansky.Shifted

/-!
# A diagram of the unknot with an odd number of crossings

With no shift of the `ℤ/2`-grading for the crossings, the complex of the round circle has its
cohomology in odd parity and the complex of the circle with one kink in even parity.  So for
every `n ≥ 1` the complexes of two diagrams of one tangle need not be isomorphic.

## Main results

* `StandardForms.KhovanovRozansky.exists_presents_complex_not_iso`: the counterexample.
* `StandardForms.KhovanovRozansky.not_forall_nonempty_complex_iso`: invariance without a shift
  and without a condition on the numbers of crossings fails.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky

namespace StandardForms.KhovanovRozansky

/-- For every `n ≥ 1` two marked diagrams of one tangle, with the end points directed alike, have
complexes that are not isomorphic in the homotopy category. -/
theorem exists_presents_complex_not_iso (n : ℕ) (hn : 0 < n) :
    ∃ (L : TangleB 0 1) (D D' : TangleB.PD 0 0) (o : D.Orientation) (o' : D'.Orientation)
      (m : Marking D) (m' : Marking D') (ε : Fin 0 ⊕ Fin 0 → Bool)
      (hε : ∀ p, o.out (Sum.inr p) = ε p) (hε' : ∀ p, o'.out (Sum.inr p) = ε p),
      (∃ T : TangleB 0 1, L.FixedEndIsotopic T ∧ D.Presents o T) ∧
      (∃ T : TangleB 0 1, L.FixedEndIsotopic T ∧ D'.Presents o' T) ∧
      IsEmpty ((HomotopyCategory.quotient _ _).obj (complex n D o m ε hε) ≅
        (HomotopyCategory.quotient _ _).obj (complex n D' o' m' ε hε')) := by
  obtain ⟨L, D, D', o, o', hD, hD', hc, hl, hc'⟩ := exists_presents_circle_kinked
  refine ⟨L, D, D', o, o', Marking.minimal D, Marking.minimal D', fun p => o.out (Sum.inr p),
    fun _ => rfl, fun p => isEmptyElim p, hD, hD', ⟨fun φ => ?_⟩⟩
  have hd := finrank_complexCohomology_of_loops_eq_one n D.toLinkCode hc hl D o
    (fun p => o.out (Sum.inr p)) (fun _ => rfl) hc hl (Iso.refl _)
  obtain ⟨ψ⟩ := nonempty_homology_linearEquiv_of_presents n L o o' (Marking.minimal D)
    (Marking.minimal D') hD hD' (fun p => o.out (Sum.inr p)) (fun _ => rfl)
    (fun p => isEmptyElim p) 0 0 (1 - n)
  obtain ⟨b₀⟩ := nonempty_complexCohomology_linearEquiv
    (K := complex n D o (Marking.minimal D) (fun p => o.out (Sum.inr p)) fun _ => rfl)
    (Iso.refl _) 0 0 (1 - n)
  obtain ⟨b₁⟩ := nonempty_complexCohomology_linearEquiv
    (K := complex n D o (Marking.minimal D) (fun p => o.out (Sum.inr p)) fun _ => rfl)
    (Iso.refl _) 1 0 (1 - n)
  obtain ⟨b₂⟩ := nonempty_complexCohomology_linearEquiv φ 1 0 (1 - n)
  have h1 : (0 : ZMod 2) + ((D.numCrossings + D'.numCrossings : ℕ) : ZMod 2) = 1 := by
    rw [hc, hc']
    decide
  rw [h1] at ψ
  have h10 := ((b₂.trans ψ.symm).trans b₀.symm).finrank_eq
  rw [hd, hd, if_pos ⟨rfl, rfl, 0, hn, by push_cast; ring⟩,
    if_neg fun h => absurd h.2.1 (by decide)] at h10
  exact one_ne_zero h10

/-- Invariance of the complex without a shift of parity and without a condition on the numbers
of crossings is false for every `n ≥ 1`. -/
theorem not_forall_nonempty_complex_iso (n : ℕ) (hn : 0 < n) :
    ¬ ∀ (k l a b : ℕ) (L : TangleB k l) (D D' : TangleB.PD a b) (o : D.Orientation)
      (o' : D'.Orientation) (m : Marking D) (m' : Marking D')
      (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
      (hε' : ∀ p, o'.out (Sum.inr p) = ε p),
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T) →
      (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) →
      Nonempty ((HomotopyCategory.quotient _ _).obj (complex n D o m ε hε) ≅
        (HomotopyCategory.quotient _ _).obj (complex n D' o' m' ε hε')) := by
  intro h
  obtain ⟨L, D, D', o, o', m, m', ε, hε, hε', hD, hD', hno⟩ :=
    exists_presents_complex_not_iso n hn
  exact (h 0 1 0 0 L D D' o o' m m' ε hε hε' hD hD').elim hno.false

end StandardForms.KhovanovRozansky
