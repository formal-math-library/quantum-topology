/-
Invariance of the complex of a tangle diagram up to the parity shift of the numbers of crossings.
-/
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMoves
import Canon.Lemmas.KhovanovRozansky.ComplexCohomology
import Canon.Lemmas.Tangle.CodeChain

/-!
# The complexes of any two diagrams of a tangle

Two oriented marked diagrams `D` and `D'` of one tangle, with any numbers of crossings `c` and
`c'`, have complexes with `C(D) ≅ C(D')⟨c + c'⟩`.  The cohomology of the one in a parity is that
of the other in the parity moved by `c + c'`.

## Main results

* `StandardForms.KhovanovRozansky.complexEquiv_strict_shiftIter`: the equivalence.
* `StandardForms.KhovanovRozansky.nonempty_homology_linearEquiv_of_presents`: its effect on the
  cohomology.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky

namespace StandardForms.KhovanovRozansky

variable {k l a b : ℕ}

/-- The end points of two diagrams of one tangle are directed alike. -/
theorem out_inr_eq_of_presents (L : TangleB k l) {D D' : TangleB.PD a b} (o : D.Orientation)
    (o' : D'.Orientation) (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) (p : Fin a ⊕ Fin b) :
    o'.out (Sum.inr p) = o.out (Sum.inr p) :=
  DartMoves.out_inr_of_eqvGen (TangleB.PD.Presents.eqvGen_isCodeMove L D D' o o' hD hD') p

/-- The complexes of two marked diagrams of one tangle, with `c` and `c'` crossings, are
equivalent after the second is shifted `c + c'` times in parity. -/
theorem complexEquiv_strict_shiftIter (n : ℕ) (L : TangleB k l) {D D' : TangleB.PD a b}
    (o : D.Orientation) (o' : D'.Orientation) (m : Marking D) (m' : Marking D')
    (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (hε' : ∀ p, o'.out (Sum.inr p) = ε p) :
    ComplexEquiv (complex.strict n D o m ε hε)
      (shiftIter (D.numCrossings + D'.numCrossings) (complex.strict n D' o' m' ε hε')) := by
  have H : DartMoves n :=
    DartMoves.of_local (wiringBigonParallel n) (wiringBigonAntiparallel n) (wiringBraidMixed n)
  have e0 : ComplexEquiv
      (shiftIter D.numCrossings (Raw.dartComplex n D.toRaw o.toRaw ε))
      (shiftIter D'.numCrossings (Raw.dartComplex n D'.toRaw o'.toRaw ε)) :=
    (H.complexEquiv_of_eqvGen ε (TangleB.PD.Presents.eqvGen_isCodeMove L D D' o o' hD hD')).2 hε
  rw [dartComplex_toRaw, dartComplex_toRaw] at e0
  have e1 := e0.shiftIter D.numCrossings
  rw [← shiftIter_add, ← shiftIter_add] at e1
  have e2 : ComplexEquiv (dartComplex n D o ε)
      (shiftIter (D.numCrossings + D'.numCrossings) (dartComplex n D' o' ε)) :=
    (complexEquiv_shiftIter_of_even _ (j := 0) ⟨D.numCrossings, by omega⟩).trans e1
  exact ((H.marks D o m ε hε).trans e2).trans
    ((H.marks D' o' m' ε hε').symm.shiftIter _)

/-- The complexes of two marked diagrams of one tangle have, in the parities `e` and
`e + (c + c')`, isomorphic cohomology in every degree. -/
theorem nonempty_homology_linearEquiv_of_presents (n : ℕ) (L : TangleB k l)
    {D D' : TangleB.PD a b} (o : D.Orientation) (o' : D'.Orientation) (m : Marking D)
    (m' : Marking D') (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T)
    (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (hε' : ∀ p, o'.out (Sum.inr p) = ε p) (e : ZMod 2) (i j : ℤ) :
    Nonempty
      ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (complex n D o m ε hε)).homology i ≃ₗ[ℚ]
        (((cohomologyFunctor (e + ((D.numCrossings + D'.numCrossings : ℕ) : ZMod 2)) j
          ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (complex n D' o' m' ε hε')).homology i) := by
  obtain ⟨φ⟩ := complexEquiv_strict_shiftIter n L o o' m m' hD hD' ε hε hε'
  obtain ⟨b₁⟩ := nonempty_complexCohomology_linearEquiv
    (K := hmfComplex (complex.strict n D o m ε hε)) (Iso.refl _) e i j
  obtain ⟨b₂⟩ := nonempty_complexCohomology_linearEquiv φ e i j
  obtain ⟨s⟩ := nonempty_homology_linearEquiv_shiftIter (complex.strict n D' o' m' ε hε')
    (D.numCrossings + D'.numCrossings) e i j
  exact ⟨(b₁.symm.trans b₂).trans s⟩

end StandardForms.KhovanovRozansky
