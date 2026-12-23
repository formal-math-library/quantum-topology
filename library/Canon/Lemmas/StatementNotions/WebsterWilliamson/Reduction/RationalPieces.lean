import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ComparedWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.CrossingOrder
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.GlobalSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedReflect
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PartOfWeight
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.EquivariantExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PurePieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.SecondPage

/-!
# The weight filtration of the sheaf of a closed braid

The complex of graded pieces over the `ℓ`-adic integers gives a weight filtration of the sheaf of a
closed braid. The hypercohomology of its pieces gives triply graded homology.

## Main definitions and results

* `WebsterWilliamson.weightPieces`: the complex of graded pieces.
* `WebsterWilliamson.isGradedComplex_weightPieces`,
  `WebsterWilliamson.isPerverse_isPure_weightPieces`: the weight filtration.
* `WebsterWilliamson.nonempty_homology_weightPieces_equiv`: triply graded homology.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {M : CochainComplex (DerivedCategory.Plus (WeilSheaf S F (IntegerRing E))) ℤ}
  (hM : ∀ p, constructibleComplex S F (IntegerRing E) ℓ (M.X p))

/-- A complex of lattices gives a complex with rational coefficients. -/
def rationalComplex : CochainComplex (RationalComplex S F E) ℤ :=
  ((ofLattice S F E).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (M.liftObjectProperty _ hM)

/-- A filtration of a lattice gives a filtration with rational coefficients. -/
theorem isGradedComplex_rationalComplex
    {B : DerivedCategory.Plus (WeilSheaf S F (IntegerRing E))} (h : IsGradedComplex B M)
    (hB : constructibleComplex S F (IntegerRing E) ℓ B) :
    IsGradedComplex ((ofLattice S F E).obj ⟨B, hB⟩) (rationalComplex hM) :=
  (h.liftObjectProperty hB hM).map _

/-- The parts of the hypercohomology with rational coefficients are those of the lattices. -/
theorem nonempty_weightCohomology_rationalComplex_iso (j v : ℤ) :
    Nonempty (((RationalComplex.weightCohomology S F E j v).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (rationalComplex hM) ≅
        ((derivedPushforward S F _ j ⋙ partOfWeight (AlgebraicClosure ℚ_[ℓ])
          (Nat.card k) v).mapHomologicalComplex _).obj M) :=
  ⟨(NatIso.mapHomologicalComplex (weightCohomologyLatticeIso S F E j v) _).app
    (M.liftObjectProperty _ hM)⟩

end

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)

/-- The complex of graded pieces of a closed braid over the ring of integers, with half twists. -/
def integralPieces :
    CochainComplex (DerivedCategory.Plus (WeilSheaf (braidStack w k) F (IntegerRing E))) ℤ :=
  ((twistedExtension (braidStack w k) F ℤ_[ℓ]
    (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((shiftFunctor _ (w.length : ℤ)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (wordComplex w F ℓ))

theorem constructibleComplex_integralPieces (p : ℤ) :
    constructibleComplex _ F (IntegerRing E) ℓ ((integralPieces w F r).X p) :=
  have := IsAlgClosure.isAlgClosed k (K := F)
  constructibleComplex_extension_wordComplex _ p

/-- The complex of graded pieces of a closed braid. -/
def weightPieces : CochainComplex (RationalComplex (braidStack w k) F E) ℤ :=
  rationalComplex (constructibleComplex_integralPieces w F r)

/-- The graded pieces of a closed braid are those of a filtration of its sheaf. -/
theorem isGradedComplex_weightPieces :
    IsGradedComplex (braidSheaf w F r) (weightPieces w F r) := by
  obtain ⟨K, hK, h⟩ := exists_isGradedComplex_wordComplex w F ℓ (k := k)
  obtain ⟨hB, ⟨e⟩⟩ := exists_braidSheaf_iso (w := w) (F := F) r
  exact (isGradedComplex_rationalComplex (constructibleComplex_integralPieces w F r)
    ((hK ▸ h.shift _ : IsGradedComplex (integralBraidSheaf w F ℓ) _).map _) hB).of_iso e.symm

/-- The hypercohomology of the graded pieces of a closed braid gives its triply graded homology. -/
theorem nonempty_homology_weightPieces_equiv (i j l : ℤ) :
    Nonempty ((((RationalComplex.weightCohomology _ F E i (i - j)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (weightPieces w F r)).homology (-l) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-j)
          (i + j - Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  let K := AlgebraicClosure ℚ_[ℓ]
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
  have f := (nonempty_weightCohomology_rationalComplex_iso
    (constructibleComplex_integralPieces w F r) i (i - j)).some
  have u := (nonempty_hypercohomology_twistedExtension_iso (braidStack w k) F ℤ_[ℓ]
    (r.1 ^ (-w.length : ℤ)) i).some
  have u' := (nonempty_repExtension_partOfWeight_iso ℤ_[ℓ] K r.2 w.length (i - j)).some
  have u'' := (nonempty_hypercohomology_partOfWeight_iso
    (braidStack w k) F ℓ i K (i - j + w.length)).some
  let v : T ⋙ derivedPushforward _ F _ i ⋙ partOfWeight K (Nat.card k) (i - j) ≅
      regularWeightCohomology (braidStack w k) F ℓ K i (i - j + w.length) :=
    Functor.isoWhiskerRight u (partOfWeight K (Nat.card k) (i - j)) ≪≫
      Functor.isoWhiskerLeft (derivedPushforward _ F ℤ_[ℓ] i) u' ≪≫ u''
  have f' := (nonempty_homology_shift_wordComplex_equiv (w := w) (k := k) (F := F) (ℓ := ℓ)
    K i j l).some
  exact ⟨((HomologicalComplex.homologyFunctor _ _ (-l)).mapIso (f ≪≫
    (NatIso.mapHomologicalComplex v _).app _)).toLinearEquiv.trans f'⟩

end WebsterWilliamson
