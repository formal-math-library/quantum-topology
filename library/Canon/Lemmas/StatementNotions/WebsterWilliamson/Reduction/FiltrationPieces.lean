import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationTower
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.SpannedPieces

/-!
# Filtrations of the sheaf of a closed braid

The complex of graded pieces of a closed braid is that of a finite filtration of its sheaf. The
second page of the spectral sequence of the filtration for hypercohomology is the triply graded
homology of the braid.

## Main results

* `WebsterWilliamson.exists_spectralObject_weightPieces`
-/

open CategoryTheory Limits Triangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack SpectralObject

/-- The part of weight `v` of the second page of the spectral sequence of a filtration for
hypercohomology, if the hypercohomology of the graded pieces is spanned. -/
theorem nonempty_weightFunctor_page_iso {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (W : SpectralObject (RationalComplex S F E) EInt)
    {M : CochainComplex (RationalComplex S F E) ℤ} (e : gradedComplex W antitone_coe_neg ≅ M)
    (p j v : ℤ) (hM : ∀ p, IsSpanned ((hypercohomology S F E j).obj (M.X p))) :
    letI := Functor.ShiftSequence.tautological (hypercohomology S F E 0) ℤ
    Nonempty ((weightFunctor (Nat.card k) v).obj ((((W.mapHomologicalFunctor
      (hypercohomology S F E 0)).spectralSequence Abelian.SpectralObject.coreE₁).page 2).X (p, j)) ≅
        (((RationalComplex.weightCohomology S F E j v).mapHomologicalComplex _).obj M).homology
          p) := by
  let e₀ : shiftFunctor _ j ⋙ hypercohomology S F E 0 ≅ hypercohomology S F E j :=
    hypercohomologyShiftIso S F E j 0 ≪≫ eqToIso (by rw [add_zero])
  obtain ⟨i⟩ := nonempty_homology_weightFunctor_iso (Nat.card k) v
    (((hypercohomology S F E j).mapHomologicalComplex _).obj M) hM p
  let := Functor.ShiftSequence.tautological (hypercohomology S F E 0) ℤ
  exact ⟨(weightFunctor (Nat.card k) v).mapIso (secondPageIso W (hypercohomology S F E 0) p j ≪≫
    (HomologicalComplex.homologyFunctor _ _ p).mapIso ((NatIso.mapHomologicalComplex e₀ _).app _ ≪≫
      ((hypercohomology S F E j).mapHomologicalComplex _).mapIso e)) ≪≫ i.symm⟩

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)

/-- The graded pieces over the `ℓ`-adic integers are those of a filtration. -/
theorem exists_isGradedComplex_integralPieces :
    ∃ (B : _) (hB : constructibleComplex (braidStack w k) F (IntegerRing E) ℓ B),
      Nonempty (braidSheaf w F r ≅ (ofLattice _ _ _).obj ⟨B, hB⟩) ∧
        IsGradedComplex B (integralPieces w F r) := by
  obtain ⟨K, hK, h⟩ := exists_isGradedComplex_wordComplex w F ℓ (k := k)
  obtain ⟨hB, he⟩ := exists_braidSheaf_iso (w := w) (F := F) r
  exact ⟨_, hB, he, (hK ▸ h.shift _ : IsGradedComplex (integralBraidSheaf w F ℓ) _).map _⟩

/-- The sheaf of a closed braid has a finite filtration with the given graded pieces. **The second
page** of its spectral sequence for hypercohomology is the triply graded homology of the braid. -/
theorem exists_spectralObject_weightPieces :
    ∃ W : SpectralObject (RationalComplex (braidStack w k) F E) EInt,
      Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ braidSheaf w F r) ∧
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
      (∀ i : ℤ, Nonempty (W.graded i ≅ ((weightPieces w F r).X (-i))⟦i⟧)) ∧
      ∀ j a l : ℤ,
        letI := Functor.ShiftSequence.tautological (hypercohomology (braidStack w k) F E 0) ℤ
        Nonempty ((weightFunctor (Nat.card k) (j - a)).obj ((((W.mapHomologicalFunctor
          (hypercohomology (braidStack w k) F E 0)).spectralSequence
            Abelian.SpectralObject.coreE₁).page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
            (j + a - Multiplicative.toAdd
              (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨B, hB, ⟨e⟩, h⟩ := exists_isGradedComplex_integralPieces w F r
  obtain ⟨W, ⟨e'⟩, hW, ⟨i⟩⟩ :=
    ((hasFiltrations_plus _).fullSubcategory _).exists_spectralObject_map
      (h.liftObjectProperty hB (constructibleComplex_integralPieces w F r)) (ofLattice _ F E)
  refine ⟨W, ⟨e' ≪≫ e.symm⟩, hW, nonempty_graded_iso_shift i, fun j a l ↦ ?_⟩
  obtain ⟨e₁⟩ := nonempty_weightFunctor_page_iso W i (-l) j (j - a)
    fun p ↦ isSpanned_weightPieces r p j
  obtain ⟨e₂⟩ := nonempty_homology_weightPieces_equiv w F r j a l
  exact ⟨e₁.toLinearEquiv.trans e₂⟩

end WebsterWilliamson
