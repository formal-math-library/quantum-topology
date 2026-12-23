import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidPerverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.FiltrationPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.SpectralObject

/-!
# The pieces of the complex of a closed braid are perverse and pure

With half twists and rational coefficients, the graded pieces of the complex of a closed braid are
shifted perverse, pure and constant on the strata. So the sheaf of the braid has a filtration with
such pieces.

## Main results

* `WebsterWilliamson.isPerverse_isPure_weightPieces`
* `WebsterWilliamson.exists_spectralObject_braidSheaf`
-/

open CategoryTheory Limits Triangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack SpectralObject

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

theorem isPerverse_isConstantPure_graded
    {W : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
    {M : CochainComplex (RationalComplex (braidStack w k) F E) ℤ} {d : ℤ}
    (e : ∀ i : ℤ, Nonempty (W.graded i ≅ (M.X (-i))⟦i⟧))
    (h : ∀ p, IsPerverse ((M.X p)⟦d - p⟧) ∧ IsConstantPure (-p) ((M.X p)⟦-p⟧)) :
    (∀ i, IsPerverse ((W.graded i)⟦d⟧)) ∧ ∀ i, IsConstantPure i (W.graded i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact IsPerverse.prop_of_iso ((shiftFunctorAdd' _ i d (d - -i) (by lia)).app _ ≪≫
      (shiftFunctor _ d).mapIso (e i).some.symm) (h (-i)).1
  · have h' := (h (-i)).2
    rw [neg_neg] at h'
    exact (IsConstantPure i).prop_of_iso (e i).some.symm h'

variable (r : SquareRoot E k)

/-- With half twists and rational coefficients, a sum of constant sheaves is shifted perverse and
pure. -/
theorem isPerverse_isPure_of_isPureSum {v : ℤ} {K : WeilComplex (braidStack w k) F ℓ}
    (hK : IsPureSum v K) (h : constructibleComplex (braidStack w k) F (IntegerRing E) ℓ
      ((twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj K)) :
    IsPerverse (((ofLattice _ _ _).obj ⟨_, h⟩ :
      RationalComplex _ F E)⟦(w.length * (n + 1) + n : ℤ)⟧) ∧
        IsConstantPure v ((ofLattice _ _ _).obj ⟨_, h⟩ : RationalComplex _ F E) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨m, S, u, hu, e⟩ := hK.exists_iso r.2
  exact ⟨isPerverse_shift_of_strata h (strataComplex_of_sum e) fun J ↦
    ⟨isLE_stratumPart_of_sum J e, isGE_stratumPart_of_sum J e⟩,
      hasLattice_ofLattice ⟨m, S, u, w.length, hu, e⟩⟩

/-- With half twists and rational coefficients, the graded pieces of the complex of a closed braid
are shifted perverse and pure. -/
theorem isPerverse_isPure_wordComplex {p : ℤ} (h : constructibleComplex (braidStack w k) F
    (IntegerRing E) ℓ ((twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
      (((wordComplex w F ℓ).X p)⟦(w.length : ℤ)⟧))) :
    IsPerverse (((ofLattice _ _ _).obj ⟨_, h⟩ :
      RationalComplex (braidStack w k) F E)⟦w.length * (n + 1) + n - p⟧) ∧
        IsConstantPure (-p) (((ofLattice _ _ _).obj ⟨_, h⟩ : RationalComplex _ F E)⟦-p⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
  let X := ((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧
  let A := constructibleComplex (braidStack w k) F (IntegerRing E) ℓ
  have hE : IsPureSum (-p) (X⟦-p⟧) := isPureSum_wordComplex (hasPurity w k F ℓ) p
  have h' : A (T.obj (X⟦-p⟧)) :=
    A.prop_of_iso ((T.commShiftIso (-p)).app X).symm (A.le_shift (-p) _ h)
  obtain ⟨h₁, h₂⟩ := isPerverse_isPure_of_isPureSum r hE h'
  let e' : (ofLattice _ F E).obj ⟨_, h'⟩ ≅ ((ofLattice _ F E).obj ⟨_, h⟩)⟦-p⟧ :=
    ofLatticeShiftIso ((T.commShiftIso (-p)).app X)
  exact ⟨IsPerverse.prop_of_iso ((shiftFunctor _ _).mapIso e' ≪≫
    (shiftFunctorAdd' _ (-p) _ _ (by ring)).symm.app _) h₁, (IsConstantPure (-p)).prop_of_iso e' h₂⟩

variable (w F)

/-- The graded pieces of a closed braid are shifted perverse and pure. -/
theorem isPerverse_isPure_weightPieces (p : ℤ) :
    IsPerverse (((weightPieces w F r).X p)⟦w.length * (n + 1) + n - p⟧) ∧
      IsConstantPure (-p) (((weightPieces w F r).X p)⟦-p⟧) :=
  have := IsAlgClosure.isAlgClosed k (K := F)
  isPerverse_isPure_wordComplex r (constructibleComplex_integralPieces w F r p)

/-- The sheaf of a closed braid has a finite filtration whose graded pieces are shifted perverse,
pure and constant on the strata. The second page of its spectral sequence for hypercohomology is the
triply graded homology of the braid. -/
theorem exists_spectralObject_braidSheaf :
    ∃ W : SpectralObject (RationalComplex (braidStack w k) F E) EInt,
      IsFiltration IsPerverse IsConstantPure (braidSheaf w F r) W ∧ ∀ j a l : ℤ,
        letI := Functor.ShiftSequence.tautological (hypercohomology (braidStack w k) F E 0) ℤ
        Nonempty ((weightFunctor (Nat.card k) (j - a)).obj ((((W.mapHomologicalFunctor
          (hypercohomology (braidStack w k) F E 0)).spectralSequence
            Abelian.SpectralObject.coreE₁).page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
            (j + a - Multiplicative.toAdd
              (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨W, hW, hb, hg, hp⟩ := exists_spectralObject_weightPieces w F r
  have h := isPerverse_isConstantPure_graded hg (isPerverse_isPure_weightPieces w F r)
  exact ⟨W, ⟨hW, hb, ⟨_, isPerverse_braidSheaf w F r, h.1⟩, h.2⟩, hp⟩

end WebsterWilliamson
