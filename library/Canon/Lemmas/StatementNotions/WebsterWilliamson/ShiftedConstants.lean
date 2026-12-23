import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantIsogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Lattices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible

/-!
# Constant sheaves on the closures of the strata

## Main definitions

* `WebsterWilliamson.stratumSheaf k F S u`: the constant sheaf of rank one on the closure of a
  stratum of the stack of a closed braid.

## Main results

* `WebsterWilliamson.not_isZero_locallyConstantSheaf`: it is not zero.
* `WebsterWilliamson.isLE_stratumPart_constant`, `WebsterWilliamson.isGE_stratumPart_constant`: the
  degrees of its shifts on the strata.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- A shifted lattice is a lattice in the shifted complex. -/
theorem hasLattice_ofLattice_shift {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type}
    [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    {P : ObjectProperty (Plus (WeilSheaf S F (IntegerRing E)))}
    {X : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory} {a : ℤ} (hX : P (X.obj⟦a⟧)) :
    HasLattice P (((ofLattice S F E).obj X)⟦a⟧) :=
  hasLattice_iff.2 ⟨⟨X.obj⟦a⟧, (constructibleComplex S F _ ℓ).le_shift a _ X.property⟩, hX,
    ⟨.ofIso (ofLatticeShiftIso (Iso.refl _)).symm⟩⟩

section

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (k : Type) [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (S : Finset (Fin w.length)) (u : (IntegerRing E)ˣ)

/-- The constant sheaf of rank one on the closure of the stratum `S` on which the geometric
Frobenius automorphism acts by the unit `u`. -/
def stratumSheaf : RationalComplex (braidStack w k) F E :=
  (ofLattice _ F E).obj ⟨(Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
    (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) (braidStack.letter w k '' S)),
      (isConstructible_quotients ℓ _ _).constructibleComplex⟩

/-- The constant sheaf on the closure of a stratum is not zero. -/
theorem not_isZero_locallyConstantSheaf : ¬ IsZero (stratumSheaf k F S u) := fun h ↦ by
  obtain ⟨m, hm⟩ := isZero_ofLattice_iff.1 h
  let A := constructibleComplex (braidStack w k) F (IntegerRing E) ℓ
  let V := locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
    (braidStack.letter w k '' S)
  let e : (A.ι ⋙ Plus.homologyFunctor _ 0).obj ⟨(Plus.singleFunctor _ 0).obj V,
      (isConstructible_quotients ℓ _ _).constructibleComplex⟩ ≅ V :=
    (singleFunctorCompHomologyFunctorIso _ 0).app V
  exact pow_smul_id_locallyConstantSheaf_ne_zero u S m (nsmul_id_eq_zero_of_iso e hm)

variable {k F S u}

/-- A lattice in a shift of the constant sheaf. -/
theorem hasLattice_stratumSheaf {P : ObjectProperty (Plus (WeilSheaf (braidStack w k) F
      (IntegerRing E)))} (a : ℤ) (hP : P (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) (braidStack.letter w k '' S)))⟦a⟧)) :
    HasLattice P ((stratumSheaf k F S u)⟦a⟧) := by
  rw [stratumSheaf]
  exact hasLattice_ofLattice_shift hP

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}
  (J S : Finset (Fin w.length)) (u : Oˣ) (a : ℤ)

/-- The restriction `i^*` of a shifted constant sheaf to a stratum. -/
theorem isLE_stratumPart_constant {i : ℤ} (hi : S ⊆ J → -a ≤ i) :
    (stratumPart J false (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
      (scalarAut _ u) (braidStack.letter w k '' S)))⟦a⟧)).IsLE i :=
  isLE_stratumPart_of_iso hi (nonempty_stratumPart_false_iso J S _ _ a)

variable [IsAlgClosed F] [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The restriction `i^!` of a shifted constant sheaf to a stratum. -/
theorem isGE_stratumPart_constant {i : ℤ} (hi : S ⊆ J → i ≤ 2 * (J \ S).card - a) :
    (stratumPart J true (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
      (scalarAut _ u) (braidStack.letter w k '' S)))⟦a⟧)).IsGE i := by
  have hq : ((Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit : Oˣ) : O) =
    Nat.card k := by simp
  exact isGE_stratumPart_of_iso (fun h ↦ (hi h).trans_eq (by ring))
    (nonempty_stratumPart_true_iso J S u a hq)

end WebsterWilliamson
