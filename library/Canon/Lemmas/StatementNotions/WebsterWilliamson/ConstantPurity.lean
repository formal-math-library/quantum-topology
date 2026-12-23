import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Weights
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# Pure complexes that are constant on the strata

The weights of a complex on the stack of a closed braid are those of its cohomology sheaves on the
strata, if these sheaves are constant.

## Main definitions

* `WebsterWilliamson.Charts.HasConstantWeightGE v K`: the complex `K` is constant on the strata, and
  has weights at least `v`.
* `WebsterWilliamson.Charts.IsConstantPure v K`: the complex `K` is a sum of shifted constant
  sheaves on the closures of strata that is pure of weight `v`.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `K` has weights at least `v` on the strata: for the inclusion `i` of every stratum
the cohomology sheaves of `i^! K` are constant, and the eigenvalues of the Frobenius automorphism on
the fibre of the one in degree `j` have weights at least `v + j`. -/
def Charts.HasConstantWeightGE (v : ℤ) : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice fun L ↦ ∀ J j, HasStratumWeights ℓ J true L j (Set.Ici (v + j))

/-- The complex `K` is a direct summand of a sum of constant sheaves of rank one on the closures of
strata, with the shifts that make the sum shifted perverse, and it is pure of weight `v`. -/
def Charts.IsConstantPure (v : ℤ) : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice fun L ↦ ∃ (m : ℕ) (S : Fin m → Finset (Fin w.length)) (u : Fin m → (IntegerRing E)ˣ)
    (c : ℤ), (∀ i, IsWeilNumber (Nat.card k) (v - (c - (S i).card))
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i))) ∧
    Nonempty (L ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ _) (scalarAut _ (u i))
        (braidStack.letter w k '' S i)))⟦(c - (S i).card : ℤ)⟧)

variable {v : ℤ}

instance : (IsConstantPure v : ObjectProperty
    (RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (HasLattice _).IsClosedUnderIsomorphisms

variable {K : RationalComplex (braidStack w k) F E}

theorem Charts.HasConstantWeightGE.shift (h : HasConstantWeightGE v K) (a : ℤ) :
    HasConstantWeightGE (v + a) (K⟦a⟧) :=
  HasLattice.shift h a fun _ _ e h J j ↦ by
    have he : MorphismProperty.isogenies _ ℓ e.hom := ⟨e.inv, 0, by simp, by simp⟩
    have h := (h J (a + j)).shift (a := a) rfl
    rw [← add_assoc] at h
    exact h.of_isogenies he

theorem Charts.IsConstantPure.shift (h : IsConstantPure v K) (a : ℤ) :
    IsConstantPure (v + a) (K⟦a⟧) :=
  HasLattice.shift h a fun L L' e ⟨m, S, u, c, hu, ⟨e'⟩⟩ ↦
    ⟨m, S, u, c + a, fun i ↦ by convert hu i using 1; ring, ⟨e ≪≫ (shiftFunctor _ a).mapIso e' ≪≫
      (shiftFunctor _ a).mapBiproduct _ ≪≫ biproduct.mapIso fun i ↦
        (shiftFunctorAdd' _ (c - (S i).card : ℤ) a _ (by ring)).symm.app _⟩⟩

end WebsterWilliamson
