import Canon.Lemmas.StatementNotions.WebsterWilliamson.Lattices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SupportStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataFunctor
import Canon.StatementNotions.WebsterWilliamson.Charts.Weights

/-!
# Shifts of complexes with weights

The shift of a complex by `a` has weights that are larger by `a`.

## Main results

* `WebsterWilliamson.Charts.HasWeightLE.shift`
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson

open Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance : (IsPerverse : ObjectProperty
    (RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (HasLattice _).IsClosedUnderIsomorphisms

variable {v : ℤ}

instance : (HasWeightLE v : ObjectProperty
    (RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (HasLattice _).IsClosedUnderIsomorphisms

variable {K : RationalComplex (braidStack w k) F E} (a : ℤ)

theorem Charts.HasWeightLE.shift (h : HasWeightLE v K) : HasWeightLE (v + a) (K⟦a⟧) :=
  HasLattice.shift h a fun L L' e h j ↦ by
    let T := toSystem (braidStack w k) F (IntegerRing E)
    have h' := h (a + j)
    rw [← add_assoc] at h'
    exact h'.of_iso ((T.mapDerivedPlusHomologyIso j).app L' ≪≫
      T.mapIso ((Plus.homologyFunctor _ j).mapIso e ≪≫
        ((Plus.homologyFunctor _ 0).shiftIso a j (a + j) rfl).app L) ≪≫
          (T.mapDerivedPlusHomologyIso (a + j)).symm.app L)

end WebsterWilliamson
