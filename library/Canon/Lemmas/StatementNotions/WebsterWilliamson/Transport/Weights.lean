import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem

/-!
# The weights of complexes, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.isPure_obj_iff`
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson

open QuotientStack Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance Weil.isClosedUnderIsomorphisms_hasWeightLE (v : ℤ) : (Weil.HasWeightLE v :
    ObjectProperty (Weil.RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (Weil.HasLattice _).IsClosedUnderIsomorphisms

instance Weil.isClosedUnderIsomorphisms_hasWeightGE (v : ℤ) : (Weil.HasWeightGE v :
    ObjectProperty (Weil.RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (Weil.HasLattice _).IsClosedUnderIsomorphisms

instance Weil.isClosedUnderIsomorphisms_isPure (v : ℤ) : (Weil.IsPure v :
    ObjectProperty (Weil.RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (Weil.HasWeightLE v ⊓ Weil.HasWeightGE v).IsClosedUnderIsomorphisms

variable
  {Ψ : Charts.RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
  [Ψ.Full] [Ψ.Faithful] (i : Nonempty (Charts.ofLattice _ F E ⋙ Ψ ≅
    toSystemComplex _ F E ⋙ Weil.ofLattice _ F E)) (v : ℤ)
  (K : Charts.RationalComplex (braidStack w k) F E)

include i

theorem hasWeightLE_obj_iff : Weil.HasWeightLE v (Ψ.obj K) ↔ Charts.HasWeightLE v K := by
  let P : ObjectProperty (Plus (WeilSystem (braidStack w k) F (IntegerRing E))) := fun L ↦
    ∀ j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj L) (Set.Iic (v + j))
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e h j ↦ (h j).of_iso ((Plus.homologyFunctor _ j).mapIso e.symm)⟩
  exact hasLattice_obj_iff i P K

theorem hasWeightGE_obj_iff : Weil.HasWeightGE v (Ψ.obj K) ↔ Charts.HasDualWeightGE v K :=
  have key {P} (_ : ObjectProperty.IsClosedUnderIsomorphisms P) := hasLattice_obj_iff i P K
  key ⟨fun e h j ↦ (h j).of_iso (Functor.mapIso _ e.op)⟩

/-- A complex is pure on the lisse-étale site if and only if it is pure on the charts. -/
theorem isPure_obj_iff : Weil.IsPure v (Ψ.obj K) ↔ Charts.IsDualPure v K :=
  and_congr (hasWeightLE_obj_iff i v K) (hasWeightGE_obj_iff i v K)

end WebsterWilliamson
