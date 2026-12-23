import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerverseStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.Charts.Weights
import Canon.StatementNotions.WebsterWilliamson.PerverseSystem

/-!
# Perverse complexes, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.isPerverse_obj_iff`
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson

open Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance Weil.isClosedUnderIsomorphisms_isPerverse : (Weil.IsPerverse :
    ObjectProperty (Weil.RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (Weil.HasLattice _).IsClosedUnderIsomorphisms

/-- A complex is perverse on the lisse-étale site if and only if it is perverse on the charts. -/
theorem isPerverse_obj_iff
    {Ψ : RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
    [Ψ.Full] [Ψ.Faithful] (i : Nonempty (ofLattice _ F E ⋙ Ψ ≅
      toSystemComplex _ F E ⋙ Weil.ofLattice _ F E)) (K : RationalComplex (braidStack w k) F E) :
    Weil.IsPerverse (Ψ.obj K) ↔ IsPerverse K := by
  refine (hasLattice_obj_iff i (Weil.IsConstructibleAlongStrata ⊓ Weil.IsPerverseAlongStrata)
    K).trans (iff_of_eq (congrFun (congrArg HasLattice ?_) K))
  ext L
  exact and_congr Iff.rfl (forall₃_congr fun J d _ ↦ and_congr
    (isLE_isGE_stratumPart_toSystem_iff J false L).1
      (isLE_isGE_stratumPart_toSystem_iff J true L).2)

end WebsterWilliamson
