import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocallyConstant

/-!
# The restrictions of a constant sheaf on the closure of a stratum to the strata

## Main results

* `WebsterWilliamson.Weil.isLE_stratumPart_closureComplex`,
  `WebsterWilliamson.Weil.isGE_stratumPart_closureComplex`: the degrees on the strata.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F]

/-- The restrictions of isomorphic complexes to the strata have the same degrees. -/
theorem isLE_isGE_stratumPart_iff_of_iso [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    {K L : Plus (WeilSystem (braidStack w k) F R)} (e : K ≅ L) (J : Finset (Fin w.length))
    (b : Bool) (i : ℤ) : ((Weil.stratumPart J b K).IsLE i ↔ (Weil.stratumPart J b L).IsLE i) ∧
      ((Weil.stratumPart J b K).IsGE i ↔ (Weil.stratumPart J b L).IsGE i) := by
  obtain ⟨e⟩ := nonempty_stratumPart_iso J b e
  let t := Plus.TStructure.t (C := WeilSystem (braidStack w k) F R)
  exact ⟨⟨fun _ ↦ t.isLE_of_iso e i, fun _ ↦ t.isLE_of_iso e.symm i⟩,
    fun _ ↦ t.isGE_of_iso e i, fun _ ↦ t.isGE_of_iso e.symm i⟩

/-- The shifts of the constant sheaf on the closure of a stratum, on the charts and on the
lisse-étale site. -/
theorem nonempty_shift_closureComplex_iso [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) (S : Finset (Fin w.length)) (a : ℤ) :
    Nonempty ((toSystem (braidStack w k) F R).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F M θ (braidStack.letter w k '' S)))⟦a⟧) ≅
      (Weil.closureComplex F θ S)⟦a⟧) := by
  obtain ⟨e⟩ := nonempty_foldr_closedPart_constant_iso (k := k) (F := F) θ S
  exact ⟨((toSystem (braidStack w k) F R).mapDerivedPlus.commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso e⟩

namespace Weil

variable [IsAlgClosure k F] {ℓ : ℕ} {O : Type} [CommRing O] (J S : Finset (Fin w.length)) (u : Oˣ)
  (a : ℤ) {i : ℤ}

/-- The restriction `i^*` of a shifted constant sheaf to a stratum. -/
theorem isLE_stratumPart_closureComplex (hi : S ⊆ J → -a ≤ i) : (stratumPart J false
    ((closureComplex (k := k) F (scalarAut (adicQuotients ℓ O) u) S)⟦a⟧)).IsLE i := by
  obtain ⟨e⟩ := nonempty_shift_closureComplex_iso (k := k) (F := F)
    (scalarAut (adicQuotients ℓ O) u) S a
  exact (isLE_isGE_stratumPart_iff_of_iso e J false i).1.1
    ((isLE_isGE_stratumPart_toSystem_iff J false _).1.2 (isLE_stratumPart_constant J S u a hi))

/-- The restriction `i^!` of a shifted constant sheaf to a stratum. -/
theorem isGE_stratumPart_closureComplex [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
    (hi : S ⊆ J → i ≤ 2 * (J \ S).card - a) : (stratumPart J true
      ((closureComplex (k := k) F (scalarAut (adicQuotients ℓ O) u) S)⟦a⟧)).IsGE i := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨e⟩ := nonempty_shift_closureComplex_iso (k := k) (F := F)
    (scalarAut (adicQuotients ℓ O) u) S a
  exact (isLE_isGE_stratumPart_iff_of_iso e J true i).2.1
    ((isLE_isGE_stratumPart_toSystem_iff J true _).2.2 (isGE_stratumPart_constant J S u a hi))

end Weil

end WebsterWilliamson
